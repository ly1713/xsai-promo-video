import importlib.util
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("discover_references", ROOT / "scripts" / "discover_references.py")
discover = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(discover)


class DiscoveryTest(unittest.TestCase):
    def test_category_does_not_collapse_to_generic_process_noun(self):
        terms = discover.extract_category_terms("multi-platform content collection and AI analysis")
        self.assertEqual(terms[0], "content collection AI analysis")
        self.assertNotIn("analysis", terms)

    def test_same_named_clinic_is_not_a_category_competitor(self):
        text = "星采星和醫美 18年專精醫學美容｜全台20+星和診所"
        self.assertEqual(discover.category_relevance(text, "多平台内容采集与 AI 分析"), 0.0)

    def test_content_collection_tool_matches_category(self):
        text = "CreBee官网 新媒体矩阵多平台多账号一键分发与数据汇总工具"
        self.assertGreater(discover.category_relevance(text, "多平台内容采集与 AI 分析"), 0)

    def test_candidate_rejects_dictionary_and_article_pages(self):
        rows = [
            {"title": "ANALYSIS Definition & Meaning", "url": "https://www.merriam-webster.com/dictionary/analysis",
             "snippet": "", "query": "q", "provider": "test"},
            {"title": "AI video editor: edit any video with AI | Runway", "url": "https://runway.com/product/ai-video-editor",
             "snippet": "", "query": "q", "provider": "test"},
        ]
        candidates = discover.candidate_from_results(rows, "Descript", max_candidates=5)
        self.assertEqual([c["name"] for c in candidates], ["Runway"])

    def test_manual_competitor_keeps_official_page_as_evidence(self):
        rows = discover.parse_manual_competitors(["OpusClip=https://www.opus.pro/"])
        self.assertEqual(rows[0]["name"], "OpusClip")
        self.assertEqual(rows[0]["official_url"], "https://www.opus.pro/")
        self.assertEqual(rows[0]["evidence"][0]["url"], "https://www.opus.pro/")

    def test_copy_extraction_drops_markdown_links_and_images(self):
        text = "![hero](https://cdn.example/a.png)\n[Try it](https://x.test)\nSave 10 hours with AI."
        copy = discover.extract_copy_elements(text, "Product")
        joined = "\n".join(copy["claims"] + copy["sentences"] + copy["ctas"])
        self.assertNotIn("https://", joined)
        self.assertNotIn("![hero]", joined)
        self.assertIn("Save 10 hours with AI", joined)

    def test_video_duration_filter_rejects_decorative_loop(self):
        original = discover.probe_duration
        discover.probe_duration = lambda url, timeout=20: 2.0 if "short" in url else 20.0
        try:
            candidates = [
                {"url": "https://cdn.test/short.mp4", "title": "Brand", "from_official_page": True},
                {"url": "https://cdn.test/film.mp4", "title": "Brand launch film", "from_official_page": True},
            ]
            result = discover.choose_video(candidates, {"name": "Brand", "domain": "brand.test"})
            self.assertEqual(result["url"], "https://cdn.test/film.mp4")
            self.assertEqual(result["duration"], 20.0)
        finally:
            discover.probe_duration = original

    def test_yt_dlp_login_wall_is_marked_blocked(self):
        original = discover.subprocess.run
        discover.subprocess.run = lambda *args, **kwargs: type(
            "Result", (), {"returncode": 1, "stdout": "", "stderr": "Sign in to confirm you're not a bot"}
        )()
        try:
            with tempfile.TemporaryDirectory() as tmp:
                result = discover.yt_dlp_download("https://youtube.test/x", Path(tmp), "x")
            self.assertFalse(result["ok"])
            self.assertTrue(result["blocked"])
        finally:
            discover.subprocess.run = original


if __name__ == "__main__":
    unittest.main()
