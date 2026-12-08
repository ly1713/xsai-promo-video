#!/usr/bin/env python3
"""Discover product-specific promo references, then collect and tear them down.

The old workflow required the operator to choose three reference films up front. That turns a
product-specific research task into a fixed taste sample. This script starts from the product's
own positioning, discovers relevant competitors, finds their official pages and promo videos,
collects page/video copy and transcripts, and hands the downloaded films to the existing
quantitative and multimodal teardown scripts.

The script keeps evidence separate from synthesis:

  search results -> candidates -> official pages -> videos -> copy/transcript -> measurements
                                                                          -> optional vision pass
                                                                          -> Markdown report

Every claim in the report points back to a URL, a local evidence file, or a failed probe. It never
invents a reference when a search, page, video, subtitle, or model call is unavailable.

Typical use:

    python3 scripts/discover_references.py \
      --product-name "StarGather" \
      --category "multi-platform content collection and AI analysis" \
      --positioning "Collect a creator's videos, transcribe them, and turn the results into an analysis report" \
      --audience "creators and content researchers" \
      --out reference-study

Optional credentials:

  ANYSEARCH_API_KEY       Better search/extraction quality; anonymous access is attempted first.
  REFERENCE_PLANNER_*     Optional OpenAI-compatible model for ranking competitor candidates.
  VISION_*                Optional OpenAI-compatible multimodal model for the semantic pass.

Downloaded third-party media defaults to ~/.cache/xsai-promo-video/references, outside the skill
repository. It is research material and is not redistributed.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import html
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter, defaultdict
from html.parser import HTMLParser
from pathlib import Path
from typing import Any, Iterable, Optional


SCHEMA_VERSION = 1
UA = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/124 Safari/537.36"

# Domains that are useful as search evidence but are not a competitor's own product site.
NON_PRODUCT_DOMAINS = {
    "youtube.com", "youtu.be", "vimeo.com", "dailymotion.com", "tiktok.com",
    "facebook.com", "instagram.com", "linkedin.com", "x.com", "twitter.com",
    "reddit.com", "quora.com", "medium.com", "substack.com", "wikipedia.org",
    "g2.com", "capterra.com", "getapp.com", "producthunt.com", "trustradius.com",
    "softwareadvice.com", "alternativeto.net", "slant.co", "saasworthy.com",
    "techradar.com", "forbes.com", "pcmag.com", "zdnet.com", "theverge.com",
    "wired.com", "cnbc.com", "businessinsider.com", "reuters.com", "bloomberg.com",
    "github.com", "gitlab.com", "npmjs.com", "pypi.org", "huggingface.co",
    "docs.google.com", "notion.so", "drive.google.com", "play.google.com",
    "apps.apple.com", "chrome.google.com", "addons.mozilla.org", "zhihu.com",
    "baidu.com", "baijiahao.baidu.com", "sohu.com", "sina.com.cn", "163.com",
    "bilibili.com", "douyin.com", "kuaishou.com", "xiaohongshu.com",
}

AGGREGATOR_PATH_WORDS = {
    "blog", "blogs", "news", "article", "articles", "review", "reviews", "roundup",
    "roundups", "alternatives", "alternative", "compare", "comparison", "guides",
    "guide", "resources", "resource", "directory", "best", "top", "tools",
    "learn", "library", "topics", "insights", "stories",
}

VIDEO_TITLE_WORDS = {
    "launch", "introducing", "introduction", "demo", "trailer", "film", "product",
    "feature", "features", "overview", "how it works", "official", "announcement",
}

NEGATIVE_VIDEO_WORDS = {
    "review", "reaction", "tutorial", "course", "how to use", "alternatives", "vs ",
    "comparison", "explained", "shorts", "podcast", "interview", "reupload",
}

CTA_WORDS = {
    "get", "start", "try", "book", "download", "join", "request", "watch", "explore",
    "learn more", "sign up", "contact", "create", "build", "install", "open",
    "开始", "免费", "立即", "试用", "下载", "预约", "了解", "创建", "获取", "打开",
}

PROOF_WORDS = {
    "ai", "automatic", "automate", "seconds", "minutes", "faster", "save", "saved",
    "accuracy", "accurate", "real-time", "real time", "privacy", "private", "secure",
    "official", "customers", "teams", "users", "free", "no credit card", "without",
    "自动", "秒", "分钟", "提升", "节省", "准确", "隐私", "安全", "免费", "无需",
}

EN_STOPWORDS = {
    "the", "and", "for", "with", "that", "this", "from", "your", "you", "our", "are",
    "all", "into", "how", "what", "why", "when", "where", "who", "will", "can", "its",
    "it's", "their", "they", "them", "not", "but", "has", "have", "had", "more", "most",
    "best", "top", "product", "products", "video", "videos", "tool", "tools", "using",
    "use", "used", "about", "also", "just", "make", "made", "new", "one", "get",
}


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def slugify(value: str, fallback: str = "reference") -> str:
    value = value.strip().lower()
    value = re.sub(r"https?://", "", value)
    value = re.sub(r"[^a-z0-9\u4e00-\u9fff]+", "-", value)
    value = re.sub(r"-+", "-", value).strip("-")
    return value[:64] or fallback


def root_domain(url: str) -> str:
    try:
        host = urllib.parse.urlparse(url).netloc.lower().split("@")[-1].split(":")[0]
    except Exception:
        return ""
    host = host.removeprefix("www.")
    if not host:
        return ""
    parts = host.split(".")
    if len(parts) <= 2:
        return host
    # Keep common two-level public suffixes intact without adding a tldextract dependency.
    if ".".join(parts[-2:]) in {"co.uk", "com.au", "co.jp", "co.kr", "com.cn", "com.br"}:
        return ".".join(parts[-3:])
    return ".".join(parts[-2:])


def canonical_url(url: str, base: str = "") -> str:
    url = html.unescape(url.strip().strip("\"'"))
    if not url:
        return ""
    if url.startswith("//"):
        url = "https:" + url
    if base:
        url = urllib.parse.urljoin(base, url)
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme not in {"http", "https"}:
        return ""
    # Remove tracking parameters while retaining meaningful YouTube parameters.
    query = urllib.parse.parse_qsl(parsed.query, keep_blank_values=False)
    if root_domain(url) in {"youtube.com", "youtu.be"}:
        query = [(k, v) for k, v in query if k in {"v", "list", "t"}]
    else:
        query = [(k, v) for k, v in query if not k.lower().startswith("utm_")]
    return urllib.parse.urlunsplit((parsed.scheme, parsed.netloc.lower(), parsed.path,
                                    urllib.parse.urlencode(query), ""))


def youtube_id(url: str) -> str:
    try:
        p = urllib.parse.urlsplit(url)
    except Exception:
        return ""
    host = p.netloc.lower().removeprefix("www.")
    if host in {"youtube.com", "m.youtube.com"}:
        if p.path == "/watch":
            return urllib.parse.parse_qs(p.query).get("v", [""])[0]
        m = re.match(r"/(?:embed|shorts|live)/([A-Za-z0-9_-]{6,})", p.path)
        return m.group(1) if m else ""
    if host == "youtu.be":
        return p.path.strip("/").split("/")[0]
    return ""


def vimeo_id(url: str) -> str:
    try:
        p = urllib.parse.urlsplit(url)
    except Exception:
        return ""
    host = p.netloc.lower().removeprefix("www.")
    if host not in {"vimeo.com", "player.vimeo.com"}:
        return ""
    m = re.search(r"/(?:video/)?(\d{5,})", p.path)
    return m.group(1) if m else ""


def video_key(url: str) -> str:
    yt = youtube_id(url)
    if yt:
        return "youtube:" + yt
    vm = vimeo_id(url)
    if vm:
        return "vimeo:" + vm
    return canonical_url(url)


def is_video_url(url: str) -> bool:
    if youtube_id(url) or vimeo_id(url):
        return True
    path = urllib.parse.urlsplit(url).path.lower()
    return path.endswith((".mp4", ".webm", ".mov", ".m4v"))


def is_non_product_domain(domain: str) -> bool:
    return any(domain == d or domain.endswith("." + d) for d in NON_PRODUCT_DOMAINS)


def useful_product_url(url: str) -> bool:
    if not url or is_non_product_domain(root_domain(url)):
        return False
    path_parts = {p.lower() for p in urllib.parse.urlsplit(url).path.split("/") if p}
    if path_parts & AGGREGATOR_PATH_WORDS:
        return False
    return True


def clean_title(title: str) -> str:
    title = html.unescape(re.sub(r"\s+", " ", title or "")).strip()
    title = re.sub(r"^\d+\s*(?:best|top)\s+", "", title, flags=re.I)
    return title


def brand_from_title(title: str, domain: str) -> str:
    title = clean_title(title)
    # "Descript: AI Video Editor" and "Descript | AI Video Editor" are common.
    head = re.split(r"\s+[|:–—-]\s+", title, maxsplit=1)[0].strip()
    if 2 <= len(head) <= 48 and not re.search(r"\b(best|top|alternatives|review|guide)\b", head, re.I):
        return head
    stem = domain.split(".")[0]
    return stem.replace("-", " ").title() if stem else domain


def brand_tokens(name: str, domain: str = "") -> set[str]:
    text = f"{name} {domain.split('.')[0] if domain else ''}".lower()
    return {t for t in re.findall(r"[a-z0-9]{3,}|[\u4e00-\u9fff]{2,}", text)
            if t not in {"the", "app", "ai", "inc", "labs", "www", "com"}}


class SearchClient:
    """AnySearch first, DuckDuckGo HTML as a no-key fallback."""

    def __init__(self, timeout: int = 30, max_results: int = 6):
        self.timeout = timeout
        self.max_results = max_results
        self.api_base = os.environ.get("ANYSEARCH_API_BASE_URL", "https://api.anysearch.com").rstrip("/")
        self.api_key = os.environ.get("ANYSEARCH_API_KEY", "")
        self.errors: list[dict[str, Any]] = []
        self.provider_counts: Counter[str] = Counter()

    def _record_error(self, provider: str, action: str, error: Exception) -> None:
        self.errors.append({"provider": provider, "action": action, "error": str(error)[:500],
                            "at": utc_now()})

    def search(self, query: str, max_results: Optional[int] = None,
               skip_anysearch: bool = False) -> list[dict[str, Any]]:
        n = max_results or self.max_results
        if not skip_anysearch:
            try:
                results = self._anysearch(query, n)
                if results:
                    self.provider_counts["anysearch"] += 1
                    return results
            except Exception as exc:  # noqa: BLE001
                self._record_error("anysearch", f"search: {query}", exc)
        try:
            results = self._duckduckgo(query, n)
            self.provider_counts["duckduckgo"] += 1
            return results
        except Exception as exc:  # noqa: BLE001
            self._record_error("duckduckgo", f"search: {query}", exc)
            return []

    def _anysearch(self, query: str, n: int) -> list[dict[str, Any]]:
        payload = json.dumps({"query": query, "max_results": min(max(n, 1), 10)}).encode()
        headers = {"Content-Type": "application/json", "User-Agent": UA,
                   "X-Anysearch-Client": "skill/xsai-promo-video"}
        if self.api_key:
            headers["Authorization"] = "Bearer " + self.api_key
        req = urllib.request.Request(self.api_base + "/v1/search", data=payload, headers=headers)
        with urllib.request.urlopen(req, timeout=self.timeout) as response:
            body = json.load(response)
        if body.get("code", 0) != 0:
            raise RuntimeError(body.get("message") or f"AnySearch code {body.get('code')}")
        rows = (body.get("data") or {}).get("results") or []
        return [{"title": clean_title(r.get("title", "")), "url": canonical_url(r.get("url", "")),
                 "snippet": html.unescape(r.get("content") or r.get("snippet") or ""),
                 "provider": "anysearch", "query": query, "retrieved_at": utc_now()}
                for r in rows if canonical_url(r.get("url", ""))]

    def _duckduckgo(self, query: str, n: int) -> list[dict[str, Any]]:
        url = "https://html.duckduckgo.com/html/?q=" + urllib.parse.quote(query)
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=self.timeout) as response:
            body = response.read().decode("utf-8", "ignore")
        rows = []
        pattern = re.compile(r'class="result__a"[^>]*href="([^"]+)"[^>]*>(.*?)</a>', re.S | re.I)
        for raw_url, raw_title in pattern.findall(body):
            raw_url = html.unescape(raw_url)
            if raw_url.startswith("//duckduckgo.com/l/"):
                target = urllib.parse.parse_qs(urllib.parse.urlsplit(raw_url).query).get("uddg", [""])[0]
                raw_url = target or raw_url
            title = html.unescape(re.sub(r"<[^>]+>", "", raw_title)).strip()
            if title and canonical_url(raw_url):
                rows.append({"title": clean_title(title), "url": canonical_url(raw_url), "snippet": "",
                             "provider": "duckduckgo", "query": query, "retrieved_at": utc_now()})
            if len(rows) >= n:
                break
        return rows

    def youtube_search(self, query: str, n: int = 12) -> list[dict[str, Any]]:
        """Search YouTube's public results page for candidate films.

        Search engines often return articles about a competitor but no video. YouTube's results
        page exposes title and channel in ytInitialData, which is enough to rank a candidate
        before spending a download on it. No cookie or account is used.
        """
        url = "https://www.youtube.com/results?search_query=" + urllib.parse.quote(query)
        try:
            req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept-Language": "en-US,en;q=0.8"})
            with urllib.request.urlopen(req, timeout=self.timeout) as response:
                body = response.read().decode("utf-8", "ignore")
            match = re.search(r"var ytInitialData = (\{.*?\});</script>", body, re.S)
            if not match:
                raise RuntimeError("YouTube results page had no ytInitialData")
            data = json.loads(match.group(1))
            rows: list[dict[str, Any]] = []
            def walk(obj: Any) -> None:
                if isinstance(obj, dict):
                    video = obj.get("videoRenderer")
                    if isinstance(video, dict):
                        vid = video.get("videoId")
                        if vid:
                            title = "".join(r.get("text", "") for r in (video.get("title", {}).get("runs") or []))
                            runs = (video.get("ownerText", {}).get("runs") or [])
                            channel = runs[0].get("text", "") if runs else ""
                            rows.append({"title": clean_title(title), "url": f"https://www.youtube.com/watch?v={vid}",
                                         "snippet": "", "provider": "youtube-page", "query": query,
                                         "channel": channel, "retrieved_at": utc_now()})
                    for value in obj.values():
                        walk(value)
                elif isinstance(obj, list):
                    for value in obj:
                        walk(value)
            walk(data)
            self.provider_counts["youtube-page"] += 1
            return rows[:n]
        except Exception as exc:  # noqa: BLE001
            self._record_error("youtube-page", f"search: {query}", exc)
            return []

    def extract_text(self, url: str) -> dict[str, Any]:
        """Return title/content/url from AnySearch, with a direct HTML fallback."""
        try:
            payload = json.dumps({"url": url}).encode()
            headers = {"Content-Type": "application/json", "User-Agent": UA}
            if self.api_key:
                headers["Authorization"] = "Bearer " + self.api_key
            req = urllib.request.Request(self.api_base + "/v1/extract", data=payload, headers=headers)
            with urllib.request.urlopen(req, timeout=max(self.timeout, 45)) as response:
                body = json.load(response)
            if body.get("code", 0) == 0:
                data = body.get("data") or {}
                return {"url": data.get("url") or url, "title": data.get("title", ""),
                        "content": data.get("content", ""), "provider": "anysearch",
                        "retrieved_at": utc_now(), "error": ""}
        except Exception as exc:  # noqa: BLE001
            self._record_error("anysearch", f"extract: {url}", exc)
        try:
            page = fetch_html(url, timeout=self.timeout)
            return {"url": page["final_url"], "title": page["title"], "content": page["text"],
                    "provider": "direct-html", "retrieved_at": page["retrieved_at"], "error": ""}
        except Exception as exc:  # noqa: BLE001
            self._record_error("direct-html", f"extract: {url}", exc)
            return {"url": url, "title": "", "content": "", "provider": "none",
                    "retrieved_at": utc_now(), "error": str(exc)[:500]}


class PageParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.title_parts: list[str] = []
        self.meta: dict[str, str] = {}
        self.headings: list[str] = []
        self.text_parts: list[str] = []
        self._tag = ""
        self._buffer: list[str] = []
        self._skip = 0
        self.links: list[str] = []
        self.media: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, Optional[str]]]) -> None:
        a = {k.lower(): (v or "") for k, v in attrs}
        self._tag = tag.lower()
        if self._tag in {"script", "style", "noscript", "svg"}:
            self._skip += 1
        if self._tag == "meta":
            key = (a.get("property") or a.get("name") or "").lower()
            if key and a.get("content"):
                self.meta[key] = a["content"]
        if self._tag in {"h1", "h2", "h3"}:
            self._buffer = []
        for key in ("src", "href", "data-src", "data-video-url", "content"):
            if a.get(key):
                val = a[key]
                if key in {"src", "data-src", "data-video-url"}:
                    self.media.append(val)
                elif key == "href":
                    self.links.append(val)
                elif is_video_url(val):
                    self.media.append(val)

    def handle_endtag(self, tag: str) -> None:
        tag = tag.lower()
        if tag in {"script", "style", "noscript", "svg"} and self._skip:
            self._skip -= 1
        if tag in {"h1", "h2", "h3"}:
            text = " ".join("".join(self._buffer).split())
            if text:
                self.headings.append(text)
            self._buffer = []
        self._tag = ""

    def handle_data(self, data: str) -> None:
        if self._skip:
            return
        text = " ".join(data.split())
        if not text:
            return
        if self._tag == "title":
            self.title_parts.append(text)
        if self._tag in {"h1", "h2", "h3"}:
            self._buffer.append(text)
        self.text_parts.append(text)


def fetch_html(url: str, timeout: int = 30, max_bytes: int = 5_000_000) -> dict[str, Any]:
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "text/html,*/*"})
    try:
        response = urllib.request.urlopen(req, timeout=timeout)
    except urllib.error.HTTPError as exc:
        # Many marketing sites block a bot UA. One retry with a browser-like Accept set is cheap
        # and keeps a 403 from erasing the page from the evidence funnel.
        if exc.code not in {403, 429}:
            raise
        req = urllib.request.Request(url, headers={
            "User-Agent": UA, "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "en-US,en;q=0.9", "Cache-Control": "no-cache"})
        response = urllib.request.urlopen(req, timeout=timeout)
    with response:
        raw = response.read(max_bytes + 1)
        final_url = response.geturl()
        content_type = response.headers.get("content-type", "")
    if len(raw) > max_bytes:
        raw = raw[:max_bytes]
    charset = "utf-8"
    m = re.search(r"charset=([\w-]+)", content_type, re.I)
    if m:
        charset = m.group(1)
    body = raw.decode(charset, "ignore")
    parser = PageParser()
    parser.feed(body)
    title = " ".join(parser.title_parts) or parser.meta.get("og:title", "")
    text = "\n".join(parser.text_parts)
    return {"url": url, "final_url": final_url, "status": 200, "html": body, "title": title.strip(),
            "meta": parser.meta, "headings": parser.headings, "text": text,
            "links": parser.links, "media": parser.media, "retrieved_at": utc_now()}


def fetch_bytes(url: str, timeout: int = 120, max_bytes: int = 300_000_000) -> tuple[bytes, str, str]:
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    with urllib.request.urlopen(req, timeout=timeout) as response:
        content_type = response.headers.get("content-type", "")
        length = response.headers.get("content-length")
        if length and int(length) > max_bytes:
            raise RuntimeError(f"file too large: {length} bytes")
        chunks, total = [], 0
        while True:
            chunk = response.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise RuntimeError(f"file exceeded {max_bytes} bytes")
            chunks.append(chunk)
        return b"".join(chunks), content_type, response.geturl()


def make_discovery_queries(product: str, category: str, audience: str, languages: list[str],
                           year: int, category_terms: list[str] | None = None) -> list[str]:
    """Search short category nouns in each language, not a sentence-like category string."""
    queries: list[str] = []
    cjk = bool(re.search(r"[\u4e00-\u9fff]", category))
    if cjk:
        # Chinese category phrases are usually already the right search noun. Do not append
        # English suffixes ("software", "tool") to them.
        cn = re.sub(r"\s+", " ", category).strip()
        queries.extend([
            f"{cn} 工具",
            f"{cn} 平台",
            f"{cn} 软件",
            f"最好的 {cn} 工具 {year}",
            f"{cn} 竞品",
        ])
    else:
        for term in (category_terms or extract_category_terms(category))[:3]:
            term = term.strip()
            if not term:
                continue
            queries.extend([
                f"{term} software",
                f"{term} tool",
                f"best {term} tools {year}",
                f"{term} official website",
            ])
        queries.extend([
            f"best {category} products {year}",
            f"{category} competitors alternatives",
            f"{category} official product website",
        ])
        if audience:
            queries.append(f"best {category} for {audience}")
    queries.append(f"{product} competitors alternatives")
    if any(x.lower().startswith("zh") for x in languages):
        queries.append(f"{product} 替代产品")
    return list(dict.fromkeys(q.strip() for q in queries if q.strip()))[:16]


def extract_category_terms(category: str, limit: int = 4) -> list[str]:
    """Turn a sentence-like category into 1-3 word search terms ending in a product noun.

    "multi-platform content collection and AI analysis" must not become "analysis": that word
    collides with dictionary and academic pages. Search "content collection AI analysis" and
    "AI analysis software", not the bare process noun.
    """
    text = re.sub(r"[()\[\],，/|]+", " ", category)
    chunks = re.split(r"\s+(?:and|&|、|以及|和)\s+", text, flags=re.I)
    terms: list[str] = []
    cleaned = []
    for chunk in chunks:
        words = [w for w in re.findall(r"[A-Za-z][A-Za-z0-9+#.-]*|[\u4e00-\u9fff]{2,}", chunk)
                 if w.lower() not in {"multi-platform", "multiplatform", "for", "the", "with", "of", "in", "on", "to", "from"}]
        if words:
            cleaned.append(" ".join(words))
    if len(cleaned) >= 2:
        terms.append(" ".join(cleaned[:2]))
        terms.append(cleaned[-1] + " software")
        terms.append(cleaned[-1] + " tool")
        terms.append(cleaned[0] + " platform")
    elif cleaned:
        base = cleaned[0]
        terms.append(base)
        if not re.search(r"\b(software|tool|platform|app|service|system)\b", base, re.I):
            terms.append(base + " software")
            terms.append(base + " tool")
    return list(dict.fromkeys(terms))[:limit]


def category_nouns(category: str) -> list[str]:
    """Terms whose pages are likely product pages, not articles about the words themselves."""
    text = re.sub(r"[()\[\],，/|]+", " ", category)
    words = [w.lower() for w in re.findall(r"[A-Za-z][A-Za-z0-9+#.-]*", text)]
    drop = {"and", "for", "with", "of", "the", "a", "an", "in", "on", "to", "from", "any", "all"}
    words = [w for w in words if w not in drop]
    # In "multi-platform content collection and AI analysis", the last word is a generic
    # process noun; pair it with the preceding domain word instead of searching "analysis".
    pairs = []
    for i in range(len(words) - 1):
        pair = words[i] + " " + words[i + 1]
        if any(w in pair for w in {"software", "platform", "app", "tool", "service", "system",
                                   "collection", "analysis", "editing", "creation"}):
            pairs.append(pair)
    if pairs:
        return list(dict.fromkeys(pairs))[:4]
    return [" ".join(words[-n:]) for n in range(min(2, len(words)), 0, -1)]


def category_relevance(text: str, category: str, category_terms: list[str] | None = None) -> float:
    """How strongly a candidate's title/snippet matches the product category.

    The product name is deliberately excluded. A same-named clinic ("星采医美") must not become a
    video-editor competitor just because its brand shares a character with the product.
    """
    haystack = (text or "").lower()
    terms = [category.lower()] + [t.lower() for t in (category_terms or [])]
    stop = {"and", "for", "with", "the", "与", "和", "及", "ai", "a", "an", "of", "to",
            "的", "了", "是", "在", "有", "为", "以", "等"}
    score = 0.0
    # Latin nouns are reliable when they occur on word boundaries. CJK runs are split into
    # 2-character candidates, which works across "内容采集" / "内容分析" without a tokenizer.
    for term in terms:
        for word in re.findall(r"[A-Za-z][A-Za-z0-9+#-]{2,}", term):
            if word.lower() not in stop and re.search(r"\b" + re.escape(word.lower()) + r"\b", haystack):
                score += 1.0
        for run in re.findall(r"[\u4e00-\u9fff]{2,}", term):
            for i in range(len(run) - 1):
                bigram = run[i:i + 2]
                if bigram in {"平台", "工具", "软件", "官网", "数据", "智能", "服务"}:
                    continue
                if bigram not in stop and bigram in haystack:
                    score += 1.5
    return score


def candidate_from_results(results: list[dict[str, Any]], product_name: str,
                           product_domain: str = "", max_candidates: int = 6,
                           product_tokens_hint: Optional[set[str]] = None,
                           category: str = "", category_terms: list[str] | None = None) -> list[dict[str, Any]]:
    by_domain: dict[str, list[dict[str, Any]]] = defaultdict(list)
    discovered_names: dict[str, set[str]] = defaultdict(set)
    for row in results:
        url = row.get("url", "")
        domain = root_domain(url)
        if not domain or domain == product_domain or is_non_product_domain(domain):
            continue
        if not useful_product_url(url) and not _looks_like_official_root(url):
            continue
        by_domain[domain].append(row)
        if _looks_like_official_root(url):
            name = _name_from_official_result(row, domain)
            if name:
                discovered_names[domain].add(name)

    candidates = []
    # Brand tokens are the full set of meaningful words in the product name. Do not let the
    # product's domain split produce a generic 3-letter prefix ("star" from StarGather), which
    # would make unrelated Star* products look like our own product and get dropped.
    product_tokens = brand_tokens(product_name) | set(product_tokens_hint or set())
    for domain, rows in by_domain.items():
        rows = sorted(rows, key=lambda r: (not useful_product_url(r.get("url", "")), len(r.get("title", ""))))
        first = rows[0]
        names = discovered_names.get(domain) or set()
        name = sorted(names, key=len)[0] if names else _name_from_official_result(first, domain)
        if not name:
            continue
        name = _normalize_competitor(name, domain)
        if _generic_name(name):
            continue
        # Article pages can be the only hit for a domain; if the host itself is a known
        # research/publication host, it is not a competitor product.
        if domain in {"merriam-webster.com", "oup.com", "cbo.gov", "pubmed.ncbi.nlm.nih.gov",
                      "academic.oup.com", "stanford.edu", "harvard.edu", "nature.com",
                      "coursera.org", "ie.edu"}:
            continue
        tokens = brand_tokens(name, domain)
        score = len(rows) * 2.0
        combined = " ".join((r.get("title", "") + " " + r.get("snippet", "")) for r in rows).lower()
        score += min(3.0, sum(1 for w in VIDEO_TITLE_WORDS if w in combined) * 0.4)
        if tokens & product_tokens:
            score -= 2.0
        if any(re.search(r"\b(official|homepage|website)\b", r.get("title", ""), re.I) for r in rows):
            score += 1.5
        if not any(len([p for p in urllib.parse.urlsplit(r.get("url", "")).path.split("/") if p]) <= 2
                   for r in rows):
            score -= 4
            continue
        context = " ".join((r.get("title", "") + " " + r.get("snippet", "")) for r in rows)
        relevance = category_relevance(context, category, category_terms)
        if category and relevance <= 0:
            # Keep it in the funnel as evidence, but never promote it to a measured reference.
            continue
        score += min(6.0, relevance)
        root_rows = [r for r in rows if _looks_like_official_root(r.get("url", ""))]
        official = canonical_url((root_rows or rows)[0].get("url", ""))
        candidates.append({
            "name": name, "domain": domain,
            # An article URL is discovery evidence, not an official landing page. In that case
            # probe the host root instead of pretending the article is the product site.
            "official_url": official if _looks_like_official_root(official) else f"https://{domain}/",
            "score": round(score, 2), "source": "search",
            "evidence": [{"title": r.get("title", ""), "url": r.get("url", ""),
                          "query": r.get("query", ""), "provider": r.get("provider", ""),
                          "retrieved_at": r.get("retrieved_at", "")} for r in rows[:4]],
        })
    candidates.sort(key=lambda c: (-c["score"], c["name"].lower()))
    return candidates[:max_candidates]


def _looks_like_official_root(url: str) -> bool:
    """A landing page is evidence of a product; a blog/article path is usually not."""
    parsed = urllib.parse.urlsplit(url)
    path_parts = [p for p in parsed.path.split("/") if p]
    if path_parts and any(p.lower() in AGGREGATOR_PATH_WORDS for p in path_parts):
        return False
    # A short path or a /product or /pricing page is a better candidate than an article.
    return len(path_parts) <= 2 or any(p.lower() in {"product", "products", "pricing", "solutions"} for p in path_parts)


def _name_from_official_result(row: dict[str, Any], domain: str) -> str:
    """Extract a product name from a title only when the title is a landing-page title."""
    url = row.get("url", "")
    title = clean_title(row.get("title", ""))
    if not _looks_like_official_root(url) or not title:
        return ""
    # Drop list/article framing before taking the leading brand phrase.
    if re.search(r"\b(best|top|alternatives|competitors|review|guide|roundup|vs\.?|comparison)\b", title, re.I):
        return ""
    parts = [p.strip() for p in re.split(r"\s+[|:–—-]\s+", title) if p.strip()]
    if not parts:
        return ""
    # Landing page titles frequently put the brand last ("AI video editor | Runway").
    # Prefer a short final segment, then a short lead segment.
    tail = parts[-1]
    if 2 <= len(tail) <= 32 and not _generic_name(tail):
        return tail
    head = parts[0]
    if 2 <= len(head) <= 48 and not re.search(r"[.!?。！？]$", head):
        return head
    return ""


def _generic_name(name: str) -> bool:
    name = repair_title_mojibake(name)
    low = name.lower().strip()
    if not low or low.startswith(("http://", "https://")):
        return True
    generic = {
        "analysis", "text analysis", "data analysis", "ai analysis", "content analysis",
        "competitor analysis", "product", "products", "inspiration", "dynamic inspiration",
        "home", "welcome", "pricing", "solutions", "platform", "software", "services",
    }
    if low in generic:
        return True
    if re.search(r"\b(definition|meaning|dictionary|wiki|report|study|research|news)\b", low):
        return True
    return False


def _normalize_competitor(name: str, domain: str) -> str:
    """Remove marketing copy and site suffixes from a landing-page brand name."""
    name = repair_title_mojibake(clean_title(name))
    # Titles commonly put the brand last ("Descript: ... — Try Free"), so choose a short
    # separator segment rather than blindly taking the first one.
    text = re.sub(r"^(?:https?://)?(?:www\.)?[a-z0-9.-]+\.[a-z]{2,}\s*", "", name, flags=re.I)
    parts = re.split(r"\s+(?:[|–—]|\s-\s)\s*", text)
    parts = [re.sub(r"\s*:.*$", "", p).strip() for p in parts]
    short = [p for p in parts if 2 <= len(p) <= 32 and not _generic_name(p)
             and not re.search(r"\b(try|free|sign|start|get|learn|see|more)\b", p, re.I)]
    head = sorted(short, key=len)[0] if short else (parts[0].strip() if parts else name)
    if 2 <= len(head) <= 32:
        name = head
    # A bare domain-like name is a fallback, not a brand.
    if not name or name.lower() in {domain.lower(), domain.split(".")[0].lower()}:
        return domain.split(".")[0].replace("-", " ").title()
    return name


def brand_from_page(page: dict[str, Any], candidate: dict[str, Any]) -> str:
    """Prefer the site's declared brand, then a product line, then the host name."""
    meta = page.get("meta") or {}
    domain = candidate.get("domain", "")
    site_name = repair_title_mojibake(str(meta.get("og:site_name") or "").strip())
    if site_name and not _generic_name(site_name):
        return _normalize_competitor(site_name, domain)
    title = repair_title_mojibake(page.get("title", "") or "")
    # "AI video editor: edit any video with AI | Runway" -> Runway
    parts = [p.strip() for p in re.split(r"\s+[|–—-]\s+", title) if p.strip()]
    if parts:
        tail = parts[-1]
        if 2 <= len(tail) <= 32 and not _generic_name(tail):
            return _normalize_competitor(tail, domain)
    return _normalize_competitor(candidate.get("name", ""), domain)


def repair_title_mojibake(value: str) -> str:
    """Repair the Latin-1/UTF-8 mix-up that makes Chinese landing-page titles unreadable."""
    if not value:
        return ""
    if not any("\u0080" <= ch <= "\u00ff" for ch in value):
        return value
    try:
        repaired = value.encode("latin1").decode("utf-8")
        if sum("\u4e00" <= ch <= "\u9fff" for ch in repaired) > sum("\u4e00" <= ch <= "\u9fff" for ch in value):
            return repaired
    except (UnicodeEncodeError, UnicodeDecodeError):
        pass
    return value


def parse_manual_competitors(values: list[str]) -> list[dict[str, Any]]:
    out = []
    for raw in values:
        raw = raw.strip()
        if not raw:
            continue
        name, url = "", ""
        if "=" in raw:
            name, url = [x.strip() for x in raw.split("=", 1)]
        elif raw.startswith(("http://", "https://")):
            url = raw
        else:
            name = raw
        if url:
            url = canonical_url(url)
            domain = root_domain(url)
        else:
            domain = ""
        out.append({"name": name or brand_from_title("", domain), "domain": domain,
                    "official_url": url, "score": 100.0, "source": "manual",
                    "evidence": [{"title": "manual competitor", "url": url, "query": "manual",
                                  "provider": "manual", "retrieved_at": utc_now()}] if url else []})
    return out


def llm_json(prompt: str, endpoint: str, model: str, key: str, timeout: int = 120) -> Any:
    """Small OpenAI-compatible JSON call. Only used when the operator configures it."""
    body = json.dumps({"model": model, "stream": True, "max_completion_tokens": 1800,
                       "messages": [{"role": "user", "content": prompt}]}).encode()
    headers = {"Content-Type": "application/json", "Authorization": "Bearer " + key,
               "Accept": "text/event-stream, application/json"}
    req = urllib.request.Request(endpoint, data=body, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as response:
        ctype = response.headers.get("content-type", "")
        if "application/json" in ctype:
            data = json.load(response)
            text = ((data.get("choices") or [{}])[0].get("message") or {}).get("content", "")
        else:
            parts = []
            for raw in response:
                line = raw.decode("utf-8", "ignore").strip()
                if line.startswith("data:"):
                    line = line[5:].strip()
                if not line or line == "[DONE]":
                    continue
                try:
                    event = json.loads(line)
                    for choice in event.get("choices", []):
                        parts.append((choice.get("delta") or {}).get("content", ""))
                except Exception:
                    continue
            text = "".join(parts)
    text = re.sub(r"^```(?:json)?\s*|\s*```$", "", text.strip(), flags=re.I)
    return json.loads(text)


def planner_candidates(product: dict[str, Any], results: list[dict[str, Any]],
                       endpoint: str, model: str, key: str) -> list[dict[str, Any]]:
    if not endpoint or not model:
        return []
    evidence = [{"title": r.get("title", ""), "url": r.get("url", ""),
                 "snippet": (r.get("snippet") or "")[:500]} for r in results[:40]]
    prompt = (
        "You are selecting comparable products for a promo-video reference study. "
        "Use ONLY the supplied search evidence. Return JSON with this exact shape: "
        '{"competitors":[{"name":"...","official_url":"https://...","evidence_urls":["..."],'
        '"reason":"one sentence"}]}. '
        "Choose direct competitors or the nearest category-defining alternatives, not review sites. "
        "Prefer official product domains. Omit anything you cannot support with an evidence URL.\n\n"
        "PRODUCT:\n" + json.dumps(product, ensure_ascii=False) + "\n\nEVIDENCE:\n" +
        json.dumps(evidence, ensure_ascii=False)
    )
    try:
        data = llm_json(prompt, endpoint, model, key)
    except Exception as exc:  # noqa: BLE001
        return [{"error": f"planner failed: {exc}"}]
    allowed = {r.get("url", "") for r in results}
    out = []
    for item in (data.get("competitors") or [])[:10]:
        url = canonical_url(item.get("official_url", ""))
        evidence_urls = [u for u in item.get("evidence_urls", []) if u in allowed]
        if not url or not evidence_urls:
            continue
        out.append({"name": str(item.get("name", "")).strip(), "domain": root_domain(url),
                    "official_url": url, "score": 50.0, "source": "planner",
                    "reason": item.get("reason", ""),
                    "evidence": [{"url": u, "title": next((r.get("title", "") for r in results if r.get("url") == u), "")}
                                 for u in evidence_urls]})
    return out


def merge_candidates(primary: list[dict[str, Any]], extra: list[dict[str, Any]]) -> list[dict[str, Any]]:
    merged: dict[str, dict[str, Any]] = {}
    for item in primary + extra:
        if item.get("error"):
            continue
        key = item.get("domain") or item.get("name", "").lower()
        if not key:
            continue
        if key not in merged:
            merged[key] = item
        else:
            merged[key]["score"] = max(float(merged[key].get("score", 0)), float(item.get("score", 0)))
            merged[key]["evidence"] = merged[key].get("evidence", []) + item.get("evidence", [])
            if not merged[key].get("official_url") and item.get("official_url"):
                merged[key]["official_url"] = item["official_url"]
    return sorted(merged.values(), key=lambda x: (-float(x.get("score", 0)), x.get("name", "")))[:8]


def find_official_url(candidate: dict[str, Any], client: SearchClient, category: str) -> str:
    if candidate.get("official_url"):
        return candidate["official_url"]
    domain = candidate.get("domain", "")
    if domain:
        return f"https://{domain}/"
    name = candidate.get("name", "")
    rows = client.search(f'"{name}" official website', 5)
    for row in rows:
        if useful_product_url(row.get("url", "")):
            return row["url"]
    return ""


def collect_page(candidate: dict[str, Any], client: SearchClient, category: str,
                 out_dir: Path) -> dict[str, Any]:
    official_url = find_official_url(candidate, client, category)
    if not official_url:
        return {"status": "not_found", "error": "no official URL", "source": ""}
    # Root pages are cheap discovery probes but often contain no copy or video. Prefer product
    # subpages that the search layer already found for this competing brand.
    evidence_pages = [e.get("url", "") for e in candidate.get("evidence", [])
                      if useful_product_url(e.get("url", ""))]
    if any(len([p for p in urllib.parse.urlsplit(u).path.split("/") if p]) >= 2 for u in evidence_pages):
        official_url = next(u for u in evidence_pages
                            if len([p for p in urllib.parse.urlsplit(u).path.split("/") if p]) >= 2)
    extracted = client.extract_text(official_url)
    raw: dict[str, Any] = {}
    try:
        raw = fetch_html(extracted.get("url") or official_url, timeout=client.timeout)
    except Exception as exc:  # noqa: BLE001
        client._record_error("direct-html", f"page: {official_url}", exc)
    content = extracted.get("content") or raw.get("text", "")
    title = extracted.get("title") or raw.get("title", "")
    page = {"status": "ok" if content else "empty", "url": extracted.get("url") or official_url,
            "final_url": raw.get("final_url", official_url), "title": title,
            "content": content, "headings": raw.get("headings", []),
            "meta": raw.get("meta", {}), "retrieved_at": extracted.get("retrieved_at", utc_now()),
            "provider": extracted.get("provider", ""), "error": extracted.get("error", "")}
    candidate["name"] = brand_from_page(page, candidate)
    copy_dir = out_dir / "copy"
    copy_dir.mkdir(parents=True, exist_ok=True)
    slug = slugify(candidate.get("name", "") or candidate.get("domain", ""))
    (copy_dir / f"{slug}.md").write_text(
        f"# {title or candidate.get('name', '')}\n\nSource: {page['url']}\nRetrieved: {page['retrieved_at']}\n\n---\n\n{content}",
        encoding="utf-8")
    page["copy_file"] = str(copy_dir / f"{slug}.md")
    page["copy_elements"] = extract_copy_elements(content, title)
    return page


def extract_copy_elements(text: str, title: str = "") -> dict[str, Any]:
    text = re.sub(r"\r", "", text or "")
    # Markdown links and images are structure, not claims. Keep the visible label, drop the URL.
    text = re.sub(r"!\[[^\]]*\]\([^)]+\)", "", text)
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    lines = [" ".join(line.split()) for line in text.splitlines()]
    lines = [line for line in lines if line and len(line) <= 400]
    headings = [line.lstrip("# ").strip() for line in lines if line.startswith("#") or line.startswith("##")]
    if not headings:
        headings = [line for line in lines[:80] if 2 <= len(line) <= 90 and not line.endswith(".")][:12]
    sentences = [s.strip() for s in re.split(r"(?<=[.!?。！？])\s+|\n+", text) if s.strip()]
    ctas = []
    claims = []
    for line in lines:
        low = line.lower()
        if 2 <= len(line) <= 80 and any(w in low for w in CTA_WORDS):
            ctas.append(line.lstrip("# ").strip())
        if 20 <= len(line) <= 240 and not line.startswith(("!", "[", "<")) and (
                re.search(r"\d", line) or any(w in low for w in PROOF_WORDS)):
            claims.append(line.lstrip("# ").strip())
    return {
        "title": title,
        "headings": list(dict.fromkeys(headings))[:20],
        "claims": list(dict.fromkeys(claims))[:20],
        "ctas": list(dict.fromkeys(ctas))[:15],
        "sentences": list(dict.fromkeys(sentences))[:40],
        "excerpt": " ".join(lines[:30])[:2500],
    }


def collect_embeds(page: dict[str, Any], base_url: str) -> list[str]:
    raw = page.get("html", "")
    values = list(page.get("media", [])) + list(page.get("links", []))
    values += re.findall(r"https?://(?:www\.)?(?:youtube\.com/(?:watch\?v=|embed/|shorts/)|youtu\.be/|vimeo\.com/)[^\"'<>\\ ]+", raw, re.I)
    values += re.findall(r"https?://[^\"'<> ]+\.(?:mp4|webm|mov)(?:\?[^\"'<> ]*)?", raw, re.I)
    values += re.findall(r'["\'](?:videoUrl|video_url|contentUrl)["\']\s*:\s*["\']([^"\']+)', raw, re.I)
    out = []
    for value in values:
        value = value.replace("\\/", "/")
        url = canonical_url(value, base_url)
        if url and is_video_url(url):
            out.append(url)
    return list(dict.fromkeys(out))


def video_search_queries(candidate: dict[str, Any], category: str) -> list[str]:
    name = candidate.get("name", "")
    return [
        f'site:youtube.com "{name}" official product launch video',
        f'site:youtube.com "{name}" {category} demo',
        f'"{name}" official product video',
        f'site:vimeo.com "{name}" product video',
    ]


def collect_video_candidates(candidate: dict[str, Any], page: dict[str, Any], client: SearchClient,
                             category: str) -> list[dict[str, Any]]:
    items: list[dict[str, Any]] = []
    for url in collect_embeds(page, page.get("final_url") or page.get("url", "")):
        items.append({"url": url, "title": page.get("title", ""), "from_official_page": True,
                      "query": "official page embed", "provider": "page"})
    for query in video_search_queries(candidate, category):
        # YouTube's own result page is the most reliable source of videos; general web search
        # frequently returns only articles about a launch.
        for row in client.youtube_search(query, 12):
            items.append({"url": row["url"], "title": row.get("title", ""),
                          "from_official_page": False, "query": query,
                          "provider": row.get("provider", ""), "channel": row.get("channel", ""),
                          "retrieved_at": row.get("retrieved_at", "")})
        for row in client.search(query, 5):
            if is_video_url(row.get("url", "")):
                items.append({"url": row["url"], "title": row.get("title", ""),
                              "from_official_page": False, "query": query,
                              "provider": row.get("provider", ""), "retrieved_at": row.get("retrieved_at", "")})
    return items


def oembed(url: str, timeout: int = 20) -> dict[str, Any]:
    yt = youtube_id(url)
    vm = vimeo_id(url)
    if yt:
        endpoint = "https://www.youtube.com/oembed?format=json&url=" + urllib.parse.quote(url, safe="")
    elif vm:
        endpoint = "https://vimeo.com/api/oembed.json?url=" + urllib.parse.quote(url, safe="")
    else:
        return {}
    try:
        req = urllib.request.Request(endpoint, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=timeout) as response:
            return json.load(response)
    except Exception:
        return {}


def score_video(item: dict[str, Any], candidate: dict[str, Any], metadata: dict[str, Any]) -> tuple[float, list[str]]:
    title = (metadata.get("title") or item.get("title") or "").lower()
    author = (metadata.get("author_name") or item.get("channel") or "").lower()
    tokens = brand_tokens(candidate.get("name", ""), candidate.get("domain", ""))
    score, reasons = 0.0, []
    if item.get("from_official_page"):
        score += 8
        reasons.append("embedded on official product page")
    if tokens and any(t == author or t in title for t in tokens):
        score += 4
        reasons.append("title or channel matches competitor")
    else:
        score -= 3
        reasons.append("title/channel does not match competitor")
    if any(w in title for w in VIDEO_TITLE_WORDS):
        score += 2
        reasons.append("launch/demo wording in title")
    if any(w in title for w in NEGATIVE_VIDEO_WORDS):
        score -= 4
        reasons.append("review/tutorial wording")
    if candidate.get("domain") and candidate["domain"].split(".")[0] in author:
        score += 3
        reasons.append("official-looking author")
    if any(w in title for w in {"introducing", "launch", "trailer", "official"}):
        score += 1.5
        reasons.append("launch-style title")
    return score, reasons


def probe_duration(url: str, timeout: int = 30) -> Optional[float]:
    # ffprobe needs a seekable source for some containers. Try a small bounded download first;
    # probing a remote URL directly can spend the full timeout on a page that never exposes
    # duration to ffprobe.
    if url.startswith(("http://", "https://")):
        try:
            proc = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=duration",
                                   "-of", "default=nw=1:nk=1", url], capture_output=True,
                                  text=True, timeout=timeout)
            return float(proc.stdout.strip()) if proc.stdout.strip() else None
        except (subprocess.TimeoutExpired, ValueError):
            return None
    proc = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "format=duration",
                           "-of", "default=nw=1:nk=1", url],
                          capture_output=True, text=True, timeout=timeout + 10)
    try:
        return float(proc.stdout.strip())
    except (TypeError, ValueError):
        return None


def choose_video(candidates: list[dict[str, Any]], competitor: dict[str, Any],
                 allow_unverified: bool = False, min_duration: float = 5.0) -> dict[str, Any]:
    seen = set()
    ranked = []
    for item in candidates:
        key = video_key(item.get("url", ""))
        if not key or key in seen:
            continue
        seen.add(key)
        meta = oembed(item["url"])
        score, reasons = score_video(item, competitor, meta)
        ranked.append({**item, "key": key, "metadata": meta, "score": score, "reasons": reasons})
    ranked.sort(key=lambda x: -x["score"])
    if not ranked:
        return {"status": "not_found", "error": "no video result", "candidates": []}

    # Probing every URL serially was the slowest part of discovery. Probe a small ranked shortlist
    # in parallel; reject the page's decorative hero loop by its measured duration.
    shortlist = ranked[:6]
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(6, len(shortlist))) as pool:
        durations = list(pool.map(
            lambda item: None if youtube_id(item["url"]) or vimeo_id(item["url"])
            else probe_duration(item["url"], timeout=20), shortlist))
    for item, duration in zip(shortlist, durations):
        item["duration"] = duration
        if duration is not None and duration < min_duration:
            item["reasons"].append(f"too short to be a film ({duration:.1f}s)")
            item["score"] -= 10
    shortlist.sort(key=lambda x: -x["score"])
    best = shortlist[0]
    if best["score"] < 2 and not allow_unverified:
        return {"status": "unverified", "error": "no sufficiently official video", "candidates": shortlist[:5]}
    return {"status": "selected", **best, "candidates": shortlist[:5]}


def yt_dlp_download(url: str, target_dir: Path, slug: str, max_filesize: str = "250M") -> dict[str, Any]:
    target_dir.mkdir(parents=True, exist_ok=True)
    template = str(target_dir / (slug + ".%(ext)s"))
    cmd = [sys.executable, "-m", "yt_dlp", "--no-playlist", "--no-progress", "--no-warnings",
           "--write-info-json", "--write-subs", "--write-auto-subs",
           "--sub-langs", "en,en-orig,zh,zh-Hans,zh-CN", "--sub-format", "vtt",
           "--max-filesize", max_filesize, "--socket-timeout", "20", "--retries", "2",
           "-f", "bv*[height<=1080]+ba/b[height<=1080]/b", "--merge-output-format", "mp4",
           "-o", template, url]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=900)
    files = sorted(target_dir.glob(slug + ".*"))
    videos = [p for p in files if p.suffix.lower() in {".mp4", ".webm", ".mkv", ".mov", ".m4v"}]
    low = (proc.stdout + "\n" + proc.stderr).lower()
    blocked = any(x in low for x in ("confirm you’re not a bot", "confirm you're not a bot",
                                      "sign in to confirm", "login_required"))
    return {"ok": proc.returncode == 0 and bool(videos), "returncode": proc.returncode,
            "blocked": blocked,
            "stdout": proc.stdout[-3000:], "stderr": proc.stderr[-5000:],
            "video": str(videos[0]) if videos else "", "files": [str(p) for p in files]}


def direct_download(url: str, target_dir: Path, slug: str) -> dict[str, Any]:
    target_dir.mkdir(parents=True, exist_ok=True)
    data, content_type, final_url = fetch_bytes(url)
    suffix = Path(urllib.parse.urlsplit(final_url).path).suffix.lower()
    if suffix not in {".mp4", ".webm", ".mov", ".m4v"}:
        suffix = ".webm" if "webm" in content_type else ".mp4"
    path = target_dir / (slug + suffix)
    path.write_bytes(data)
    return {"ok": True, "returncode": 0, "stdout": "", "stderr": "", "video": str(path),
            "files": [str(path)], "final_url": final_url}


def youtube_still(url: str, target_dir: Path, slug: str) -> dict[str, Any]:
    """Save a stamped preview when the video stream is login-gated.

    This does not substitute for a teardown. It preserves enough visual evidence to review the
    official film and makes the gap explicit instead of leaving an empty reference row.
    """
    vid = youtube_id(url)
    if not vid:
        return {"ok": False, "error": "not a YouTube URL"}
    target_dir.mkdir(parents=True, exist_ok=True)
    for name in ("maxresdefault.jpg", "hqdefault.jpg"):
        try:
            # Use a direct request because fetch_bytes follows the UA and size constraints meant
            # for media files, and some image CDNs reject that exact request shape.
            src = f"https://i.ytimg.com/vi/{vid}/{name}"
            req = urllib.request.Request(src, headers={"User-Agent": UA, "Accept": "image/jpeg"})
            with urllib.request.urlopen(req, timeout=15) as response:
                data = response.read(2_000_000)
            if data[:2] != b"\xff\xd8":
                continue
            path = target_dir / (slug + "-youtube-preview.jpg")
            path.write_bytes(data)
            return {"ok": True, "preview": str(path), "source": src}
        except Exception:
            continue
    return {"ok": False, "error": "thumbnail unavailable"}


def parse_vtt(path: Path) -> list[dict[str, Any]]:
    text = path.read_text(encoding="utf-8", errors="ignore")
    cues = []
    blocks = re.split(r"\n\s*\n", text.replace("\r", ""))
    for block in blocks:
        lines = [x.strip() for x in block.splitlines() if x.strip()]
        timing = next((i for i, x in enumerate(lines) if "-->" in x), -1)
        if timing < 0:
            continue
        start, end = [x.strip().split()[0] for x in lines[timing].split("-->", 1)]
        content = " ".join(lines[timing + 1:])
        content = re.sub(r"<[^>]+>", "", content)
        content = html.unescape(re.sub(r"\s+", " ", content)).strip()
        if content and content not in {"[Music]", "[Applause]"}:
            cues.append({"start": vtt_time(start), "end": vtt_time(end), "text": content})
    # YouTube VTT often repeats the previous line; collapse consecutive duplicates.
    deduped = []
    for cue in cues:
        if not deduped or cue["text"] != deduped[-1]["text"]:
            deduped.append(cue)
    return deduped


def vtt_time(value: str) -> float:
    parts = value.replace(",", ".").split(":")
    try:
        if len(parts) == 3:
            return round(int(parts[0]) * 3600 + int(parts[1]) * 60 + float(parts[2]), 3)
        return round(int(parts[0]) * 60 + float(parts[1]), 3)
    except Exception:
        return 0.0


def choose_transcript(download_dir: Path, slug: str) -> dict[str, Any]:
    files = sorted(download_dir.glob(slug + "*.vtt"))
    if not files:
        return {"status": "unavailable", "source": "", "text": "", "cues": []}
    def rank(p: Path) -> tuple[int, int]:
        name = p.name.lower()
        lang = 0
        if ".zh" in name:
            lang = 3
        elif ".en-orig" in name:
            lang = 2
        elif ".en" in name:
            lang = 1
        auto_penalty = 1 if re.search(r"\.en-en\.|\.zh-[a-z]{2}\.", name) else 0
        return lang, -auto_penalty
    best = sorted(files, key=rank, reverse=True)[0]
    cues = parse_vtt(best)
    text = "\n".join(c["text"] for c in cues)
    transcript = {"status": "ok" if text else "empty", "source": str(best), "language": best.suffixes,
                  "cues": cues, "text": text,
                  "first_3s": " ".join(c["text"] for c in cues if c["start"] < 3)[:600],
                  "last_10s": " ".join(c["text"] for c in cues if c["end"] >= (cues[-1]["end"] - 10 if cues else 0))[-600:]}
    (download_dir / (slug + ".transcript.txt")).write_text(text, encoding="utf-8")
    return transcript


def whisper_transcript(video: Path, download_dir: Path, slug: str) -> dict[str, Any]:
    """Optional ASR fallback for films that ship without captions.

    This is deliberately opt-in: it sends an excerpt of the reference film to the configured
    transcription endpoint. Set TRANSCRIBE_ENDPOINT / TRANSCRIBE_MODEL / TRANSCRIBE_API_KEY.
    """
    endpoint = os.environ.get("TRANSCRIBE_ENDPOINT", "").strip()
    model = os.environ.get("TRANSCRIBE_MODEL", "").strip()
    key = os.environ.get("TRANSCRIBE_API_KEY", "").strip()
    if not endpoint or not model:
        return {"status": "not_configured",
                "reason": "set TRANSCRIBE_ENDPOINT / TRANSCRIBE_MODEL / TRANSCRIBE_API_KEY"}
    clip = download_dir / (slug + ".asr.m4a")
    proc = subprocess.run(["ffmpeg", "-y", "-v", "error", "-i", str(video), "-t", "600",
                           "-vn", "-ac", "1", "-ar", "16000", "-b:a", "48k", str(clip)],
                          capture_output=True, text=True, timeout=300)
    if proc.returncode != 0 or not clip.exists():
        return {"status": "failed", "error": (proc.stderr or "audio extraction failed")[-500:]}
    boundary = "----xsai" + str(int(time.time()))
    parts = []
    for name, value in (("model", model), ("response_format", "verbose_json")):
        parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"{name}\"\r\n\r\n"
                     f"{value}\r\n".encode())
    parts.append(f"--{boundary}\r\nContent-Disposition: form-data; name=\"file\"; filename=\"{clip.name}\"\r\n"
                 f"Content-Type: audio/mp4\r\n\r\n".encode() + clip.read_bytes() + b"\r\n")
    body = b"".join(parts) + f"--{boundary}--\r\n".encode()
    headers = {"Content-Type": "multipart/form-data; boundary=" + boundary, "User-Agent": UA}
    if key:
        headers["Authorization"] = "Bearer " + key
    try:
        req = urllib.request.Request(endpoint, data=body, headers=headers)
        with urllib.request.urlopen(req, timeout=900) as response:
            data = json.load(response)
        text = (data.get("text") or "").strip()
        segments = [{"start": round(float(s.get("start", 0)), 3), "end": round(float(s.get("end", 0)), 3),
                     "text": str(s.get("text", "")).strip()}
                    for s in (data.get("segments") or []) if str(s.get("text", "")).strip()]
        transcript = {"status": "ok" if text else "empty", "source": "asr:" + endpoint,
                      "model": model, "text": text, "cues": segments,
                      "first_3s": " ".join(s["text"] for s in segments if s["start"] < 3)[:600],
                      "last_10s": text[-600:]}
        (download_dir / (slug + ".transcript.txt")).write_text(text, encoding="utf-8")
        return transcript
    except Exception as exc:  # noqa: BLE001
        return {"status": "failed", "error": str(exc)[:500]}


def read_video_info(download_dir: Path, slug: str) -> dict[str, Any]:
    info_files = sorted(download_dir.glob(slug + "*.info.json"))
    if not info_files:
        return {}
    try:
        return json.loads(info_files[0].read_text(encoding="utf-8"))
    except Exception:
        return {}


def run_json_script(cmd: list[str], out_path: Path) -> dict[str, Any]:
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=1200)
    rec = {"ok": proc.returncode == 0, "returncode": proc.returncode,
           "stdout": proc.stdout[-3000:], "stderr": proc.stderr[-5000:], "out": str(out_path)}
    if out_path.exists():
        try:
            rec["data"] = json.loads(out_path.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            rec["parse_error"] = str(exc)
    return rec


def collect_reference(candidate: dict[str, Any], client: SearchClient, category: str,
                      out_dir: Path, cache_dir: Path, allow_unverified: bool,
                      download: bool, make_sheets: bool) -> dict[str, Any]:
    slug = slugify(candidate.get("name", "") or candidate.get("domain", ""))
    errors = []
    page = collect_page(candidate, client, category, out_dir)
    if page.get("error") and page.get("status") != "ok":
        errors.append("page: " + page["error"])
    raw_page: dict[str, Any] = {}
    try:
        raw_page = fetch_html(page.get("final_url") or page.get("url", ""), timeout=client.timeout)
    except Exception as exc:  # noqa: BLE001
        errors.append("page html: " + str(exc)[:300])
    video_candidates = collect_video_candidates(candidate, raw_page or page, client, category)
    selected = choose_video(video_candidates, candidate, allow_unverified=allow_unverified)
    ref = {"id": slug, "competitor": candidate, "page": page, "video": selected,
           "transcript": {"status": "not_attempted"}, "download": {"ok": False},
           "teardown": {"ok": False}, "sheets": {"ok": False}, "errors": errors,
           "retrieved_at": utc_now()}
    if selected.get("status") != "selected":
        errors.append("video: " + selected.get("error", "not found"))
        return ref
    url = selected["url"]
    media_dir = cache_dir / slug
    if download:
        try:
            if youtube_id(url) or vimeo_id(url):
                dl = yt_dlp_download(url, media_dir, slug)
            else:
                dl = direct_download(url, media_dir, slug)
        except Exception as exc:  # noqa: BLE001
            dl = {"ok": False, "error": str(exc)[:500], "video": "", "files": []}
        ref["download"] = dl
        if not dl.get("ok"):
            errors.append("download: " + (dl.get("error") or dl.get("stderr", "")[-500:]))
            if dl.get("blocked"):
                # Keep the official URL and the reason. A login wall is evidence about what we
                # could not observe, not permission to write a synthetic teardown.
                ref["video"]["status"] = "blocked"
                ref["video"]["blocked_reason"] = "YouTube requested sign-in / bot verification"
                ref["transcript"] = {"status": "blocked", "reason": "video page requested sign-in"}
                preview = youtube_still(selected.get("url", ""), media_dir, slug)
                if preview.get("ok"):
                    ref["video"]["preview"] = preview
            elif dl.get("ok") and not dl.get("video"):
                errors.append("download: completed without a video file")
            return ref
        if not dl.get("video"):
            errors.append("download: completed without a video file")
            return ref
        video_path = Path(dl["video"])
        info = read_video_info(media_dir, slug)
        if info:
            ref["video_metadata"] = {k: info.get(k) for k in (
                "id", "title", "description", "uploader", "uploader_id", "channel", "channel_url",
                "duration", "upload_date", "view_count", "like_count", "webpage_url", "thumbnail")}
            ref["video_copy"] = extract_copy_elements(info.get("description", ""), info.get("title", ""))
        transcript = choose_transcript(media_dir, slug)
        if transcript.get("status") != "ok":
            asr = whisper_transcript(video_path, media_dir, slug)
            if asr.get("status") == "ok":
                transcript = asr
            elif asr.get("status") not in {"not_configured"}:
                errors.append("ASR: " + (asr.get("error") or asr.get("reason", "failed")))
        ref["transcript"] = transcript
        if transcript.get("status") != "ok":
            errors.append("transcript: no captions and no ASR result")
        if video_path.exists():
            teardown_path = out_dir / "teardown" / f"{slug}.json"
            cmd = [sys.executable, str(Path(__file__).with_name("teardown_video.py")), str(video_path),
                   "--out", str(teardown_path), "--label", candidate.get("name", slug)]
            ref["teardown"] = run_json_script(cmd, teardown_path)
            if not ref["teardown"].get("ok"):
                errors.append("teardown: " + ref["teardown"].get("stderr", "")[-500:])
            if make_sheets:
                sheet_dir = out_dir / "sheets" / slug
                cmd = [sys.executable, str(Path(__file__).with_name("make_frame_sheets.py")), str(video_path),
                       "--out", str(sheet_dir), "--label", candidate.get("name", slug),
                       "--window", "8", "--grid", "3"]
                proc = subprocess.run(cmd, capture_output=True, text=True, timeout=900)
                ref["sheets"] = {"ok": proc.returncode == 0, "dir": str(sheet_dir),
                                 "returncode": proc.returncode, "stderr": proc.stderr[-2000:]}
                if proc.returncode != 0:
                    errors.append("sheets: " + proc.stderr[-300:])
    return ref


def collect_with_deadline(candidate: dict[str, Any], client: SearchClient, category: str,
                          out_dir: Path, cache_dir: Path, allow_unverified: bool,
                          download: bool, make_sheets: bool, deadline_s: int) -> dict[str, Any]:
    """Run one competitor in an isolated daemon thread and return an explicit timeout result."""
    result: dict[str, Any] = {}
    finished = threading.Event()

    def work() -> None:
        try:
            result.update(collect_reference(candidate, client, category, out_dir, cache_dir,
                                            allow_unverified, download, make_sheets))
        except Exception as exc:  # noqa: BLE001
            result.update({"id": slugify(candidate.get("name", "candidate")), "competitor": candidate,
                           "page": {}, "video": {"status": "failed", "error": str(exc)[:500]},
                           "transcript": {"status": "not_attempted"}, "download": {"ok": False},
                           "teardown": {"ok": False}, "sheets": {"ok": False},
                           "errors": ["collection: " + str(exc)[:500]], "retrieved_at": utc_now()})
        finally:
            finished.set()

    threading.Thread(target=work, daemon=True).start()
    if not finished.wait(deadline_s):
        return {"id": slugify(candidate.get("name", "candidate")), "competitor": candidate,
                "page": {}, "video": {"status": "timeout", "error": f"candidate exceeded {deadline_s}s"},
                "transcript": {"status": "not_attempted"}, "download": {"ok": False},
                "teardown": {"ok": False}, "sheets": {"ok": False},
                "errors": [f"collection exceeded {deadline_s}s"], "retrieved_at": utc_now()}
    return result


def maybe_run_vision(out_dir: Path, refs: list[dict[str, Any]]) -> dict[str, Any]:
    endpoint = os.environ.get("VISION_ENDPOINT", "")
    model = os.environ.get("VISION_MODEL", "")
    key = os.environ.get("VISION_API_KEY", "")
    if not endpoint or not model or not key:
        return {"status": "skipped", "reason": "set VISION_ENDPOINT / VISION_MODEL / VISION_API_KEY"}
    sheet_root = out_dir / "sheets"
    films = [r["id"] for r in refs if (sheet_root / r["id"] / "sheet_manifest.json").exists()]
    if not films:
        return {"status": "skipped", "reason": "no frame sheets"}
    cmd = [sys.executable, str(Path(__file__).with_name("vision_teardown.py")),
           "--sheets", str(sheet_root), "--out", str(out_dir / "analyses"),
           "--films", ",".join(films), "--jobs", "2"]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=2400)
    return {"status": "ok" if proc.returncode == 0 else "failed", "returncode": proc.returncode,
            "stdout": proc.stdout[-3000:], "stderr": proc.stderr[-5000:]}


def metric_summary(teardown: dict[str, Any]) -> dict[str, Any]:
    data = teardown.get("data") or {}
    a = data.get("A_structure") or {}
    b = data.get("B_motion") or {}
    c = data.get("C_text") or {}
    d = data.get("D_sound") or {}
    e = data.get("E_beat") or {}
    f = data.get("F_color") or {}
    return {
        "duration_s": (data.get("probe") or {}).get("duration"),
        "shots": a.get("n_shots"), "avg_shot_s": a.get("avg_shot_s"),
        "cuts_per_sec": a.get("cuts_per_sec"),
        "global_motion": b.get("global_motion_mean"), "local_motion": b.get("local_motion_mean"),
        "motion_coverage": b.get("motion_coverage_mean"), "dead_pair_ratio": b.get("dead_pair_ratio"),
        "text_coverage": c.get("text_coverage_ratio"), "char_density": c.get("char_density_mean"),
        "sound_dynamic_range_db": d.get("dynamic_range_db"),
        "tempo_bpm": e.get("tempo_bpm"),
        "beat_offset_ratio": e.get("beat_offset_over_period"),
        "color_saturation": f.get("sat_mean"), "color_richness": f.get("color_richness"),
    }


def median_numeric(values: Iterable[Any]) -> Optional[float]:
    nums = sorted(float(v) for v in values if isinstance(v, (int, float)))
    if not nums:
        return None
    n = len(nums)
    return nums[n // 2] if n % 2 else (nums[n // 2 - 1] + nums[n // 2]) / 2


def repeated_phrases(refs: list[dict[str, Any]], min_refs: int = 2, limit: int = 20) -> list[dict[str, Any]]:
    docs = []
    for ref in refs:
        page = ref.get("page", {}).get("copy_elements", {})
        transcript = ref.get("transcript", {}).get("text", "")
        text = " ".join(page.get("sentences", [])[:40]) + " " + transcript
        docs.append(text.lower())
    counts: Counter[str] = Counter()
    for text in docs:
        tokens = re.findall(r"[a-z][a-z0-9'-]{2,}|[\u4e00-\u9fff]{2,}", text)
        grams = set()
        for n in (2, 3, 4):
            for i in range(len(tokens) - n + 1):
                gram = " ".join(tokens[i:i + n])
                if not any(tok in EN_STOPWORDS for tok in gram.split()):
                    grams.add(gram)
        counts.update(grams)
    rows = []
    for phrase, count in counts.most_common(200):
        if count >= min_refs:
            rows.append({"phrase": phrase, "reference_count": count})
        if len(rows) >= limit:
            break
    return rows


def build_synthesis(refs: list[dict[str, Any]]) -> dict[str, Any]:
    metrics = {r["id"]: metric_summary(r.get("teardown", {})) for r in refs
               if r.get("teardown", {}).get("ok")}
    keys = ["duration_s", "shots", "avg_shot_s", "cuts_per_sec", "global_motion", "local_motion",
            "motion_coverage", "dead_pair_ratio", "text_coverage", "char_density", "tempo_bpm",
            "beat_offset_ratio", "color_saturation", "color_richness"]
    benchmarks = {}
    for key in keys:
        vals = [m.get(key) for m in metrics.values()]
        benchmarks[key] = {"median": median_numeric(vals),
                           "min": min((float(v) for v in vals if isinstance(v, (int, float))), default=None),
                           "max": max((float(v) for v in vals if isinstance(v, (int, float))), default=None),
                           "n": sum(isinstance(v, (int, float)) for v in vals)}
    return {"metrics": metrics, "benchmarks": benchmarks,
            "repeated_phrases": repeated_phrases(refs, min_refs=min(3, max(2, (len(refs) + 1) // 2))),
            "n_refs": len(refs)}


def fmt_num(value: Any, digits: int = 2) -> str:
    if value is None:
        return "not measured"
    if isinstance(value, float):
        return f"{value:.{digits}f}"
    return str(value)


def md_escape(value: Any) -> str:
    return str(value or "").replace("|", "\\|").replace("\n", " ")[:240]


def build_report(product: dict[str, Any], queries: list[str], candidates: list[dict[str, Any]],
                 refs: list[dict[str, Any]], all_refs: list[dict[str, Any]], synthesis: dict[str, Any],
                 client: SearchClient, vision: dict[str, Any], target: int) -> str:
    lines = ["# Product-specific reference study", "",
             f"Generated: {utc_now()}  ",
             f"Product: **{md_escape(product.get('name'))}**  ",
             f"Category: {md_escape(product.get('category'))}  ",
             f"Audience: {md_escape(product.get('audience')) or 'not specified'}  ",
             f"Positioning: {md_escape(product.get('positioning')) or 'not specified'}", "",
             "## Selection method", "",
             "This run did not start from a fixed list of famous films. It searched from the product brief, "
             "kept source evidence for every candidate, preferred official product domains, and only used "
             "videos that matched the competitor and had a plausible official source. Unverified items are "
             "reported as gaps rather than silently promoted to references.", "",
             f"- Search provider calls: `{dict(client.provider_counts)}`",
             f"- References analyzed: **{len(refs)}** / target **{target}**",
             f"- Semantic pass: **{vision.get('status')}**"
             + (f" ({vision.get('reason')})" if vision.get("reason") else ""), ""]

    lines += ["## Discovery queries", ""]
    lines += [f"- `{q}`" for q in queries]
    lines += ["", "## Competitor funnel", "",
              "| # | Candidate | Domain | Score | Source | Evidence |", "|---|---|---|---:|---|---|"]
    for i, c in enumerate(candidates, 1):
        ev = (c.get("evidence") or [{}])[0].get("url", "")
        lines.append(f"| {i} | {md_escape(c.get('name'))} | {md_escape(c.get('domain'))} | "
                     f"{fmt_num(c.get('score'), 1)} | {md_escape(c.get('source'))} | {md_escape(ev)} |")

    lines += ["", "## References", ""]
    # References are presented in the order they were selected, but if the caller passed a
    # target below the number of measured films, keep the full set in the JSON and only label
    # the first target items as the measured benchmark.
    for i, ref in enumerate(refs, 1):
        c = ref["competitor"]
        page = ref.get("page", {})
        video = ref.get("video", {})
        meta = video.get("metadata") or ref.get("video_metadata") or {}
        preview = video.get("preview") or {}
        lines += [f"### {i}. {c.get('name')}", ""]
        if video.get("status") == "blocked":
            lines += [f"> Video stream was not obtainable: **{video.get('blocked_reason')}**. "
                      "The official URL is recorded; no synthetic teardown was produced.", ""]
        lines += [f"- Official page: {page.get('url') or 'not found'}",
                  f"- Page title: {md_escape(page.get('title'))}",
                  f"- Video: {video.get('url') or 'not found'}",
                  f"- Video title: {md_escape(meta.get('title') or video.get('title'))}",
                  f"- Video author: {md_escape(meta.get('author_name') or meta.get('channel') or meta.get('uploader'))}",
                  f"- Selection reasons: {', '.join(video.get('reasons') or []) or 'not available'}",
                  f"- Transcript: **{ref.get('transcript', {}).get('status', 'not attempted')}**",
                  f"- Local video: `{(ref.get('download') or {}).get('video') or 'not downloaded'}`", ""]
        if preview.get("ok"):
            lines += [f"- Thumbnail evidence: `{preview.get('preview')}`", ""]
        metrics = synthesis.get("metrics", {}).get(ref["id"], {})
        lines += ["| Metric | Value |", "|---|---:|"]
        for key in ("duration_s", "shots", "avg_shot_s", "cuts_per_sec", "motion_coverage",
                    "dead_pair_ratio", "tempo_bpm", "beat_offset_ratio"):
            lines.append(f"| {key} | {fmt_num(metrics.get(key))} |")
        lines.append("")
        page_copy = page.get("copy_elements", {})
        if page_copy.get("headings"):
            lines.append("Landing-page headings: " + "; ".join(page_copy["headings"][:8]))
            lines.append("")
        if page_copy.get("claims"):
            lines.append("Claim candidates: " + "; ".join(page_copy["claims"][:6]))
            lines.append("")
        transcript = ref.get("transcript", {})
        if transcript.get("first_3s"):
            lines += ["Hook / first 3s transcript:", "", f"> {transcript['first_3s']}", ""]
        if transcript.get("last_10s"):
            lines += ["Close / final 10s transcript:", "", f"> {transcript['last_10s']}", ""]

    lines += ["## Cross-reference patterns", "",
              "The following are **candidates**, not eternal rules. Adopt a pattern only when it is supported "
              "by at least two references and by a concrete edit you can implement.", ""]
    for phrase in synthesis.get("repeated_phrases", []):
        lines.append(f"- `{phrase['phrase']}` appeared in {phrase['reference_count']} references")
    if not synthesis.get("repeated_phrases"):
        lines.append("- No repeated phrase passed the cross-reference threshold.")
    lines += ["", "## Metric benchmarks", "",
              "| Metric | Median | Min | Max | N |", "|---|---:|---:|---:|---:|"]
    for key, value in synthesis.get("benchmarks", {}).items():
        lines.append(f"| {key} | {fmt_num(value.get('median'))} | {fmt_num(value.get('min'))} | "
                     f"{fmt_num(value.get('max'))} | {value.get('n')} |")

    lines += ["", "## Copy bank", "",
              "The complete page snapshots are in `copy/`; transcripts are in the cache directory and "
              "the report records their availability.", ""]
    for ref in refs:
        page = ref.get("page", {}).get("copy_elements", {})
        lines += [f"### {ref['competitor'].get('name')}", "",
                  "Headings: " + ("; ".join(page.get("headings", [])[:10]) or "not captured"),
                  "", "CTAs: " + ("; ".join(page.get("ctas", [])[:10]) or "not captured"), "",
                  "Claims: " + ("; ".join(page.get("claims", [])[:10]) or "not captured"), ""]

    lines += ["## Evidence gaps", ""]
    gaps = []
    for ref in refs:
        gaps += [f"- {ref['competitor'].get('name')}: {e}" for e in ref.get("errors", [])]
    if not gaps:
        gaps = ["- No gaps recorded for the selected references."]
    lines += gaps
    blocked = [r for r in all_refs if r.get("video", {}).get("status") == "blocked"]
    if blocked:
        lines += ["", "## Blocked official videos", ""]
        for ref in blocked:
            lines.append(f"- {ref['competitor'].get('name')}: {ref.get('video', {}).get('url')} "
                         f"({ref.get('video', {}).get('blocked_reason')})")
    lines += ["", "## Source ledger", ""]
    for ref in refs:
        page = ref.get("page", {})
        video = ref.get("video", {})
        lines.append(f"- {ref['competitor'].get('name')}: page {page.get('url') or 'not found'} "
                     f"(retrieved {page.get('retrieved_at') or 'n/a'}); video {video.get('url') or 'not found'} "
                     f"(confidence: {fmt_num(video.get('score'), 1)})")
    if client.errors:
        lines += ["", "Search/extraction errors are retained in `references.json` under `provider_errors`."]
    return "\n".join(lines) + "\n"


def save_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")


def main() -> int:
    ap = argparse.ArgumentParser(description="Discover product-specific competitors, promo videos, copy, and teardown evidence")
    ap.add_argument("--product-name", required=True)
    ap.add_argument("--category", required=True, help="Product category, e.g. 'AI video editor'")
    ap.add_argument("--positioning", default="", help="One-line product value proposition")
    ap.add_argument("--audience", default="", help="Target audience")
    ap.add_argument("--brief-file", default="", help="Optional Markdown brief merged into the product context")
    ap.add_argument("--product-url", default="", help="Your own product URL, used to avoid self-references")
    ap.add_argument("--competitors", action="append", default=[], help="Optional Name or Name=URL; repeatable")
    ap.add_argument("--category-terms", default="", help="Comma-separated short product nouns for search; overrides automatic extraction")
    ap.add_argument("--languages", default="en,zh", help="Comma-separated query/subtitle languages")
    ap.add_argument("--target-references", type=int, default=3)
    ap.add_argument("--max-competitors", type=int, default=6)
    ap.add_argument("--out", type=Path, default=Path("reference-study"))
    ap.add_argument("--cache-dir", type=Path,
                    default=Path(os.environ.get("XSAI_REFERENCE_CACHE", "~/.cache/xsai-promo-video/references")).expanduser())
    ap.add_argument("--no-download", action="store_true", help="Discover and report without downloading video")
    ap.add_argument("--no-sheets", action="store_true", help="Skip contact sheets")
    ap.add_argument("--allow-unverified", action="store_true", help="Allow low-confidence videos; they remain marked")
    ap.add_argument("--candidate-timeout", type=int,
                    default=int(os.environ.get("REFERENCE_CANDIDATE_TIMEOUT", "240")),
                    help="Seconds allowed per competitor before recording a timeout")
    ap.add_argument("--planner-endpoint", default=os.environ.get("REFERENCE_PLANNER_ENDPOINT", ""))
    ap.add_argument("--planner-model", default=os.environ.get("REFERENCE_PLANNER_MODEL", ""))
    ap.add_argument("--planner-api-key", default=os.environ.get("REFERENCE_PLANNER_API_KEY", ""))
    ap.add_argument("--json", dest="json_out", type=Path, default=None)
    args = ap.parse_args()

    out_dir = args.out.expanduser().resolve()
    cache_dir = args.cache_dir.expanduser().resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    brief = ""
    if args.brief_file:
        brief = Path(args.brief_file).expanduser().read_text(encoding="utf-8", errors="ignore")
    product = {"name": args.product_name, "category": args.category, "positioning": args.positioning,
               "audience": args.audience, "url": args.product_url, "brief": brief[:20000]}
    languages = [x.strip() for x in args.languages.split(",") if x.strip()]
    category_terms = [x.strip() for x in args.category_terms.split(",") if x.strip()]
    if not category_terms:
        category_terms = extract_category_terms(args.category)
    queries = make_discovery_queries(args.product_name, args.category, args.audience, languages,
                                     dt.datetime.now().year, category_terms)
    client = SearchClient()
    print(f"[1/5] discovering competitors for {args.product_name} ...")
    all_results: list[dict[str, Any]] = []
    for query in queries:
        rows = client.search(query, 6)
        print(f"  {len(rows):2d} results  {query}")
        all_results.extend(rows)
    # Deduplicate search evidence while preserving first-seen order.
    dedup = {}
    for row in all_results:
        dedup[row["url"]] = row
    all_results = list(dedup.values())

    product_domain = root_domain(args.product_url) if args.product_url else ""
    manual = parse_manual_competitors(args.competitors)
    discovered = candidate_from_results(all_results, args.product_name, product_domain,
                                        args.max_competitors, category=args.category,
                                        category_terms=category_terms)
    planner = []
    if args.planner_endpoint and args.planner_model:
        print("  asking configured planner to rank product-specific competitors ...")
        planner = planner_candidates(product, all_results, args.planner_endpoint,
                                     args.planner_model, args.planner_api_key)
    candidates = merge_candidates(manual + planner + discovered, [])[:args.max_competitors]
    save_json(out_dir / "candidates.json", {"queries": queries, "search_results": all_results,
                                            "candidates": candidates})

    print(f"[2/5] collecting official pages and videos for {len(candidates)} candidates ...", flush=True)
    # Page and video discovery is network-bound. Run a few candidates concurrently, but keep the
    # output ordered so the report and JSON stay reproducible.
    refs: list[dict[str, Any]] = [{} for _ in candidates]
    workers = max(1, min(4, len(candidates), int(os.environ.get("REFERENCE_WORKERS", "4"))))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {
            pool.submit(collect_with_deadline, c, client, args.category, out_dir, cache_dir,
                        args.allow_unverified, not args.no_download, not args.no_sheets,
                        args.candidate_timeout): (i, c)
            for i, c in enumerate(candidates)
        }
        for future in concurrent.futures.as_completed(futures):
            i, candidate = futures[future]
            try:
                refs[i] = future.result()
            except Exception as exc:  # noqa: BLE001
                refs[i] = {"id": slugify(candidate.get("name", "candidate")), "competitor": candidate,
                           "page": {}, "video": {"status": "failed", "error": str(exc)[:500]},
                           "transcript": {"status": "not_attempted"}, "download": {"ok": False},
                           "teardown": {"ok": False}, "sheets": {"ok": False},
                           "errors": ["collection: " + str(exc)[:500]], "retrieved_at": utc_now()}
            ref = refs[i]
            print(f"  {i+1}/{len(candidates)} {candidate.get('name')} ({candidate.get('domain') or 'manual'}): "
                  f"{ref.get('video', {}).get('status', 'unknown')}", flush=True)

    # Keep candidates with evidence, but make the target count explicit rather than padding it.
    selected_refs = [r for r in refs if r.get("video", {}).get("status") == "selected"]
    print(f"[3/5] measuring {len(selected_refs)} selected references ...", flush=True)
    print("[4/5] semantic pass ...", flush=True)
    vision = maybe_run_vision(out_dir, selected_refs)
    print(f"  {vision.get('status')}: {vision.get('reason', '')}")
    synthesis = build_synthesis(selected_refs)

    print("[5/5] writing report ...")
    report = build_report(product, queries, candidates, selected_refs, refs, synthesis, client, vision,
                          args.target_references)
    (out_dir / "reference-report.md").write_text(report, encoding="utf-8")
    save_json(out_dir / "rule-candidates.json", synthesis)
    payload = {"schema_version": SCHEMA_VERSION, "generated_at": utc_now(), "product": product,
               "queries": queries, "candidates": candidates, "references": refs,
               "selected_references": selected_refs, "synthesis": synthesis, "vision": vision,
               "provider_counts": dict(client.provider_counts), "provider_errors": client.errors}
    json_path = args.json_out or (out_dir / "references.json")
    save_json(json_path, payload)
    print(f"wrote {out_dir / 'reference-report.md'}")
    print(f"wrote {json_path}")
    if len(selected_refs) < args.target_references:
        print(f"[gate] only {len(selected_refs)} references selected; target is {args.target_references}. "
              "Inspect the report and add --competitors or --allow-unverified if appropriate.",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
