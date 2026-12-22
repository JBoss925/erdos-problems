import urllib.request
import re

urls = [
    'https://www.erdosproblems.com/forum/thread/273',
    'https://www.erdosproblems.com/forum/proof-claims/273',
    'https://raw.githubusercontent.com/veljjanoski/erdos273/main/README.md',
]

for url in urls:
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'Mozilla/5.0'})
        with urllib.request.urlopen(req, timeout=20) as r:
            data = r.read().decode('utf-8', errors='replace')
            print('=== URL:', url, 'LEN:', len(data), '===')
            links = set(re.findall(r'href=["\']([^"\']*(?:proof|claim|273|zenodo|github|arxiv)[^"\']*)["\']', data, re.I))
            if links:
                print('LINKS:', sorted(links))
            text = re.sub(r'<script.*?</script>', '', data, flags=re.S)
            text = re.sub(r'<style.*?</style>', '', text, flags=re.S)
            text = re.sub(r'<[^>]+>', ' ', text)
            text = re.sub(r'\s+', ' ', text).strip()
            print(text)
            print()
    except Exception as e:
        print('=== URL:', url, 'ERR:', e)
