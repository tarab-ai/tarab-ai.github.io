"""Orchestrator counts for the portrait. stdlib only. Run from brain/."""
import json,os,re,collections,statistics
C=[json.loads(l) for l in open('corpus/catalog.jsonl')]
R=[c for c in C if c['read']=='deep']
print('deep papers',len(R),'| span',min(c['year'] for c in R),max(c['year'] for c in R))
print('\n# By decade: papers, solo, mean authors, distinct coauthors, new coauthors')
seen=set()
for d in range(1960,2030,10):
  s=[c for c in R if d<=c['year']<d+10]
  if not s: continue
  co=set(x.split()[-1].replace('Erdős','Erdos').replace('Rödl','Rodl') for c in s for x in c['authors'] if 'Graham' not in x)
  new=co-seen; seen|=co
  print(d,len(s),sum(all('Graham' in x for x in c['authors']) for c in s),round(statistics.mean(len(c['authors']) for c in s),2),len(co),len(new))
print('distinct coauthor surnames',len(seen))
def yr(p):
  m=re.match(r'P-(\d{4})',p); return int(m.group(1)) if m else None
hub=collections.defaultdict(list)
for f in os.listdir('zk/papers'):
  t=open('zk/papers/'+f).read(); m=re.search(r'^hubs:\s*\[(.*)\]',t,re.M)
  if m and yr(f):
    for h in m.group(1).split(','):
      if h.strip(): hub[h.strip()].append(yr(f))
print('\n# Hubs: longest silence (years with no paper) and when it ended')
for h,ys in sorted(hub.items()):
  ys=sorted(set(ys)); gaps=[(b-a,a,b) for a,b in zip(ys,ys[1:])]
  g=max(gaps) if gaps else (0,0,0)
  if g[0]>=10: print(f'{h:45s} silent {g[0]:2d}y  {g[1]}->{g[2]}')

print('\n# Self-forgetting vs returning after a silence')
hubs_of={}
for f in os.listdir('zk/papers'):
  t=open('zk/papers/'+f).read(); m=re.search(r'^hubs:\s*\[(.*)\]',t,re.M)
  hubs_of[f[:-3]]={h.strip() for h in m.group(1).split(',') if h.strip()} if m else set()
def silence_before(p):
  """longest silence ending at paper p over its hubs (years since previous paper in that hub)"""
  y=yr(p); best=0
  for h in hubs_of.get(p,()):
    prev=[x for x in hub[h] if x<y]
    if prev: best=max(best,y-max(prev))
  return best
pairs=[]
for f in os.listdir('zk/papers'):
  t=open('zk/papers/'+f).read(); p=f[:-3]
  for m in re.finditer(r'uncited-precedent`?\s*(?:→|->)\s*\[\[(P-[^\]]+)\]\]',t):
    q=m.group(1)
    if q in hubs_of and yr(q) and yr(p): pairs.append((p,q))
allp=[p for p in hubs_of if yr(p)]
base=sum(silence_before(p)>=5 for p in allp)/len(allp)
forg=sum(silence_before(p)>=5 for p,q in pairs)/len(pairs)
print(f'pairs {len(pairs)}; share of forgetting papers that end a >=5y hub silence: {forg:.2f}  vs all papers: {base:.2f}')
share_hub=sum(bool(hubs_of[p]&hubs_of[q]) for p,q in pairs)/len(pairs)
print(f'share of pairs where citing and forgotten paper share a hub: {share_hub:.2f}')
gaps=sorted(yr(p)-yr(q) for p,q in pairs); print('gap median',statistics.median(gaps),'>=20y:',sum(g>=20 for g in gaps))
