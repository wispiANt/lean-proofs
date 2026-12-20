"""Write finite cover-test trees. All data are untrusted inputs to the Lean checker."""
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import sys
from pathlib import Path

def ix(w):
    return sum(x*9**i for i,x in enumerate(w))

def letters(F):
    return [sorted(set(c))+[len(F)] for c in zip(*F)]

def match(w,v):
    return sum(x==y for x,y in zip(w,v))

@lru_cache(None)
def masks(alpha):
    words=list(product(*alpha))
    D={(i,x):0 for i,c in enumerate(alpha) for x in c}
    for j,w in enumerate(words):
        for a in enumerate(w):
            D[a]|=1<<j
    return words,D

def bits(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

@lru_cache(50000)
def compatible(alpha,l,w):
    words,D=masks(alpha)
    a,b,c,d=(D[x] for x in enumerate(w))
    z=a|b|c|d
    if l==1: return z&~((a&b)|(c&d)|((a|b)&(c|d)))
    if l==2: return z&~((a&b&(c|d))|(c&d&(a|b)))
    return z&~(a&b&c&d)

def choices(F,p,l):
    alpha=tuple(map(tuple,letters(F)))
    words,D=masks(alpha)
    z=(1<<len(words))-1
    for i,w in enumerate(F):
        if i//2!=p:
            z &= compatible(alpha,l,w)
    return [words[j] for j in bits(z)]

def certificate(k,l,F,depth):
    ps=[(p,w) for p in range(k) for w in choices(F,p,l)]
    allset=(1<<len(ps))-1
    masks={(i,x):0 for i,c in enumerate(letters(F)) for x in c}
    parts=[0]*k
    for j,(p,w) in enumerate(ps):
        parts[p]|=1<<j
        for a in enumerate(w):
            masks[a]|=1<<j
    used=[x for x in masks if x[1]<len(F)]
    anchors=sum(1<<ps.index((i//2,w)) for i,w in enumerate(F))
    table={}
    for t in combinations(used,8-k):
        a,b,c,d,*rest=t
        esc=allset^(masks[a]|masks[b]|masks[c]|masks[d]|(masks[rest[0]] if rest else 0))
        if not esc: return (t,[])
        if not esc&anchors: table.setdefault(esc,t)
    tests=sorted(table,key=int.bit_count)
    @lru_cache(None)
    def allow(i):
        p,w=ps[i]
        possible=parts[p]
        row=[allset]+[0]*(l+1)
        for a in enumerate(w):
            x=masks[a]
            possible |= x
            if a[1]<len(F):
                for j in range(l+1,0,-1):
                    row[j]|=row[j-1]&x
        return parts[p]|(possible&~row[-1])
    @lru_cache(None)
    def solve(P,d):
        for E in tests:
            if not E&P: return (table[E],[])
        if d:
            skip=0
            for E in tests:
                if E&skip: continue
                branches=[]
                for j in bits(E&P):
                    S=P&allow(j)
                    child=solve(S,d-1) if S!=P else None
                    if not child:
                        skip|=1<<j
                        break
                    branches.append((ps[j],child))
                else:
                    return table[E],branches
    for d in range(1,depth+1):
        r=solve(allset,d)
        if r:return r

def roots(l):
    A=((0,)*4,(1,)*4)
    for y in choices(A,1,l):
        if match(A[0],y)!=l or list(y)!=sorted(y): continue
        for v in choices(A+(y,),1,l):
            if match(y,v) or sorted(zip(y,v))!=list(zip(y,v)):continue
            yield A+(y,v)

def test_num(t):
    return (1<<(6*len(t)))+sum((i*9+x)*64**j for j,(i,x) in enumerate(t))
def tree(cert):
    t,C=cert
    if not C:return 'leaf '+str(test_num(t))
    return 'branch '+str(test_num(t))+' ['+','.join(f'({p},{ix(w)},{tree(child)})' for (p,w),child in C)+']'
def last(k,l,F):
    if k==3 and all(set(Counter(c).values())=={l+1} for c in zip(*F)):
        return '.balanced'
    proof=certificate(k,l,F,k-2)
    if proof: return '.done ('+tree(proof)+')'
    assert k==4,F
    out=[]
    for t in choices(F,3,l):
        proof=certificate(k,l,F+(t,),2)
        assert proof,(F,t)
        out.append(f'({ix(t)},{tree(proof)})')
    return '.more ['+','.join(out)+']'
def generate(k,l):
    path=Path('Multipartite')/f'Data{k}{l}.lean'
    with path.open('w') as f:
        f.write('module\npublic import Multipartite.Branch\n@[expose] public section\nnamespace Gap.Four.Fast\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
        for j,F in enumerate(roots(l)):
            print(k,l,j,F,flush=True)
            f.write(f'def data{k}{l}_{j} : Data := [\n')
            lines=[]
            for z in choices(F,2,l):
                row=[]
                for w in choices(F+(z,),2,l):
                    if match(z,w) or ix(z)>ix(w): continue
                    row.append(f'({ix(w)},{last(k,l,F+(z,w))})')
                lines.append(f'({ix(z)},['+',\n'.join(row)+'])')
            f.write(',\n'.join(lines)+']\n')
        for j,F in enumerate(roots(l)):
            tag='['+','.join(f'({i//2},!['+','.join(map(str,w))+'])' for i,w in enumerate(F))+']'
            f.write(f'theorem pass{k}{l}_{j} : verify {k} {l} {tag} data{k}{l}_{j} = true := by decide +kernel\n')
        f.write('end Gap.Four.Fast\n')
if __name__=='__main__':
    for case in sys.argv[1:] or ('31','32','41','42','43'):
        generate(*map(int,case))
