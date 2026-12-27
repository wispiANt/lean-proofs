"""Generate kernel-checked witnesses for the averaged word identities.
CertScore verifies every compressed transport instruction. CertDigits uses
a proven bound on total absolute coefficient mass to prevent carries.
"""
import itertools
import json
from pathlib import Path
import sys
from collections import Counter
from transport import transport
import symmetry
import symmetry2

def budget():
    def scale(c,p): return [(c*a,w) for a,w in p]
    def mul(p,q): return [(a*b,w+v) for a,w in p for b,v in q]
    x=[(1,[0]),(1,[1])]
    d=[(1,[2]),(1,[3])]
    k=[(1,[]),(-1,[0])]
    h=[(1,[1])]
    w=x+scale(-1,d)
    def sq(p):return mul(p,p)
    def cube(p):return mul(sq(p),p)
    return (mul(d,scale(20,cube(x))+scale(78,k)+scale(-46,sq(k))+scale(16,cube(k)))
            +mul(w,scale(20,cube(h))+scale(55,sq(h))+scale(60,h))+scale(8,mul(d,w)))

def target(n):
    l=[(c*(n-1)*(n-2)*(n-3),w) for c,w in budget()]
    for t,sgn in [(2,-20),(3,20)]:
        for a,b,d in itertools.product(range(n), repeat=3):
            r=(a==0)+(a==b)+(b==d)+(d==0)
            p=(b==0)+(a==d)+(((a^d) if n==4 else (a+d)%n)==b)
            c=(n**3 if r==4 else 0)-n*n*(r*(r-1)//2)+n*p+2*n*r-6
            for i,j,k in itertools.product(range(2), repeat=3):
                l.append((sgn*c,[t,a*4+i,b*4+j,d*4+k]))
    return l

def regular(n,ii,m,r,b,raw,rowlens):
    out=[]
    for j,x in enumerate(b):
        for (g,v),(c,w),(h,z) in itertools.product(m,x,r):
            for k in range(j,len(b)):
                for a,y in b[k]:
                    out.append((g*c*h*a*raw[k-j]*(1 if k==j else 2),v+w[::-1]+z+y))
        raw=raw[len(b)-j:]
        rowlens.append(len(out))
    return out

def code(w):
    u=1
    for x in w:
        assert x<32
        u=u*32+x
    return u

def pack(l,bits):
    return int.from_bytes(b''.join(x.to_bytes(bits//8,'little') for x in l),'little')

def gather(n):
    bs=json.load(open(f'.lake/basis-{n}.json'))
    den,raw=json.load(open(f'reproduction/four-cutoff-{n}.json'))
    start=84 if n==6 else 42
    arrays=[]
    freq=Counter()
    totals=Counter()
    for ii,(m,(r,b)) in enumerate(bs+[(None,(None,[]))]):
        ends=[]
        fn={start:symmetry.reduction,start+1:symmetry2.reduction}.get(ii,symmetry.reduction3 if ii>=88 else regular)
        if m is None:
            assert not raw
            a=target(n)
        else:
            a=fn(n,ii,m,r,b,raw,ends)
        raw=raw[len(b)*(len(b)+1)//2:]
        l=[]
        for c,w in a:
            t,y=transport(n,w)
            totals[y]+=c*(20 if m is not None else -den)
            freq[y]+=1
            l.append((c,t,y))
        arrays.append((b,ends,l))
    assert not any(totals.values()),(n,totals.most_common(5))
    words=sorted(freq,key=lambda y:-freq[y])
    ix={y:i for i,y in enumerate(words)}
    print(n,len(words),sum(freq.values()),flush=True)
    return arrays,ix,pack(map(code,words),24)

import re,sys
def limbify(txt):
    def split(m):
        u=int(m.group(1),16)
        p=abs(u)
        chunks=[]
        while p:
            chunks.append(hex(p%(1<<4032)))
            p >>= 4032
        return ('-' if u<0 else '')+'(↑(gatherLimbs [\n    '+',\n    '.join(chunks)+']) : ℤ)'
    return 'import Four.CertLimbs\n'+re.sub(r'(?<=: ℤ := )(-?0x[0-9a-f]{5000,})',split,txt)

def module(name,imports,body):
    text=''.join(f'import Four.{lib}\n' for lib in imports)+"""
namespace UI4.Small.Cert.Fast
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.style.longLine false

"""+body+'\nend UI4.Small.Cert.Fast\n'
    # Split long hexadecimal outputs for large cases. Four early n=6
    # modules retain the original direct literal format.
    if (name.startswith('CertProof7_') or
        name.startswith('CertProof6_') and int(name.split('_')[1]) not in (0,1,2,4)):
        text=limbify(text)
    if name in ['CertIdentity5','CertIdentity6','CertIdentity7']:
        text=text.replace('maxHeartbeats 100000000','maxHeartbeats 5000000')
    from modules import write_module
    write_module(Path(f'Four/{name}.lean'), text)

def right(n):
    if n not in (5,7):return
    b=json.load(open(f'.lake/basis-{n}.json'))[43][1][1]
    gs = list(range(0,8*(n-1),8))
    def make(x):
        u=0
        for c,w in x[::-1]:
            y=0 if not w else (w[0]+1 if len(w)==1 else 33+32*w[0]+w[1])
            u=(u<<20)+(c+128)*1225+y
        return f'({len(x)},{hex(u)})'
    pads=[make(symmetry2.tidy([t for k in gs for t in symmetry2.transform(n,k,x)])) for x in b]
    pairs=[(0,0),(8,16),(16,8),(24,24)] if n==5 else [(0,0),(8,24),(16,32),(24,8),(32,16),(40,40)]
    body=f"""def gs{n} : Diff.Moves := {pairs}

def pre{n} := [{','.join(pads)}].map Diff.decodeP

theorem pre{n}_check : b{n}_43.basis.map (Diff.rightP A{n} gs{n}) = pre{n} := by
  apply beq_iff_eq.mp
  decide +kernel

def fastRows{n} := Diff.shared A{n} gs{n} b{n}_43.g b{n}_43.basis pre{n}

theorem fastRows{n}_eq : fastRows{n} = rows2 A{n} b{n}_43 :=
  Diff.shared_eq A{n} gs{n} b{n}_43.g b{n}_43.basis pre{n} pre{n}_check
"""
    if n==7:
        body=body[:body.index("theorem pre7_check")]+"""private theorem parts {u v : List Poly} (k : ℕ)
    (h : u.take k = v.take k) (g : u.drop k = v.drop k) : u = v := by
  exact (List.take_append_drop k u).symm.trans
    ((congrArg₂ List.append h g).trans (List.take_append_drop k v))

theorem pre7_check : b7_43.basis.map (Diff.rightP A7 gs7) = pre7 := by
  apply parts 22 <;> apply parts 11 <;> apply beq_iff_eq.mp <;> decide +kernel
""" + body[body.index("\ndef fastRows7"):]
    module(f'CertRight{n}', ['CertRight','CertAutos',f'CertData{n}'],body)

def generate(n):
    right(n)
    ar,ix,dictionary=gather(n)
    start=84 if n==6 else 42
    size=900 if n!=6 else 650
    partial=[]
    proofs=[]
    keys=f'def dict{n} : ℕ := {hex(dictionary)}\n\n'
    imports=['CertRows','CertAutos',f'CertData{n}','Reduced','Symmetry2']+(['Symmetry3'] if n==6 else [])
    if n in (5,7):imports.append(f'CertRight{n}')
    def leaf(p,l):
        idx=f'{n}_{len(partial)}'
        hints=pack((t+256*ix[w] for c,t,w in l),24)
        a=sum(abs(c) for c,t,w in l)
        v=sum(c<<(56*ix[w]) for c,t,w in l)
        partial.append((len(l),f"""def val{idx} : ℤ := {hex(v)}

theorem check{idx} : score A{n} dict{n} {hex(hints)}
    ({p}) = some ({a},val{idx}) := by decide +kernel

"""))
        return str(a),f'val{idx}',f'(scored m valid{n} _ check{idx})'
    def split(p,l,ends=None):
        q=f'({p}).flatten' if ends else p
        if len(l)<=size:return leaf(q,l)
        if ends and len(ends)>1:
            j=min(range(1,len(ends)),key=lambda j:abs(2*ends[j-1]-len(l)))
            k=ends[j-1]
            first=split(f'({p}).take {j}',l[:k],ends[:j])
            second=split(f'({p}).drop {j}',l[k:],[t-k for t in ends[j:]])
            method=f'Report.rows (ps := {p}) {j}'
        else:
            k=len(l)//2
            first=split(f'({q}).take {k}',l[:k])
            second=split(f'({q}).drop {k}',l[k:])
            method=f'Report.split (p := {q}) {k}'
        a,u,h=first
        b,v,g=second
        return f'({a}+{b})',f'({u}+{v})',f'({method}\n      {h}\n      {g})'
    for ii,(b,ends,l) in enumerate(ar):
        tag=f'{n}_{ii}'
        block=f'b{tag}'
        dst=f'{block}.expansion'
        if ii==len(ar)-1:
            dst=f'(target {n})'
            mass,v,proof=split(f'target {n}',l)
        elif len(l)<=size:
            mass,v,proof=leaf(dst,l)
        else:
            if ii==start:
                gs=symmetry.generators(n)
                hints='['+','.join(map(hex,symmetry.hints(n,b)))+']'
                row=f'rows1 A{n} {gs} {hints} {block}'
                eq=f'avg_reduced A{n} s valid{n} {gs} {hints} {block} sym{n}'
            elif ii==start+1:
                row=f'rows2 A{n} {block}'
                eq=f'avg_reduced2 s valid{n} {block} good2_{n}'
                if n in (5,7):
                    row=f'fastRows{n}'
                    eq=f'by rw [show rs{tag} = rows2 A{n} {block} from fastRows{n}_eq]; exact {eq}'
            elif ii>=88:
                row=f'rows3 A6 {symmetry.weights(ii)} {block}'
                eq=f'avg_reduced3 A6 s valid6 {symmetry.weights(ii)} {block} rfl rfl harmonic{ii}'
            else:
                row=f'rows0 {block}'
                eq=f'congrArg (A{n}.avg s) (rows0_flatten {block}).symm'
            keys+=f'def rs{tag} := {row}\n\n'
            mass,v,proof=split(f'rs{tag}',l,ends)
            proof=f'Report.congr {proof} (fun s => {eq})'
        proofs.append(f"""theorem rep{tag} (m : Type*) [Fintype m] [DecidableEq m] :
    Report m A{n} dict{n} {dst} {mass} {v} :=
  {proof}

""")
    module(f'CertKeys{n}',imports,keys)
    chunks=[]
    count=0
    for length,txt in partial:
        if count==0 or count+length>4700:
            chunks.append('')
            count=0
        count+=length
        chunks[-1]+=txt
    libs=[]
    for i,text in enumerate(chunks):
        libs.append(f'CertProof{n}_{i}')
        module(libs[-1],[f'CertKeys{n}'],text)
    agg='(Report.empty m (A := A'+str(n)+') (d := dict'+str(n)+'))'
    for i in reversed(range(len(ar)-1)):
        ls=','.join(f'b{n}_{j}' for j in range(i+1,len(ar)-1))
        agg=f'(Report.cons (gs := [{ls}]) valid{n} (rep{n}_{i} m)\n    {agg})'
    body=''.join(proofs)+f"""theorem cancel{n} (m : Type*) [Fintype m] [DecidableEq m] : Cancel m A{n} d{n} bs{n} :=
  Report.finish (rep{n}_{len(ar)-1} m) {agg}
    (by decide +kernel) (by decide +kernel)
"""
    module(f'CertIdentity{n}',libs+['SymmetricData','Symmetry2Data']+(['HarmonicData'] if n==6 else []),body)

if __name__=='__main__':
    for n in map(int,sys.argv[1:] or range(4,8)):generate(n)
