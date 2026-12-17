from itertools import combinations
E=[{i%5,(i+1+i//5)%5} for i in range(10)]
M=[[(i,j) for i,j in combinations(range(10),2) if len(E[i]|E[j])==4 and p not in E[i]|E[j]] for p in range(5)]
print('''module
public import FractionalLooms.Tiles

@[expose] public section
namespace Loom
open Finset

-- A bit records whether every tile for a pair of points is touched.
private def coins (d : Bool) (w : ℕ) := if d then w else 0
''')
args=' '.join(f'd{i}' for i in range(10))
par=f'({args} : Bool)'
def add(xs):return ' + '.join(xs)
def star(p):return [i for i,e in enumerate(E) if p in e]
for p,ms in enumerate(M):
 print(f'private def exposed{p} ({" ".join(("_" if i in star(p) else "")+f"d{i}" for i in range(10))} : Bool) : Bool := '+' || '.join(f'(!d{i} && !d{j})' for i,j in ms))
print(f'private def linkCost {par} := '+add(f'coins d{i} {2-i//5}' for i in range(10)))
print(f'private def extraCost {par} := '+add(f'coins (exposed{p} {args}) 2' for p in range(5)))
print(f'''-- The 1024 simple graphs give three possible lower bounds.
set_option synthInstance.maxSize 5000 in
set_option maxHeartbeats 2000000 in
private theorem masks : ∀ {par},
    9 ≤ linkCost {args} ∨
    10 ≤ linkCost {args} + extraCost {args} ∨''')
for p in range(5):
 print('    ('+' ∧ '.join([f'exposed{p} {args} = true']+[f'd{i} = true' for i in star(p)])+')'+(' ∨' if p<4 else ' := by decide +kernel'))
grp=[([i,i+5] if i<5 else [i+5] if i<10 else [i+5,i+10]) for i in range(15)]
def fs(g):return '{'+', '.join(map(str,g))+'}'
G=list(map(fs,grp))
print('''
private def paid (u v : Finset T) := decide (v ⊆ u)
private theorem cost_le {u v : Finset T} {b : Bool} {n : ℕ}
    (hn : v.card = n) (h : b = true → v ⊆ u) :
    coins b n ≤ (v ∩ u).card := by
  unfold coins
  split
  · rw [inter_eq_left.mpr (h ‹_›),hn]
  · exact Nat.zero_le _

private theorem forcePrivate {s : Finset Cell} (h : Hits A s)
    {v w z : Finset T}
    (he : ∀ i ∈ v, ∀ j ∈ w, ∀ k ∈ z,
      (∀ p : P, ∃ l ∈ ({i,j,k} : Finset T), p ∈ pts l) ∧
      (∑ l ∈ ({i,j,k} : Finset T), size l) = 8)
    (ha : paid (s.image Sigma.fst) v = false)
    (hb : paid (s.image Sigma.fst) w = false) :
    z ⊆ s.image Sigma.fst := by
  simp [paid] at ha hb
  obtain ⟨i,hi,gi⟩ := not_subset.mp ha
  obtain ⟨j,hj,gj⟩ := not_subset.mp hb
  intro k hk
  obtain ⟨hs,hc⟩ := he i hi j hj k hk
  obtain ⟨x,hx,hxs⟩ := h _ ⟨{i,j,k},hs,hc,rfl⟩
  have hm := mem_image_of_mem Sigma.fst hxs
  simp only [mem_fill,mem_insert,mem_singleton] at hx
  rcases hx with e|e|e <;> rw [e] at hm
  · contradiction
  · contradiction
  · exact hm

private theorem add_cost {u v w : Finset T} {a b : ℕ}
    (h : Disjoint v w) (ha : a ≤ (v ∩ u).card) (hb : b ≤ (w ∩ u).card) :
    a + b ≤ ((v ∪ w) ∩ u).card := by
  rw [union_inter_distrib_right,card_union_of_disjoint (h.mono inter_subset_left inter_subset_left)]
  exact Nat.add_le_add ha hb

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
theorem touch_cases (s : Finset Cell) (h : Hits A s) :
    9 ≤ ((s.image Sigma.fst).filter fun i => i.val < 15).card ∨
    10 ≤ (s.image Sigma.fst).card ∨ ∃ p, star p ⊆ s.image Sigma.fst := by
  let u := s.image Sigma.fst''')
for i in range(10):print(f'  let d{i} := paid u {G[i]}')
for p,ms in enumerate(M):
 print(f'''  have e{p} : exposed{p} {args} = true → ({G[p+10]} : Finset T) ⊆ u := by
    simp only [exposed{p}, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    rintro ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)''')
 for i,j in ms:print(f'    · exact forcePrivate h (v := {G[i]}) (w := {G[j]}) (by decide +kernel) ha hb')
for i in range(15):
 print(f'  have c{i} := cost_le (u := u) (v := {G[i]}) (n := {len(grp[i])}) (by decide) '+(f'(b := d{i}) (fun h => of_decide_eq_true h)' if i<10 else f'e{i-10}'))
def accum(a,b):
 v=G[a]
 for i in range(a+1,b):
  print(f'  have h{i} := add_cost (v := {v}) (w := {G[i]}) (by decide) '+('c' if i==a+1 else 'h')+str(i-1)+f' c{i}')
  v+=' ∪ '+G[i]
 return v
L=accum(0,10)
R=accum(10,15)
print(f'''  rcases masks {args} with hl|ht|hs|hs|hs|hs|hs
  · left
    refine h9.trans (card_le_card ?_)
    have hl' : ({L} : Finset T) ⊆ univ.filter (fun i : T => i.val < 15) := by decide +kernel
    exact fun i hi => mem_filter.mpr ⟨(mem_inter.mp hi).2,(mem_filter.mp (hl' (mem_inter.mp hi).1)).2⟩
  · right; left
    have htot := add_cost (v := {L}) (w := {R}) (by decide) h9 h14
    exact ht.trans (htot.trans (card_le_card inter_subset_right))'''.replace('refine h9.trans (card_le_card ?_)','refine hl.trans (h9.trans (card_le_card ?_))'))
for p in range(5):
 ids=star(p)+[p+10]
 print(f'''  · right; right
    refine ⟨{p}, ?_⟩
    obtain ⟨he,ha,hb,hc,hd⟩ := hs
    rw [show star {p} = {' ∪ '.join(G[i] for i in ids)} by decide +kernel]
    exact union_subset (union_subset (union_subset (union_subset
      (of_decide_eq_true ha) (of_decide_eq_true hb)) (of_decide_eq_true hc)) (of_decide_eq_true hd)) (e{p} he)''')
print('end Loom')
