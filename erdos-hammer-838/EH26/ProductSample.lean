module

public import EH26.ProductFirst

/-! Each needed comparison is strict. A single sufficiently late
sample works for all retained words, triples and pairs of bands. -/

@[expose] public section
namespace EH26.Geo.Words
open EH25.Opt Erdos838.Geometry RealPlane Erdos838.Extraction.Plane

variable {c n : Nat} {A : Nat → Code} {ts : List Word} {w v z : Word}

namespace Strategy
variable (g : Strategy c A)

def pt (n : Nat) (w : Word) := sample n (g.point w)

def PairOK (n : Nat) (w v : Word) :=
  let r := g.first w v
  let a := g.pt n w
  let b := g.pt n v
  (key w r < key v r → a.x < b.x ∧
    (g.bands v r n).contains (slope a b) ∧ (g.bands w r n).contains (slope a b)) ∧
  (key v r < key w r → b.x < a.x)

def TripleOK (n : Nat) (w v z : Word) :=
  let r := g.first w v
  r = g.first v z → key w r < key v r → key v r < key z r →
    0 < signed (dir ((A r).sign (key w r) (key v r) (key z r))) (g.pt n w) (g.pt n v) (g.pt n z)

structure Ready (ts : List Word) (n : Nat) : Prop where
  firsts : ∀ w ∈ ts, ∀ v ∈ ts, w ≠ v → g.First w v (g.first w v)
  pairs : ∀ w ∈ ts, ∀ v ∈ ts, w ≠ v → g.PairOK n w v
  triples : ∀ w ∈ ts, ∀ v ∈ ts, ∀ z ∈ ts, w ≠ v → v ≠ z → g.TripleOK n w v z
  bands : ∀ w ∈ ts, ∀ r s, r < s → s < c → (g.bands w r n).hi < (g.bands w s n).lo

private theorem pair_ok (a : Spells c A w) (b : Spells c A v) (h : g.First w v (g.first w v)) :
    Eventually fun n => g.PairOK n w v := by
  rcases Nat.lt_trichotomy (key w (g.first w v)) (key v (g.first w v)) with lt|eq|lt
  · obtain ⟨p,q,r⟩ := g.left a b h.bound lt h.past
    apply (p.strict.and (q.and r)).mono
    rintro n ⟨d,e⟩
    exact ⟨fun _ => ⟨by unfold pt; grind,e⟩, fun t => False.elim (by omega)⟩
  · exact False.elim (h.diff eq)
  · apply (g.left b a h.bound lt h.reverse.past).1.strict.mono
    intro n d
    exact ⟨fun t => False.elim (by omega), fun _ => by unfold pt; grind⟩

private theorem triple_ok (a : Spells c A w) (b : Spells c A v) (d : Spells c A z)
    (h : g.First w v (g.first w v)) (q : g.First v z (g.first v z)) :
    Eventually fun n => g.TripleOK n w v z := by
  by_cases t : g.first w v = g.first v z ∧
      key w (g.first w v) < key v (g.first w v) ∧ key v (g.first w v) < key z (g.first w v)
  · rw [← t.1] at q
    exact (g.turn a b d h.bound t.2.1 t.2.2 h.past q.past).strict.mono (fun _ l _ _ _ => l)
  · exact ⟨0,fun _ _ x y z => False.elim (t ⟨x,y,z⟩)⟩

theorem ready (a : ∀ w ∈ ts, Spells c A w)
    (d : ∀ w ∈ ts, ∀ v ∈ ts, w ≠ v → ∃ r < c, key w r ≠ key v r) :
    Eventually (g.Ready ts) := by
  have h := fun w hw v hv ne => g.first_ok (d w hw v hv ne)
  have p : Eventually fun n => ∀ w ∈ ts, ∀ v ∈ ts, w ≠ v → g.PairOK n w v := by
    apply finite
    intro w hw
    apply finite
    intro v hv
    by_cases ne : w = v
    · exact ⟨0,fun _ _ u => False.elim (u ne)⟩
    · exact (g.pair_ok (a w hw) (a v hv) (h w hw v hv ne)).mono (fun _ t _ => t)
  have q : Eventually fun n => ∀ w ∈ ts, ∀ v ∈ ts, ∀ z ∈ ts,
      w ≠ v → v ≠ z → g.TripleOK n w v z := by
    apply finite
    intro w hw
    apply finite
    intro v hv
    apply finite
    intro z hz
    by_cases ne : w ≠ v ∧ v ≠ z
    · exact (g.triple_ok (a w hw) (a v hv) (a z hz)
        (h w hw v hv ne.1) (h v hv z hz ne.2)).mono (fun _ t _ _ => t)
    · exact ⟨0,fun _ _ x y => False.elim (ne ⟨x,y⟩)⟩
  have t : Eventually fun n => ∀ w ∈ ts, ∀ r ∈ List.range c, ∀ s ∈ List.range c,
      r < s → (g.bands w r n).hi < (g.bands w s n).lo := by
    apply finite
    intro w hw
    apply finite
    intro r _
    apply finite
    intro s hs
    by_cases lt : r < s
    · exact (g.disjoint w (a _ hw) r s lt (List.mem_range.mp hs)).mono (fun _ t _ => t)
    · exact ⟨0,fun _ _ u => False.elim (lt u)⟩
  exact ((p.and q).and t).mono (fun _ u =>
    ⟨h,u.1.1,u.1.2,fun w hw r s lt hs => u.2 w hw r (List.mem_range.mpr (by omega))
      s (List.mem_range.mpr hs) lt⟩)

variable {g}

theorem Ready.pair (h : g.Ready ts n) (hw : w ∈ ts) (hv : v ∈ ts) (ne : w ≠ v)
    (le : (g.pt n w).x ≤ (g.pt n v).x) :
    let r := g.first w v
    let a := g.pt n w
    let b := g.pt n v
    key w r < key v r ∧ a.x < b.x ∧
    (g.bands v r n).contains (slope a b) ∧ (g.bands w r n).contains (slope a b) := by
  have d := (h.firsts w hw v hv ne).diff
  obtain ⟨p,q⟩ := h.pairs w hw v hv ne
  have lt : key w (g.first w v) < key v (g.first w v) := by
    by_cases e : key v (g.first w v) < key w (g.first w v)
    · have := q e
      grind
    · omega
  exact ⟨lt,p lt⟩

/-- A duplicate-free list, sorted by this one rational sample. -/
structure Enumeration (g : Strategy c A) (ts : List Word) (n : Nat) where
  word : Fin ts.length → Word
  mem : ∀ u, word u ∈ ts
  ordered : ∀ u v, u < v → (g.pt n (word u)).x < (g.pt n (word v)).x

theorem Ready.sort (h : g.Ready ts n) (nd : ts.Nodup) : Nonempty (Enumeration g ts n) := by
  let le := fun a b => decide ((g.pt n a).x ≤ (g.pt n b).x)
  have tr : ∀ a b c, le a b → le b c → le a c := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Rat.le_trans
  have tot : ∀ a b, le a b || le b a := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Rat.le_total
  have p := List.mergeSort_perm ts le
  have o := List.pairwise_mergeSort tr tot ts
  have u : (ts.mergeSort le).Pairwise (· ≠ ·) := p.symm.nodup nd
  have b := List.pairwise_iff_getElem.mp (List.pairwise_and_iff.mpr ⟨u,o⟩)
  have valid (x : Fin ts.length) : x.val < (ts.mergeSort le).length := by rw [p.length_eq]; exact x.isLt
  have mem (x : Fin ts.length) : (ts.mergeSort le)[x.val]'(valid x) ∈ ts :=
    p.subset (List.getElem_mem (valid x))
  refine ⟨fun x => (ts.mergeSort le)[x.val]'(valid x),mem,?_⟩
  intro x y lt
  obtain ⟨ne,a⟩ := b _ _ (valid x) (valid y) lt
  exact (h.pair (mem x) (mem y) ne (of_decide_eq_true a)).2.1

end Strategy

end EH26.Geo.Words
