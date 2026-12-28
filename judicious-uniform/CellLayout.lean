module

public import CellParcel

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr TwoColours.Cells
namespace AllColours.Bounded.Block

structure Layout where
  s : ℕ → Fr
  pieces : ℕ → Tree Parcel
  prec : ℕ

variable (B : Block) (G : Grid) (f : ℕ) (L : Layout)

def fitCost (i : ℕ) (c : Right) :=
  (c.cost.ord (B.l-1) (B.h-1) 0 L.prec).le ((nat (G.o i)).div (nat G.q)) &&
  (c.x (B.l-1) (B.h-1) 0 L.prec).le ((nat (G.x i)).div (nat f)) &&
  (c.multV 0).le ((nat (G.terminal i)).div (nat f)) &&
  (B.lateBound c.cost c.qlo).le ((nat (G.late i)).div (nat G.q))

def checkAt (i : ℕ) :=
  let t := L.pieces i
  (L.s i).le (L.s (i+1)) &&
  t.all (B.parcelCheck (B.fitCost G f L i)) (L.s i) (L.s (i+1)) &&
  (weight t).inside ⟨(nat (G.lo i)).div (nat G.mass),(nat (G.hi i)).div (nat G.mass)⟩

def layoutCheck :=
  let z := L.s (G.n-1)
  decide (3 ≤ G.n) && decide (1 < B.l) && (L.s 1).le (nat 0) &&
  B.e.le z && ((nat 5).div (nat 2)).le z && !( (nat B.l).le z) &&
  (B.t.hi.mul ((nat 1).sub (z.div (nat B.h)))).le ((nat (G.terminal (G.n-1))).div (nat f)) &&
  (List.range (G.n-2)).all fun i => B.checkAt G f L (i+1)

structure Aligned : Prop where
  size : 3 ≤ G.n
  rank : 1 < B.l
  start : (L.s 1).val = 0
  width : B.e.val ≤ (L.s (G.n-1)).val
  finish : 5/2 ≤ (L.s (G.n-1)).val
  top : (L.s (G.n-1)).val < B.l
  terminal : B.t.hi.val * (1-(L.s (G.n-1)).val/B.h) ≤ (G.terminal (G.n-1):ℝ)/f
  step : ∀ i, 0 < i → i < G.n-1 → (L.s i).val ≤ (L.s (i+1)).val
  cells : ∀ i, 0 < i → i < G.n-1 →
    (L.pieces i).all (B.parcelCheck (B.fitCost G f L i)) (L.s i) (L.s (i+1))
  mass : ∀ i, 0 < i → i < G.n-1 →
    G.table.lo i ≤ (weight (L.pieces i)).lo.val ∧ (weight (L.pieces i)).hi.val ≤ G.table.hi i

variable {B G f L}
lemma align (ok : B.layoutCheck G f L) : B.Aligned G f L := by
  simp only [layoutCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',← Bool.not_eq_true,
    List.all_eq_true,List.mem_range,vle,vnat,Nat.cast_zero,vmul,vsub,Nat.cast_one,vdiv,
    Nat.cast_ofNat,not_le] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,hr⟩,hz⟩,hw⟩,he⟩,ht⟩,hv⟩,h⟩ := ok
  simp only [checkAt,Bool.and_eq_true,Span.inside,vle,vdiv,vnat] at h
  refine ⟨hn,hr,le_antisymm hz (Fr.nn _),hw,he,ht,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) B.t.hi.nn).trans hv,?_,?_,?_⟩
  all_goals
    rintro (_|i) hi hu
    · omega
    specialize h i (by omega)
  · exact h.1.1
  · exact h.1.2
  · exact h.2

end AllColours.Bounded.Block
