module

public import EH26.UniField

/-! Dedekind completeness of the Cauchy quotient via rational grids. -/

@[expose] public section
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

namespace R

theorem lt_approx (a : Seq) {q : Rat} (h : ofSeq a < rat q) :
    Eventually (fun n => a n < q) := by
  have t : Pos (fun n => q - a n) := h
  exact t.strict.mono (fun n u => by grind)

theorem gt_approx (a : Seq) {q : Rat} (h : rat q < ofSeq a) :
    Eventually (fun n => q < a n) := by
  have t : Pos (fun n => a n - q) := h
  exact t.strict.mono (fun n u => by grind)

theorem bounds (x : R) : ∃ u v, rat u < x ∧ x < rat v := by
  obtain ⟨a,rfl⟩ := rep x
  obtain ⟨M,_,t⟩ := a.ok.bound
  refine ⟨-M-1,M+1,?_,?_⟩
  · change Pos (fun n => a n - (-M-1))
    exact ⟨1,by decide,t.mono (fun n u => by grind)⟩
  · change Pos (fun n => M+1-a n)
    exact ⟨1,by decide,t.mono (fun n u => by grind)⟩

theorem dense {x y : R} (h : x < y) : ∃ q, x < rat q ∧ rat q < y := by
  obtain ⟨a,rfl⟩ := rep x; obtain ⟨b,rfl⟩ := rep y
  obtain ⟨e,he,t⟩ := (lt_seq a b).mp h
  obtain ⟨u,k⟩ := Seq.half he
  obtain ⟨v,r⟩ := Seq.half u
  obtain ⟨N,w⟩ := a.ok _ v
  refine ⟨a N + e/2,?_,?_⟩
  · change Pos (fun n => a N + e/2 - a n)
    refine ⟨_,v,N,fun n hn => ?_⟩
    have := w n hn N (Nat.le_refl _)
    grind
  · change Pos (fun n => b n - (a N + e/2))
    refine ⟨_,v,(t.and (show Eventually (fun n => N ≤ n) from ⟨N,fun _ i => i⟩)).mono ?_⟩
    intro n hn
    have := w N (Nat.le_refl _) n hn.2
    grind

theorem arch (e : Rat) : ∃ n : Nat, e < (n:Rat) := by
  refine ⟨e.floor.natAbs+1,?_⟩
  rw [← Rat.intCast_natCast,← Rat.floor_lt_iff]
  omega

def mesh (n : Nat) : Rat := 1 / ((n:Rat)+1)
theorem mesh_pos (n : Nat) : 0 < mesh n := by
  have u : (0:Rat) ≤ n := by
    have := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
    simpa using this
  exact (Rat.lt_div_iff (by grind : (0:Rat) < (n:Rat)+1)).mpr (by grind)

theorem fine {e : Rat} (he : 0 < e) : Eventually (fun n => mesh n < e) := by
  obtain ⟨N,h⟩ := arch (1/e)
  refine ⟨N,fun n t => ?_⟩
  have u := Rat.natCast_le_natCast.mpr t
  have v := (Rat.div_lt_iff he).mp h
  have w : 0 ≤ (N:Rat) := by
    have := Rat.natCast_le_natCast.mpr (Nat.zero_le N); simpa using this
  apply (Rat.div_lt_iff (by grind : (0:Rat) < (n:Rat)+1)).mpr
  have := Rat.mul_lt_mul_of_pos_right (show (N:Rat) < (n:Rat)+1 by grind) he
  grind

def Upper (S : R → Prop) (x : R) := ∀ y, S y → y ≤ x

theorem crossover (A : Nat → Prop) (start : ¬A 0) (stop : ∃ n, A n) :
    ∃ n, ¬A n ∧ A (n+1) := by
  obtain ⟨n,h⟩ := stop
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases e : A n
    · exact ih e
    · exact ⟨n,e,h⟩

theorem bracket (S : R → Prop) (exists_mem : ∃ x, S x) (bounded : ∃ y, Upper S y)
    (n : Nat) : ∃ q : Rat, Upper S (rat q) ∧ ¬Upper S (rat (q - mesh n)) := by
  obtain ⟨x,s⟩ := exists_mem
  obtain ⟨y,u⟩ := bounded
  obtain ⟨l,_,lx,_⟩ := bounds x
  obtain ⟨_,r,_,yr⟩ := bounds y
  let A := fun i : Nat => Upper S (rat (l + (i:Rat)*mesh n))
  have start : ¬A 0 := by
    intro h
    have v : x ≤ rat l := by simpa [Rat.add_zero] using h x s
    grind
  have stop : ∃ i, A i := by
    obtain ⟨i,t⟩ := arch ((r-l)/mesh n)
    have v := (Rat.div_lt_iff (mesh_pos n)).mp t
    have := (lt_rat r (l+(i:Rat)*mesh n)).mpr (by grind)
    refine ⟨i,fun z hz => ?_⟩
    have := u _ hz
    grind
  obtain ⟨i,a,b⟩ := crossover A start stop
  refine ⟨_,b,?_⟩
  rw [show l + ((i+1:Nat):Rat)*mesh n - mesh n = l + (i:Rat)*mesh n by
    rw [Rat.natCast_add]; simp; grind]
  exact a

theorem complete (S : R → Prop) (exists_mem : ∃ x, S x) (bounded : ∃ y, Upper S y) :
    ∃ z, Upper S z ∧ ∀ y, Upper S y → z ≤ y := by
  let r : Nat → Rat := fun n => (bracket S exists_mem bounded n).choose
  have prop (n : Nat) : Upper S (rat (r n)) ∧ ¬Upper S (rat (r n - mesh n)) :=
    (bracket S exists_mem bounded n).choose_spec
  have diff (i j : Nat) : r i - r j < mesh i := by
    have t : r i - mesh i < r j := by
      apply (lt_rat _ _).mp
      apply Classical.byContradiction; intro k
      apply (prop i).2
      intro y hy
      have := (prop j).1 y hy
      grind
    grind
  have c : EH26.Geo.RealPlane.Cauchy r := by
    intro e he
    obtain ⟨N,t⟩ := fine he
    exact ⟨N,fun i hi j _ => by have := diff i j; have := t i hi; grind⟩
  let a := Seq.mk r c
  refine ⟨ofSeq a,?_,?_⟩
  · intro x hx
    change ¬ofSeq a < x
    intro k
    obtain ⟨q,h,t⟩ := dense k
    obtain ⟨n,v⟩ := (lt_approx _ h).some
    have := (lt_rat (r n) q).mpr v
    have := (prop n).1 x hx
    grind
  · intro y hy
    change ¬y < ofSeq a
    intro k
    obtain ⟨q,h,t⟩ := dense k
    obtain ⟨w,m,v⟩ := dense t
    have u := (lt_rat _ _).mp m
    obtain ⟨n,i,j⟩ := ((gt_approx _ v).and (fine (show 0 < w-q by grind))).some
    change w < r n at i
    have := (lt_rat q (r n - mesh n)).mpr (by grind)
    apply (prop n).2
    intro x hx
    have := hy x hx
    grind

end R
end EH26.Sweep.Scalar.Field.Uni
