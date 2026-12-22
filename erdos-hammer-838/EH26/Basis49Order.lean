module

public import EH26.Basis49

/-! Relations between scalar evaluations over possibly different
ordered fields. Transfer natural-value equalities via two finite bounds. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Basis49
open Lean.Grind Std Cells Natural EH26.Sweep.Scalar.Field.Uni
variable {F K : Type} [Field F] [Field K] [LT F] [LT K]

structure OrderedRel (R : F → K → Prop) : Prop where
  zero : R 0 0
  one : R 1 1
  negOne : R (-1) (-1)
  add : ∀ {x y u v}, R x y → R u v → R (x+u) (y+v)
  mul : ∀ {x y u v}, R x y → R u v → R (x*u) (y*v)
  lt : ∀ {x y u v}, R x y → R u v → (x < u ↔ y < v)

namespace OrderedRel
variable {R : F → K → Prop} (h : OrderedRel R) {x u : F} {y v : K}
include h

theorem scale (r : R x y) (n : Nat) : R (n • x) (n • y) := by
  induction n with
  | zero => rw [NatModule.zero_nsmul,NatModule.zero_nsmul]; exact h.zero
  | succ n ih =>
    rw [NatModule.add_nsmul,NatModule.add_nsmul,NatModule.one_nsmul,NatModule.one_nsmul]
    exact h.add ih r

theorem power (r : R x y) (n : Nat) : R (pw x n) (pw y n) := by
  induction n with
  | zero => exact h.one
  | succ _ ih => exact h.mul r ih

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem eq (r : R x y) (s : R u v) : x = u ↔ y = v := by
  have a := h.lt r s
  have b := h.lt s r
  grind

theorem sign (r : R x y) : sg x = sg y := by
  have lt := h.lt r h.zero
  have e := h.eq r h.zero
  unfold sg EH26.Sweep.Scalar.Field.Uni.sign
  split <;> split <;> grind

theorem nz (r : R x y) (n : x ≠ 0) : y ≠ 0 := mt (h.eq r h.zero).mpr n

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem abs (r : R x y) : R (mag x) (mag y) := by
  unfold mag
  rw [h.lt h.zero r]
  split
  · exact r
  have k := h.mul h.negOne r
  rwa [show -1*x = -x by grind,show -1*y = -y by grind] at k

omit [OrderedRing F] [OrderedRing K] in
theorem le (r : R x y) (s : R u v) : x ≤ u ↔ y ≤ v := by
  rw [← not_lt,← not_lt,h.lt s r]

theorem val_le (r : R x y) (s : R u v) (a : x ≠ 0) (b : u ≠ 0) :
    val x ≤ val u ↔ val y ≤ val v := by
  rw [Natural.le_iff a b,Natural.le_iff (h.nz r a) (h.nz s b)]
  exact exists_congr fun n => h.le (h.abs r) (h.scale (h.abs s) n)

theorem val_eq (r : R x y) (s : R u v) (a : x ≠ 0) (b : u ≠ 0) :
    val x = val u ↔ val y = val v := by
  have k := h.val_le r s a b
  have l := h.val_le s r b a
  grind

theorem products (g : F → K) (a : List F) (ok : ∀ i ∈ a, i ≠ 0 ∧ R i (g i)) :
    ∃ p q, R p q ∧ p ≠ 0 ∧ val p = weights idFn [] a ∧ val q = weights idFn [] (a.map g) := by
  induction a with
  | nil => exact ⟨1,1,h.one,Field.zero_ne_one.symm,(value F).one,(value K).one⟩
  | cons i a ih =>
    obtain ⟨⟨n,r⟩,t⟩ := List.forall_mem_cons.mp ok
    obtain ⟨p,q,s,m,l,k⟩ := ih t
    refine ⟨i*p,g i*q,h.mul r s,nz_mul n m,?_,?_⟩
    · rw [Natural.mul n m,l]; rfl
    · rw [Natural.mul (h.nz r n) (h.nz s m),k]; rfl

theorem row {b : F} {b' : K} {k : Nat} {a c : List F}
    (g : F → K) (r : R x y) (s : R b b') (n : x ≠ 0) (m : b ≠ 0)
    (ha : ∀ i ∈ a, i ≠ 0 ∧ R i (g i)) (hc : ∀ i ∈ c, i ≠ 0 ∧ R i (g i)) :
    weights idFn [] a + (k+1) • val x = weights idFn [] c + val b ↔
    weights idFn [] (a.map g) + (k+1) • val y = weights idFn [] (c.map g) + val b' := by
  obtain ⟨p,q,z,np,ep,eq⟩ := h.products g a ha
  obtain ⟨t,u,w,nt,et,eu⟩ := h.products g c hc
  obtain ⟨nx,ex⟩ := pw_val n (k+1)
  obtain ⟨ny,ey⟩ := pw_val (h.nz r n) (k+1)
  have d := h.val_eq (h.mul z (h.power r (k+1))) (h.mul w s) (nz_mul np nx) (nz_mul nt m)
  rwa [Natural.mul np nx,Natural.mul nt m,Natural.mul (h.nz z np) ny,
    Natural.mul (h.nz w nt) (h.nz s m),ex,ey,ep,et,eq,eu] at d

end OrderedRel
end EH26.Frame.Basis49
