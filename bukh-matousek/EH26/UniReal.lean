module

public import EH26.UniComplete

@[expose] public section

/-! Polynomial IVT and the unconditional scalar decider for the
Cauchy model. The proof uses local bounds on secants and completeness. -/
noncomputable section
namespace EH26.Sweep.Scalar.Field.Uni
open EH26.Geo.RealPlane
open scoped Classical

namespace R
open Lean.Grind.OrderedRing

theorem abs_bound (x : R) : ∃ M : R, 0 < M ∧ -M < x ∧ x < M := by
  have := pos_one
  by_cases k : x < 0
  · exact ⟨1-x,by grind⟩
  · exact ⟨1+x,by grind⟩

theorem small_mul {x t M d : R} (hm : 0 < M) (low : -M < x) (high : x < M)
    (lo : -d < t) (hi : t < d) : x*t < M*d := by
  by_cases pos : 0 ≤ t
  · have := mul_le_mul_of_nonneg_right (show x ≤ M by grind) pos
    have := mul_lt_mul_of_pos_left hi hm
    grind
  · have := mul_le_mul_of_nonneg_right (show -x ≤ M by grind) (show 0 ≤ -t by grind)
    have := mul_lt_mul_of_pos_left (show -t < d by grind) hm
    rw [show x*t = -x * -t by grind]
    grind

theorem bounded_near (x : R) (p : P R) :
    ∃ M : R, 0 < M ∧ ∀ y : R, x-1 < y → y < x+1 → -M < p y ∧ p y < M := by
  have := pos_one
  induction p using P.horner with
  | base => exact ⟨1,pos_one,by intro y _ _; rw [P.val_zero]; grind⟩
  | step a p ih =>
    obtain ⟨A,ha,la,ua⟩ := abs_bound a
    obtain ⟨B,hb,lb,ub⟩ := abs_bound x
    obtain ⟨M,hm,t⟩ := ih
    have h : 0 < B+1 := by grind
    have k := mul_pos h hm
    refine ⟨A+(B+1)*M,by grind,fun y l u => ?_⟩
    have v := t y l u
    have r := small_mul h (x:=y) (by grind) (by grind) v.1 v.2
    have s := small_mul h (x:=-y) (by grind) (by grind) v.1 v.2
    rw [P.val_add,P.val_C,P.val_mul,P.val_X]
    grind

theorem continuous_at (x : R) (p : P R) {e : R} (he : 0 < e) :
    ∃ d : R, 0 < d ∧ ∀ y, x-d < y → y < x+d → p x-e < p y ∧ p y < p x+e := by
  obtain ⟨M,m,b⟩ := bounded_near x (P.slope x p)
  let u := M⁻¹*e
  have h : M*u = e := by unfold u; rw [← Lean.Grind.Semiring.mul_assoc,mul_inv (by grind),
    Lean.Grind.Semiring.one_mul]
  have k : 0 < u := by
    by_cases t : u ≤ 0
    · have s := mul_le_mul_of_nonneg_left t (show 0 ≤ M by grind)
      grind
    · grind
  have := pos_one
  let d := if u < 1 then u else (1:R)
  have hd : 0 < d ∧ d ≤ 1 ∧ d ≤ u := by unfold d; split <;> grind
  refine ⟨d,hd.1,fun y l r => ?_⟩
  have t := b y (by grind) (by grind)
  have := small_mul m t.1 t.2 (show -u < y-x by grind) (show y-x < u by grind)
  have := small_mul m t.1 t.2 (show -u < x-y by grind) (show x-y < u by grind)
  rw [P.tangent x p y]
  grind

theorem cross (p : P R) (a b : R) (ab : a < b) (lo : p a < 0) (hi : 0 < p b) :
    ∃ x, a < x ∧ x < b ∧ p x = 0 := by
  let S : R → Prop := fun x => x ≤ b ∧ p x < 0
  have sa : S a := ⟨by grind,lo⟩
  have ub : Upper S b := fun _ h => h.1
  obtain ⟨x,h,k⟩ := complete S ⟨a,sa⟩ ⟨b,ub⟩
  have l := h _ sa
  have r := k _ ub
  have eq : p x = 0 := by
    by_cases neg : p x < 0
    · have xb : x < b := by
        by_cases w : x = b
        · subst x; grind
        · grind
      obtain ⟨d,t,u⟩ := continuous_at x p (show 0 < -(p x) by grind)
      obtain ⟨y,v,w⟩ := P.between (show x < (if x+d < b then x+d else b) by split <;> grind)
      have s : y < x+d ∧ y < b := by split at w <;> grind
      have := (u y (by grind) s.1).2
      have := h y ⟨by grind,by grind⟩
      grind
    by_cases pos : 0 < p x
    · obtain ⟨d,t,u⟩ := continuous_at x p pos
      have up : Upper S (x-d) := by
        intro y sy
        have v := h y sy
        have w := sy.2
        by_cases q : x-d < y
        · have := (u y q (by grind)).1; grind
        · grind
      have := k _ up
      grind
    grind
  exact ⟨x,by grind,by grind,eq⟩

theorem ivt : P.IVT R := by
  intro p a b h t
  by_cases k : p a < 0
  · have u : 0 < p b := by
      by_cases v : p b ≤ 0
      · have := mul_nonneg_of_nonpos_of_nonpos (show p a ≤ 0 by grind) v
        grind
      · grind
    exact cross p a b h k u
  have v : p b < 0 := by
    by_cases s : 0 ≤ p b
    · have := mul_nonneg (show 0 ≤ p a by grind) s
      grind
    · grind
  have w : 0 < p a := by
    by_cases s : p a = 0
    · rw [s] at t; grind
    · grind
  obtain ⟨x,u,r,e⟩ := cross (-p) a b h (by rw [P.val_neg]; grind) (by rw [P.val_neg]; grind)
  rw [P.val_neg] at e
  exact ⟨x,u,r,by grind⟩

def library : Library (ops R) (P R) := P.library ivt

theorem check_correct (p : Sentence) : check p = true ↔ p.holds (ops R) (empty (ops R)) :=
  P.check_correct ivt p

def decider : Decider (ops R) := P.decider ivt

end R
end EH26.Sweep.Scalar.Field.Uni
