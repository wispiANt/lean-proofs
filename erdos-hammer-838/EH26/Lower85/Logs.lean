module

public import EH26.Lower85.Grid
public import EH26.Lower85.Interface
public import EH26.Lower85.Prod

/-! Logarithms of counts as rational series. `lg a` stands for ln a. All
inequalities are `Below`, so up to C/n. -/

@[expose] public section
namespace Count
open Erdos838.Core EH25.Opt EH25.Opt.Log

theorem castpos {a : Nat} (h : 0 < a) : (0:Rat) < a := Rat.natCast_pos.mpr h

theorem inv_range {a : Nat} (h : 0 < a) : (0:Rat) < (a:Rat)⁻¹ ∧ (a:Rat)⁻¹ ≤ 1 := by
  have p := castpos h
  refine ⟨Rat.inv_pos.mpr p, ?_⟩
  have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  have q : (1:Rat) ≤ a := Rat.natCast_le_natCast.mpr h
  have := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt (Rat.inv_pos.mpr p))
  grind

def lg (a : Nat) : Seq := series (a:Rat)⁻¹

theorem lg_nonneg {a : Nat} (h : 0 < a) (n : Nat) : 0 ≤ lg a n :=
  (series_range _ (Rat.le_of_lt (inv_range h).1) (inv_range h).2 n).1

theorem lg_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    Same (lg (a*b)) (fun n => lg a n + lg b n) := by
  have e : ((a*b : Nat):Rat)⁻¹ = (a:Rat)⁻¹ * (b:Rat)⁻¹ := by
    rw [Rat.natCast_mul, Rat.inv_mul_rev, Rat.mul_comm]
  unfold lg
  rw [e]
  exact product_same (inv_range ha).1 (inv_range ha).2 (inv_range hb).1 (inv_range hb).2

theorem lg_mono {a b : Nat} (ha : 0 < a) (h : a ≤ b) : Below (lg a) (lg b) := by
  have hb : 0 < b := by omega
  apply order (Rat.le_of_lt (inv_range hb).1) (inv_range ha).2
  have p := castpos ha; have q := castpos hb
  have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  have f := Rat.mul_inv_cancel _ (Rat.ne_of_gt q)
  have i := (inv_range ha).1; have j := (inv_range hb).1
  have l := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt i)) (Rat.le_of_lt j)
  have t : (b:Rat)*(a:Rat)⁻¹*(b:Rat)⁻¹ = (a:Rat)⁻¹ := by grind
  rwa [e, Rat.one_mul, t] at l

theorem lg_two (m : Nat) : Same (lg (2^m)) (fun n => (m:Rat) * norm n) := by
  have e : ((2^m : Nat):Rat)⁻¹ = (1/2:Rat)^m := by
    induction m with
    | zero => decide +kernel
    | succ m ih =>
      rw [Nat.pow_succ, Rat.natCast_mul, Rat.inv_mul_rev, ih, Rat.pow_succ, Rat.mul_comm,
        show ((2:Nat):Rat)⁻¹ = 1/2 by decide +kernel]
  unfold lg
  rw [e]
  exact power_same (by decide +kernel) (by decide +kernel) m

theorem small_power (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) (n : Nat) :
    (n:Rat)*x*(1-x)^n ≤ 1 - (1-x)^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-x by grind)
    have b := Rat.mul_nonneg (Rat.pow_nonneg (n:=n) (show 0 ≤ 1-x by grind)) hx
    have c : (1-x)^n ≤ 1 := by
      have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) b
      generalize (1-x)^n = q at *
      grind
    have d := Rat.mul_le_mul_of_nonneg_right c hx
    have e := Rat.mul_nonneg b hx
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    grind

/-- -ln x ≤ -ln y + y/x - 1, up to C/n, multiplied by x. -/
theorem tangent {x y : Rat} (hx : 0 < x) (hu : x ≤ 1) (hy : 0 < y) (hv : y ≤ 1) :
    Below (fun n => x * series x n) (fun n => x * series y n + (y-x)) := by
  rcases Rat.le_total (a:=x) (b:=y) with h | h
  · apply below
    intro n _
    have a := (increment n x y (Rat.le_of_lt hx) h hv).2
    have b := Rat.mul_nonneg (show 0 ≤ y-x by grind) (Rat.pow_nonneg (n:=n) (show 0 ≤ 1-x by grind))
    grind
  · refine ⟨x⁻¹, fun n _ => ?_⟩
    have a := (increment n y x (Rat.le_of_lt hy) h hu).1
    have p := small_power x (Rat.le_of_lt hx) hu n
    have q := Rat.pow_nonneg (n:=n) (show 0 ≤ 1-x by grind)
    have nn := Rat.natCast_nonneg (a:=n)
    have i := Rat.inv_pos.mpr hx
    have e := Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)
    generalize (1-x)^n = z at *
    have r : (n:Rat)*z ≤ x⁻¹ := by
      have := Rat.mul_le_mul_of_nonneg_right (show (n:Rat)*x*z ≤ 1 by grind) (Rat.le_of_lt i)
      have t : (n:Rat)*x*z*x⁻¹ = n*z := by grind
      rwa [t, Rat.one_mul] at this
    have s := Rat.mul_le_mul_of_nonneg_left a nn
    have t := Rat.mul_le_mul_of_nonneg_right (show x - y ≤ 1 by grind) (Rat.mul_nonneg nn q)
    grind

section Sums
variable {ι : Type}

theorem below_total (l : List ι) (f g : ι → Seq) (h : ∀ x ∈ l, Below (f x) (g x)) :
    Below (fun n => total l (fun x => f x n)) (fun n => total l (fun x => g x n)) := by
  induction l with
  | nil => exact (Same.refl _).1
  | cons x l ih => exact (h x (by simp)).add (ih (fun y hy => h y (by simp [hy])))

variable (is : List ι) (w : ι → Rat)

/-- weighted sum of the logarithms of the counts a x -/
def W (a : ι → Nat) : Seq := fun n => total is (fun x => w x * lg (a x) n)

variable {is w} (nn : ∀ x ∈ is, 0 ≤ w x)
include nn

theorem W_mul {a b : ι → Nat} (ha : ∀ x ∈ is, 0 < w x → 0 < a x) (hb : ∀ x ∈ is, 0 < w x → 0 < b x) :
    Same (W is w (fun x => a x * b x)) (fun n => W is w a n + W is w b n) := by
  have e : (fun n => W is w a n + W is w b n) =
      (fun n => total is (fun x => w x * lg (a x) n + w x * lg (b x) n)) := by
    funext n; exact (total_add ..).symm
  rw [e]
  have key : ∀ x ∈ is, Same (fun n => w x * lg (a x * b x) n)
      (fun n => w x * lg (a x) n + w x * lg (b x) n) := by
    intro x hx
    by_cases h : 0 < w x
    · have := (lg_mul (ha x hx h) (hb x hx h)).scale (w x) (nn x hx)
      simpa only [Rat.mul_add] using this
    · have z : w x = 0 := by have := nn x hx; grind
      simp only [z, Rat.zero_mul]
      exact Same.eq' (by grind)
  exact ⟨below_total is _ _ (fun x hx => (key x hx).1), below_total is _ _ (fun x hx => (key x hx).2)⟩
where Same.eq' {f g : Seq} (h : f = g) : Same f g := h ▸ Same.refl f

theorem W_mono {a b : ι → Nat} (ha : ∀ x ∈ is, 0 < w x → 0 < a x) (h : ∀ x ∈ is, 0 < w x → a x ≤ b x) :
    Below (W is w a) (W is w b) := by
  apply below_total
  intro x hx
  by_cases p : 0 < w x
  · exact (lg_mono (ha x hx p) (h x hx p)).scale (nn x hx)
  · have z : w x = 0 := by have := nn x hx; grind
    simp only [z, Rat.zero_mul]
    exact (Same.refl _).1

theorem W_pr {f g : Nat → ι → Nat} {E E' : Seq} : ∀ r : Nat,
    (∀ i < r, ∀ x ∈ is, 0 < w x → 0 < f i x) → (∀ i < r, ∀ x ∈ is, 0 < w x → 0 < g i x) →
    (∀ i < r, Below (fun n => E n + W is w (f i) n) (fun n => E' n + W is w (g i) n)) →
    Below (fun n => (r:Rat) * E n + W is w (fun x => pr r (fun i => f i x)) n)
      (fun n => (r:Rat) * E' n + W is w (fun x => pr r (fun i => g i x)) n) := by
  intro r
  induction r with
  | zero =>
    intro _ _ _
    apply below; intro n _
    simp only [pr, Rat.natCast_ofNat, Rat.zero_mul]; exact Rat.le_refl
  | succ r ih =>
    intro hf hg h
    have a := ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) (fun i hi => h i (by omega))
    have b := a.add (h r (by omega))
    have u := (W_mul nn (a := fun x => pr r (fun i => f i x)) (b := f r)
      (fun x hx p => pr_pos r (fun i hi => hf i (by omega) x hx p)) (hf r (by omega))).1
    have v := (W_mul nn (a := fun x => pr r (fun i => g i x)) (b := g r)
      (fun x hx p => pr_pos r (fun i hi => hg i (by omega) x hx p)) (hg r (by omega))).2
    have rf : ∀ F : Seq, Below F F := fun F => (Same.refl F).1
    have u' := (rf (fun n => ((r+1 : Nat):Rat) * E n)).add u
    have v' := (rf (fun n => ((r+1 : Nat):Rat) * E' n)).add v
    refine (u'.trans ?_).trans v'
    refine ((below ?_).trans b).trans (below ?_) <;> intro n _ <;> (try dsimp only) <;>
      rw [Rat.natCast_add, Rat.natCast_ofNat] <;> grind
end Sums

end Count
