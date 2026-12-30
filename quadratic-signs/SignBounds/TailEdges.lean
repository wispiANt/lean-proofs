module
public import SignBounds.TailVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A direct proof of the clipped edge count (C). When the two distinguished
cells have the same parity, compensate for the imbalance of the two parts
with one quarter of the signed degree. -/
@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset
variable {n : ℕ} {ι : Type} [DecidableEq ι]
variable (A : Finset (Cube n)) (H : Finset (Fin n))

def adj (f : Cube n → ℝ) (x : Cube n) := ∑ i ∈ H, if flip i x ∈ A then f (flip i x) else 0

def K (x : Cube n) := adj A H (fun _ => 1) x

theorem K_bounds (hH : H.card = 4) (x : Cube n) : 0 ≤ K A H x ∧ K A H x ≤ 4 := by
  unfold K adj
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  · refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => ?_) ?_
    · split <;> norm_num
    · norm_num [hH]

theorem adj_transport (f : Cube n → ℝ) :
    ∑ x ∈ A, adj A H f x = ∑ x ∈ A, K A H x*f x := by
  unfold K adj
  simp only [sum_mul]
  rw [sum_comm, sum_comm (s := A)]
  apply sum_congr rfl
  intro i _
  have he : ∀ g : Cube n → ℝ, ∑ x ∈ A, g x = ∑ x, if x ∈ A then g x else 0 :=
    fun g => by simp
  rw [he,he (fun x => (if flip i x ∈ A then (1:ℝ) else 0)*f x)]
  apply Fintype.sum_equiv (Equiv.mk (flip i) (flip i) (flip_twice i) (flip_twice i))
  intro x
  simp only [Equiv.coe_fn_mk, flip_twice]
  split_ifs <;> simp_all

def mark (cell : Cube n → ι) (u : ι) (x : Cube n) : ℝ := if cell x = u then 1 else 0

theorem adj_mark {cell : Cube n → ι} (u : ι) (x : Cube n)
    (hi : Set.InjOn (fun i => cell (flip i x)) H) : adj A H (mark cell u) x ≤ 1 := by
  let S := H.filter fun i => flip i x ∈ A ∧ cell (flip i x) = u
  have hs : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi' j hj'
    obtain ⟨hi₁,_,hi₂⟩ := mem_filter.mp hi'
    obtain ⟨hj₁,_,hj₂⟩ := mem_filter.mp hj'
    exact hi hi₁ hj₁ (hi₂.trans hj₂.symm)
  have he : adj A H (mark cell u) x = S.card := by
    unfold adj mark
    simp only [← ite_and, sum_boole, S]
  rw [he]
  exact_mod_cast hs

theorem adj_mark_zero {cell : Cube n → ι} {par : ι → Bool} (u : ι) (x : Cube n)
    (h : ∀ i ∈ H, par (cell (flip i x)) = !(par (cell x))) (hx : par (cell x) = par u) :
    adj A H (mark cell u) x = 0 := by
  apply sum_eq_zero
  intro i hi
  have hne : cell (flip i x) ≠ u := by
    intro he
    have hh := h i hi
    rw [he,hx] at hh
    cases hp : par u <;> simp [hp] at hh
  simp [mark,hne]

theorem adj_add (f g : Cube n → ℝ) (x : Cube n) :
    adj A H (fun y => f y+g y) x = adj A H f x+adj A H g x := by
  unfold adj
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

omit [DecidableEq ι] in
theorem signed_degree {cell : Cube n → ι} {par : ι → Bool} (u : ι)
    (h : ∀ x i, i ∈ H → par (cell (flip i x)) = !(par (cell x))) :
    ∑ x ∈ A, K A H x*(if par (cell x) = par u then (-1:ℝ) else 1) = 0 := by
  let f := fun x => if par (cell x) = par u then (-1:ℝ) else 1
  have he (x) : adj A H f x = -(K A H x*f x) := by
    unfold K adj f
    rw [sum_mul, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [h x i hi]
    by_cases hx : flip i x ∈ A <;> cases par (cell x) <;> cases par u <;> norm_num [hx]
  have h0 := adj_transport A H f
  simp_rw [he, sum_neg_distrib] at h0
  change ∑ x ∈ A, K A H x*f x = 0
  linarith

theorem excess (hH : H.card = 4) (cell : Cube n → ι) (par : ι → Bool)
    (u v : ι) (huv : u ≠ v)
    (hi : ∀ x, Set.InjOn (fun i => cell (flip i x)) H)
    (hp : ∀ x i, i ∈ H → par (cell (flip i x)) = !(par (cell x))) :
    ∑ x ∈ A, max (K A H x-1) 0 ≤
    4*((A.card:ℝ)-(∑ x ∈ A, mark cell u x)-∑ x ∈ A, mark cell v x) := by
  let T := fun x => mark cell u x + mark cell v x
  let corr := fun x => if par u = par v then
      (if par (cell x) = par u then (-1:ℝ) else 1) else 0
  have hcorr : ∑ x ∈ A, K A H x*corr x = 0 := by
    by_cases h : par u = par v
    · simp only [corr,h,ite_true]
      exact signed_degree A H v hp
    · simp [corr,h]
  have hT (x) : T x ≤ 1 := by
    unfold T mark
    split_ifs <;> norm_num
    grind
  have point (x) : max (K A H x-1) 0 ≤
      4*(1-T x)+K A H x*T x-adj A H T x+K A H x*corr x/4 := by
    obtain ⟨hk,hk'⟩ := K_bounds A H hH x
    have hU := adj_mark A H u x (hi x)
    have hV := adj_mark A H v x (hi x)
    have hUV : adj A H T x = adj A H (mark cell u) x+adj A H (mark cell v) x :=
      adj_add A H _ _ _
    by_cases h : par u = par v
    · by_cases hc : par (cell x) = par u
      · have hzero := adj_mark_zero A H u x (hp x) hc
        have hzero' := adj_mark_zero A H v x (hp x) (hc.trans h)
        simp only [corr,h,hc,ite_true]
        have hle := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (hT x))
        apply max_le <;> linarith
      · have hx : cell x ≠ u := fun e => hc (congrArg par e)
        have hx' : cell x ≠ v := fun e => hc ((congrArg par e).trans h.symm)
        have ht : T x = 0 := by simp [T,mark,hx,hx']
        simp only [corr,← h,hc,ite_true,ite_false,ht]
        apply max_le <;> linarith
    · have hk0 : adj A H T x ≤ K A H x := by
        apply sum_le_sum
        intro i _
        split
        · exact hT _
        · exact le_rfl
      have hk1 : adj A H T x ≤ 1 := by
        by_cases hc : par (cell x) = par u
        · rw [hUV, adj_mark_zero A H u x (hp x) hc, zero_add]
          exact hV
        · have hc' : par (cell x) = par v := by
            revert hc h
            cases par (cell x) <;> cases par u <;> cases par v <;> decide
          rw [hUV, adj_mark_zero A H v x (hp x) hc', add_zero]
          exact hU
      have hle := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr (hT x))
      simp only [corr,h,ite_false]
      apply max_le <;> linarith
  have hsum := sum_le_sum (s := A) fun x _ => point x
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, div_eq_mul_inv,
    ← sum_mul, hcorr, sum_const, nsmul_eq_mul, adj_transport] at hsum
  have htotal : ∑ x ∈ A, T x = (∑ x ∈ A, mark cell u x)+∑ x ∈ A, mark cell v x :=
    sum_add_distrib
  linarith

end QuadraticSigns.Tail
