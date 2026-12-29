module

public import GeneralPosition.Flow

@[expose] public section

open Finset
namespace Cascade.Failure
open Scalar Two
noncomputable section
variable {d r k K : ℕ} (f : Failure d r k)

theorem bonus_le (h7 : 16*f.countAt 7 ≤ 16*12+transverse f.X f.x)
    (h8 : 24*(f.above 8).card ≤ 24*12+transverse f.X f.x) (K : ℕ) :
    6*bonus (f.seven K) (f.higher K) ≤ (transverse f.X f.x:ℝ)^2 := by
  let D : ℝ := transverse f.X f.x
  have hd : 0 ≤ D := by unfold D; positivity
  have he : 16*(f.countAt 7:ℝ) ≤ 16*12+D := by
    unfold D; exact_mod_cast h7
  have he' : 24*((f.above 8).card:ℝ) ≤ 24*12+D := by unfold D; exact_mod_cast h8
  have hl : 12 ≤ slack (transverse f.X f.x) K := by
    unfold slack
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have h1 : f.seven K ≤ D/16 := max_le (by positivity) (by linarith)
  have h2 : f.higher K ≤ D/24 := max_le (by positivity) (by linarith)
  have h1' := pow_le_pow_left₀ (le_max_left _ _ : 0 ≤ f.seven K) h1 2
  have h2' := pow_le_pow_left₀ (le_max_left _ _ : 0 ≤ f.higher K) h2 2
  unfold bonus seven higher
  change _ ≤ D^2
  linarith only [h1',h2',sq_nonneg D]

theorem low_finish (hd : 400000 ≤ transverse f.X f.x)
    (hc : 2999*transverse f.X f.x ≤ 1000*∑ j, f.rank j)
    (hp : 1000*f.tail 7 ≤ 236*transverse f.X f.x)
    (h7 : 16*f.countAt 7 ≤ 16*12+transverse f.X f.x)
    (h8 : 24*(f.above 8).card ≤ 24*12+transverse f.X f.x)
    (hsup : ∀ K, 1 ≤ K → 400000*K ≤ 14*transverse f.X f.x → f.Supply K) : False := by
  obtain ⟨K,hk,hm,he⟩ := depth_exists _ hd
  obtain ⟨x,hx⟩ := roots (l := f.kept K) (fun _ => le_max_left _ _) (f.seven K) (f.higher K)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (Icc 1 6) x ⟨1,by simp⟩
  obtain ⟨hl,hq⟩ := mem_Icc.mp hi
  let D := transverse f.X f.x
  have hD : (400000:ℝ) ≤ D := by exact_mod_cast hd
  have hu : ∀ j, 1 ≤ j → j ≤ 6 → x j ≤ x i :=
    fun _ h1 h2 => hmax _ (mem_Icc.mpr ⟨h1,h2⟩)
  by_cases hv : x i ≤ 1.001*D
  · exact f.total_contra hd hm hc hp hx fun j h1 h2 => (hu j h1 h2).trans hv
  have hv' : 1.001*D < x i := lt_of_not_ge hv
  have hv1 : 1 ≤ x i := by linarith
  have hn : (univ.filter fun j => f.rank j = i).Nonempty := by
    by_contra! h
    have hz : f.kept K i = 0 := by
      simp [kept,countAt,h]
    have heq := hx.eq i hl hq
    rw [split_sum _ hq,hz,zero_mul,zero_add] at heq
    rcases hq.eq_or_lt with rfl|hlt
    · simp at heq
      have hb := f.bonus_le h7 h8 K
      change _ ≤ (D:ℝ)^2 at hb
      nlinarith
    have heq' := hx.eq (i+1) (by omega) hlt
    push_cast at heq'
    have hm' := pow_le_pow_left₀ (hx.nn _) (hu (i+1) (by omega) hlt) 2
    have hpos : 0 < bonus (f.seven K) (f.higher K) +
        ∑ j ∈ Icc (i+1) 6, f.kept K j*x j := by
      by_contra! hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) i) hneg]
    linarith
  obtain ⟨j,hj⟩ := hn
  have hj' := (mem_filter.mp hj).2
  have hflow := f.flow hx hm hk hv1 hu (hsup K hk hm) K le_rfl j
    ((mem_low _ _).mpr (by rw [hj'];exact ⟨hl,hq⟩)) ∅ ∅ (by simp) (by simp)
    (by simp) (by simp) (by simp) (f.unblocked j)
  rw [hj'] at hflow
  exact rate_contra hd hk he hv' hflow.2

end
end Cascade.Failure
