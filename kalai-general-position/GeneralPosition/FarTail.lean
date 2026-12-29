module

public import GeneralPosition.Far

@[expose] public section

open Finset
namespace Cascade.Failure
open Far
noncomputable section
variable {d r k : ℕ} (f : Failure d r k)

theorem small_fraction (hd : 400000 ≤ transverse f.X f.x) (i : Fin r) :
    (f.rank i:ℝ) ≤ 0.00122*transverse f.X f.x := by
  have h : 500*((f.rank i:ℝ)*((f.rank i:ℝ)+1)) < 293*(transverse f.X f.x:ℝ) := by
    exact_mod_cast f.certified_start.2 i
  have hD : (400000:ℝ) ≤ transverse f.X f.x := by exact_mod_cast hd
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) (f.rank i)]

-- The remaining obligation on a selected family of high ranks.
def FarTest :=
  ∀ c : ℕ, 24 ≤ c → ∀ J ⊆ f.above c,
    12+tau c*transverse f.X f.x ≤ (J.card:ℝ) →
    (J.card:ℝ) ≤ 13+tau c*transverse f.X f.x →
    1000*(∑ i ∈ J, (f.rank i+1)) ≤ 186*transverse f.X f.x → False

theorem far_step (hd : 400000 ≤ transverse f.X f.x) (ht : f.FarTest)
    {c : ℕ} (hc : 24 ≤ c) (hp : (f.tail c:ℝ) ≤ 0.08*transverse f.X f.x) :
    ((f.above c).card:ℝ) ≤ 12+tau c*transverse f.X f.x := by
  let D : ℝ := transverse f.X f.x
  have hD : (400000:ℝ) ≤ D := by unfold D; exact_mod_cast hd
  have hn : 0 ≤ tau c*D := by
    have := root_nn c
    unfold tau
    positivity
  by_contra! he
  let t := ⌊tau c*D⌋₊+13
  have hu : (t:ℝ) ≤ 13+tau c*D := by
    unfold t
    push_cast
    linarith [Nat.floor_le hn]
  have hl : 12+tau c*D ≤ (t:ℝ) := by
    unfold t
    push_cast
    linarith [Nat.lt_floor_add_one (tau c*D)]
  have hj : t ≤ (f.above c).card := by
    have h : ((⌊tau c*D⌋₊:ℕ):ℝ)+12 < (f.above c).card := by
      linarith [Nat.floor_le hn]
    have h' : ⌊tau c*D⌋₊+12 < (f.above c).card := by exact_mod_cast h
    exact h'
  obtain ⟨J,hj,hcard⟩ := exists_subset_card_eq hj
  rw [← hcard] at hu hl
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by rw [hcard]; unfold t; omega)
  have hc' : (c:ℝ) ≤ 0.00122*D :=
    (Nat.cast_le.mpr (mem_filter.mp (hj hi)).2).trans (f.small_fraction hd i)
  apply ht c hc J hj hl hu
  have hs : (↑(∑ i ∈ J, (f.rank i+1)) : ℝ) ≤ (f.tail c:ℝ)+((c:ℝ)+1)*J.card := by
    exact_mod_cast f.cost_bound J c
  have hcost : 1000*(↑(∑ i ∈ J, (f.rank i+1)) : ℝ) ≤ 186*D := by
    linarith only [hs,hD,hc',hp,mul_le_mul_of_nonneg_left hu
      (show 0 ≤ (c:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right (rate_mono hc)
      (show 0 ≤ D by positivity)]
  unfold D at hcost
  exact_mod_cast hcost

theorem far_tail (hd : 400000 ≤ transverse f.X f.x) (ht : f.FarTest) :
    100*f.tail 23 ≤ 8*transverse f.X f.x := by
  obtain ⟨a,ha⟩ := f.row_positive
  obtain ⟨i,_,hi⟩ := univ.exists_max_image f.rank ⟨a,mem_univ a⟩
  let B := max 23 (f.rank i)
  let D : ℝ := transverse f.X f.x
  have hD : (400000:ℝ) ≤ D := by unfold D; exact_mod_cast hd
  have hb : (B:ℝ) ≤ 0.00122*D := by
    rw [show B = max 23 (f.rank i) from rfl,Nat.cast_max]
    exact max_le (by push_cast;linarith) (f.small_fraction hd i)
  have hbound {c : ℕ} (hc : 23 ≤ c) : reserve c ≤ reserve 23 := by
    induction c, hc using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have h : 0 ≤ tau (j+1) := by unfold tau; have := root_nn (j+1); positivity
      linarith [reserve_step hj]
  let P := fun c => (f.tail c:ℝ) ≤ 12*((B:ℝ)-c)+reserve c*D
  have upper {c : ℕ} (hc : 23 ≤ c) (h : P c) : (f.tail c:ℝ) ≤ 0.08*D := by
    unfold P at h
    linarith only [h,hb,Nat.cast_nonneg (α := ℝ) c,
      mul_le_mul_of_nonneg_right ((add_le_add_left (hbound hc) _).trans reserve_23)
        (show 0 ≤ D by positivity)]
  suffices P 23 by
    have h : 100*(f.tail 23:ℝ) ≤ 8*(transverse f.X f.x:ℝ) := by
      linarith only [upper le_rfl this]
    exact_mod_cast h
  apply Nat.decreasingInduction' (motive := P) (n := B) _ (le_max_left _ _)
  · have hz : f.tail B = 0 := sum_eq_zero fun j _ =>
      Nat.sub_eq_zero_of_le ((hi j (mem_univ j)).trans (le_max_right _ _))
    unfold P
    rw [hz,Nat.cast_zero,sub_self,mul_zero,zero_add]
    exact mul_nonneg (reserve_nn (le_max_left _ _)) (by positivity)
  intro c _ hc ih
  have ht' := f.far_step hd ht (show 24 ≤ c+1 by omega) (upper (by omega) ih)
  have he : f.tail c ≤ f.tail (c+1)+(f.above (c+1)).card := by
    simpa using f.update_tail (c := c+1) (e := c+1) (by omega) le_rfl le_rfl le_rfl
  have he' : (f.tail c:ℝ) ≤ (f.tail (c+1):ℝ)+(f.above (c+1)).card := by exact_mod_cast he
  unfold P at ih ⊢
  push_cast at ih
  linarith only [he',ht',ih,mul_le_mul_of_nonneg_right (reserve_step hc)
    (show 0 ≤ D by positivity)]

end
end Cascade.Failure
