module

public import FixedProof.DesignationTail
public import FixedProof.Greedy.Lemma32
public import FixedProof.ThirdScales

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

/-- The uniform-designation exceptional probability for the clipped test
is exponentially small in the clipping threshold on the square-root scale. -/
theorem uniform_designation_exception_at_cut {r n t u d m K L : ℕ} {h η C A δ : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    {v : Fin n → ℝ} (hv : Centred m v) (coord : ∀ x, |v x| ≤ C)
    (cross : ∀ i j : Fin n, i.val < m → m ≤ j.val → v i - v j ≤ 1)
    (norm : normSq v ≤ A * m) (A0 : 0 ≤ A) (δ0 : 0 ≤ δ)
    (size : u + t - 1 ≤ n - m)
    (tiny : 4 * A * t * Real.exp C ≤ δ * √(m : ℝ) / 4)
    {rep : Finset ℕ} (hrep : rep ⊆ range r) (hrep2 : rep.card = 2) :
    let f := Test.scoreClip r m d K L (δ * √(m : ℝ)) v F cut.shifted cross
    dmean n m t u (fun H R => by classical exact if f.NoPartition r rep H R then 0 else 1)
      (fun _ => 1) ≤ Real.exp (-(δ * √(m : ℝ) / 4)) := by
  classical
  have h0 := cut.hh
  let I := inside n m
  let N := (inside n m)ᶜ
  let H := holes n m t
  let R := reps n (u + t - 1)
  have hm : m ≤ n := by have := cut.hdm; omega
  have t_m : t - 1 ≤ m := by have := cut.hm; omega
  have hcH : H.card = t - 1 := card_holes t_m hm cut.ht
  have hcR : R.card = u + t - 1 := card_reps (size.trans (Nat.sub_le _ _))
  have subH : H ⊆ I := by
    intro x hx
    exact mem_inside.mpr (mem_filter.mp hx).2.2
  have subR : R ⊆ N := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_compl.mpr fun h => by have := mem_inside.mp h; omega
  have Pm : (H.card : ℝ) / I.card ≤ 2 * r * h := by
    rw [hcH, card_inside hm]
    have tsub : ((t - 1 : ℕ) : ℝ) ≤ t := by exact_mod_cast (Nat.sub_le t 1)
    have ht' := (abs_le.mp cut.tm).2
    have hη := mul_le_mul_of_nonneg_right cut.η1 (show 0 ≤ (r : ℝ) * h by positivity)
    exact (div_le_div_of_nonneg_right tsub cut.m0'.le).trans (by linarith only [ht', hη, show 0 ≤ (r : ℝ) * h by positivity])
  have PN : (R.card : ℝ) / N.card ≤ 2 * r * h := by
    rw [hcR, card_outside hm, cut.N_cast]
    have usub : ((u + t - 1 : ℕ) : ℝ) ≤ (t : ℝ) + u := by
      exact_mod_cast (show u + t - 1 ≤ t + u by omega)
    have ht' := (abs_le.mp cut.tN).2
    have hη := mul_le_mul_of_nonneg_right cut.η1 (show 0 ≤ (r : ℝ) * h by positivity)
    exact (div_le_div_of_nonneg_right usub cut.N0'.le).trans (by linarith only [ht', hη, show 0 ≤ (r : ℝ) * h by positivity])
  have mass : ((H.card : ℝ) / I.card * ∑ x ∈ I, v x ^ 2) +
      ((R.card : ℝ) / N.card * ∑ x ∈ N, v x ^ 2) ≤ 4 * A * t := by
    have hcut : (r : ℝ) * h * m ≤ 2 * t := by
      have key := cut.t_ge
      have eta : (1 / 2 : ℝ) ≤ 1 - η := by linarith only [cut.η1]
      have he := mul_le_mul_of_nonneg_right eta
        (show 0 ≤ (r : ℝ) * h * m by positivity)
      nlinarith only [key, he]
    calc
      _ ≤ (2 * r * h) * (∑ x ∈ I, v x ^ 2) +
          (2 * r * h) * ∑ x ∈ N, v x ^ 2 := add_le_add
        (mul_le_mul_of_nonneg_right Pm (sum_nonneg fun _ _ => sq_nonneg _))
        (mul_le_mul_of_nonneg_right PN (sum_nonneg fun _ _ => sq_nonneg _))
      _ = (2 * r * h) * normSq v := by
        rw [← mul_add]
        congr 1
        exact (split_sides (m := m) _).symm
      _ ≤ (2 * r * h) * (A * m) := mul_le_mul_of_nonneg_left norm (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hcut A0]
  have bd := uniform_clipped_exception (m := m) (d := d) (K := K) (L := L) (D := δ * √(m : ℝ)) cut.hr cut.ht (mul_nonneg δ0 (Real.sqrt_nonneg _))
    cut.shifted cut.feasible hv coord cross hrep hrep2 subH subR hcH mass
  dsimp only
  unfold dmean
  simp only [mul_one]
  exact bd.trans (Real.exp_le_exp.mpr (by linarith only [tiny]))

/-- In range (III) the uniform bound holds at all admissible cuts, with
the threshold on t chosen before the width and the family. Here A bounds
the normalized coefficient energy divided by the cut width. -/
theorem uniform_designation_exception_in_range_three {r : ℕ} (hr : 3 ≤ r)
    {ξ A δ C : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ (x : Data r) {m K L : ℕ} {η : ℝ} {F : Finset (Finset (Fin x.n))},
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      ∀ (cut : Cut r x.n x.t x.u x.d m K x.h η F) {v : Fin x.n → ℝ},
      Centred m v → (∀ i, |v i| ≤ C) →
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → v i - v j ≤ 1),
      normSq v ≤ A * m → x.u + x.t - 1 ≤ x.n - m →
      ∀ {rep : Finset ℕ}, rep ⊆ range r → rep.card = 2 →
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) v F cut.shifted cross
      dmean x.n m x.t x.u (fun H R => by classical
        exact if f.NoPartition r rep H R then 0 else 1) (fun _ => 1) ≤
        Real.exp (-(δ * √(m : ℝ) / 4)) := by
  let p := δ / (16 * A * Real.exp C)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨T, H⟩ := range_three_scales hr hξ hp
  refine ⟨T, ?_⟩
  intro x m K L η F hT hlog cut v hcent coord cross bound size rep repIn repCard
  have scale := (H x hT hlog cut).1
  have hP := Real.sqrt_pos.mpr cut.m0'
  rw [div_le_iff₀ hP] at scale
  have tSmall : 4 * A * (x.t : ℝ) * Real.exp C ≤ δ * √(m : ℝ) / 4 := by
    have hexp : 0 < Real.exp C := Real.exp_pos _
    calc
      _ ≤ 4 * A * (p * √(m : ℝ)) * Real.exp C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by positivity)) hexp.le
      _ = _ := by dsimp [p]; field_simp; norm_num
  exact uniform_designation_exception_at_cut (L := L) cut hcent coord cross bound hA.le hδ.le
    size tSmall repIn repCard

end Last
