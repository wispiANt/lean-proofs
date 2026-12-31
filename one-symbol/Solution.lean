module

public import OneSymbol

@[expose] public section

namespace OneSymbol
open Finset

/-- Final closure step. The input family consists of the distinct outputs,
before translation or upward closure. -/
theorem close_outputs {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {p D err : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (Z : Finset (Finset (Fin n)))
    (hZ : Real.exp (-(D + err)) ≤ mass p Z)
    (hpair : ∀ S ∈ Z, ∀ T ∈ Z, ∀ g ∈ G, ∀ h ∈ G,
      (S.map g.toEmbedding ∩ T.map h.toEmbedding).Nonempty) :
    ∃ B : Finset (Finset (Fin n)), B.Nonempty ∧ Increasing B ∧ StableSets G B ∧ Meets B ∧
      -Real.log (mass p B) ≤ D + err := by
  classical
  let B := univ.filter fun U : Finset (Fin n) =>
    ∃ S ∈ Z, ∃ g ∈ G, S.map g.toEmbedding ⊆ U
  have memB (U) : U ∈ B ↔ ∃ S ∈ Z, ∃ g ∈ G, S.map g.toEmbedding ⊆ U := by
    simp [B]
  have hsub : Z ⊆ B := by
    intro S hs
    refine (memB _).mpr ⟨S, hs, 1, G.one_mem, ?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact hj
  have hm : Real.exp (-(D + err)) ≤ mass p B := by
    apply hZ.trans
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
  refine ⟨B, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hm
    exact (Real.exp_pos _).not_ge (by simpa [mass] using hm)
  · intro U hU V hV
    obtain ⟨S, hs, g, hg, hu⟩ := (memB U).mp hU
    exact (memB V).mpr ⟨S, hs, g, hg, hu.trans hV⟩
  · intro h hh U hU
    obtain ⟨S, hs, g, hg, hu⟩ := (memB U).mp hU
    refine (memB _).mpr ⟨S, hs, h * g, G.mul_mem hh hg, ?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact mem_map.mpr ⟨g j, hu (mem_map.mpr ⟨j,hj,rfl⟩), rfl⟩
  · intro U hU V hV
    obtain ⟨S, hs, g, hg, hu⟩ := (memB U).mp hU
    obtain ⟨T, ht, h, hh, hv⟩ := (memB V).mp hV
    obtain ⟨i,hi⟩ := hpair S hs T ht g hg h hh
    exact ⟨i, mem_inter.mpr ⟨hu (mem_inter.mp hi).1, hv (mem_inter.mp hi).2⟩⟩
  · have h := Real.log_le_log (Real.exp_pos _) hm
    rw [Real.log_exp] at h
    linarith

/-- Growing-alphabet comparison. The action is represented by its image on sites. -/
theorem comparison (h D₀ : ℝ) (hh : 0 < h) (hD : 0 < D₀) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ k₀ : ℕ, 3 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, 0 < n →
    |(k : ℝ)^2 * Real.log k / n - h| ≤ δ →
    ∀ G : Subgroup (Equiv.Perm (Fin n)), ∀ F : Finset (Fin n → Fin k),
    F.Nonempty → Agrees F → StableWords G F → loss F ≤ D₀ * ((n : ℝ) / k) →
    ∃ B : Finset (Finset (Fin n)), B.Nonempty ∧ Increasing B ∧ StableSets G B ∧ Meets B ∧
      -Real.log (mass (1 / (k : ℝ)) B) ≤
        loss F + C * ((n : ℝ) / k) * (Real.log (Real.log k) / Real.log k) := by
  let k₀ := max 3 ⌈Real.exp (100 * threshold h D₀)⌉₊
  refine ⟨500*(D₀+2),h/2,by positivity,by positivity,k₀,le_max_left _ _,?_⟩
  intro k hk n hn hc G F hF hf hg hd
  have hk3 : 3 ≤ k := (le_max_left _ _).trans hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0:ℝ) < k := by linarith
  have he : Real.exp (100 * threshold h D₀) ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk))
  have hx : threshold h D₀ ≤ Real.log k / 100 := by
    have hhx := (Real.le_log_iff_exp_le hk0).mpr he
    linarith
  obtain ⟨hbig,hN,hNk,⟨a⟩⟩ := window hh hD hk3 hn hx hc
  have hs : 100 ≤ Real.log k := by linarith
  have hsn : Real.log k ≤ (n:ℝ)/k := by
    rw [show 100 * (Real.log k / 100) = Real.log k by ring,Real.exp_log hk0] at hNk
    linarith [Real.log_le_sub_one_of_pos hk0]
  have ht0 : 0 < (k:ℝ)-1 := by linarith
  have ht : 1 / ((k:ℝ)-1) ≤ 1 := (div_le_iff₀ ht0).mpr (by linarith)
  have hpt : (1-1/(k:ℝ))*(1/((k:ℝ)-1)) = 1/(k:ℝ) := by field_simp
  obtain ⟨Z,hZ,hm⟩ := finite_conversion hk3 a G F hf hg rfl (by positivity)
    ht hpt (Real.exp_pos _) (show 1 ≤ Real.log k by linarith)
  refine close_outputs (by positivity) ((div_le_iff₀ hk0).mpr (by linarith)) Z ?_ hZ
  apply loss_estimate hD hN hs hsn hd
  rw [show Real.exp (-loss F) = (F.card : ℝ)/(k:ℝ)^n by
    unfold loss
    have := Finset.card_pos.mpr hF
    rw [neg_neg,Real.exp_log (by positivity)]]
  simpa only [← mul_div_assoc,mul_one] using hm

end OneSymbol
