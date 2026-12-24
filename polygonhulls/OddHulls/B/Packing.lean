module

public import OddHulls.Interface
public import Chains.Hops

/-! `word_packing`: the cells of an ordered word without overlaps form a packing. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Relation
open Chains (ang rad ang_facts)

variable {k : ℕ}

theorem vertex_int (hk : 5 ≤ k) (r : ℝ) (p : Point) (a : ℝ) (j : ℕ) (w : ℤ) (h : (j : ℤ) ≡ w [ZMOD k]) :
    vertex k r p a j = p + r • unit (a + w * (2 * π / k)) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  obtain ⟨z, hz⟩ := h.dvd
  have : a + w * (2 * π / k) = a + j * (2 * π / k) + z * (2 * π) := by
    have : (w : ℝ) = j + k * z := by have := congrArg (Int.cast (R := ℝ)) hz; push_cast at this; linarith
    rw [this]; field_simp; ring
  rw [this, vertex]
  simp only [unit, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- The side of a cell between its vertices `q` and `q + 2`. -/
theorem side_int (hk : 5 ≤ k) (r : ℝ) (p : Point) (z q : ℤ) (hq : (q - z) % 2 = 1) : ∃ u < k,
    side k r p ((z + 1) * (π / k)) u = {p + r • unit (q * ang k), p + r • unit ((q + 2) * ang k)} := by
  have hk0 : (0 : ℤ) < k := by omega
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h0 := Int.emod_nonneg ((q - z - 1) / 2) hk0.ne'
  have h1 := Int.emod_lt_of_pos ((q - z - 1) / 2) hk0
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨w, hw⟩ : ∃ w : ℤ, q = z + 1 + 2 * w := ⟨(q - z - 1) / 2, by omega⟩
  have hw' : (q - z - 1) / 2 = w := by omega
  rw [hw'] at hu h1
  have c1 : (u : ℤ) ≡ w [ZMOD k] := by rw [← hu]; exact Int.mod_modEq _ _
  have c2 : (((u + 1) % k : ℕ) : ℤ) ≡ w + 1 [ZMOD k] := by
    push_cast; exact (Int.mod_modEq _ _).trans (c1.add_right 1)
  refine ⟨u, by omega, ?_⟩
  rw [side, vertex_int hk _ _ _ _ _ c1, vertex_int hk _ _ _ _ _ c2, hw]
  congr 5 <;> rw [ang] <;> push_cast <;> field_simp <;> ring

theorem common_side (hk : 5 ≤ k) (ho : Odd k) (h : ℕ → ℤ) (i : ℕ) (hi : (h i - i) % 2 = 0) : ∃ u < k, ∃ v < k,
    side k (radius k) (centre k h i) (((i : ℤ) + 1) * (π / k)) u =
      side k (radius k) (centre k h (i + 1)) ((((i + 1 : ℕ) : ℤ) + 1) * (π / k)) v := by
  obtain ⟨p, hp⟩ := ho
  obtain ⟨-, -, -, -, -, -, -, -, hr1⟩ := ang_facts hk
  obtain ⟨u, hu, e1⟩ := side_int hk (radius k) (centre k h i) i (h i - 1) (by omega)
  obtain ⟨v, hv, e2⟩ := side_int hk (radius k) (centre k h (i + 1)) (i + 1 : ℕ) (h i + k - 1) (by push_cast; omega)
  refine ⟨u, hu, v, hv, ?_⟩
  rw [e1, e2, Set.pair_comm]
  have hc : centre k h (i + 1) = centre k h i + unit (h i * ang k) := by rw [centre, Finset.sum_range_succ]; rfl
  have hr : radius k = rad k := rfl
  have s1 : ((h i + k - 1 : ℤ) : ℝ) * ang k = (h i * ang k - ang k) + π := by rw [← Chains.k_ang hk]; push_cast; ring
  have s2 : (((h i + k - 1 : ℤ) : ℝ) + 2) * ang k = (h i * ang k + ang k) + π := by rw [← Chains.k_ang hk]; push_cast; ring
  have s3 : ((h i - 1 : ℤ) : ℝ) * ang k = h i * ang k - ang k := by push_cast; ring
  have s4 : (((h i - 1 : ℤ) : ℝ) + 2) * ang k = h i * ang k + ang k := by push_cast; ring
  rw [hc, hr, s1, s2, s3, s4]
  have f1 : centre k h i + rad k • unit (h i * ang k + ang k) =
      centre k h i + unit (h i * ang k) + rad k • unit (h i * ang k - ang k + π) := by
    ext <;> simp only [unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_pi, sin_pi,
      cos_add, sin_add, cos_sub, sin_sub]
    · linear_combination cos (h i * ang k) * hr1
    · linear_combination sin (h i * ang k) * hr1
  have f2 : centre k h i + rad k • unit (h i * ang k - ang k) =
      centre k h i + unit (h i * ang k) + rad k • unit (h i * ang k + ang k + π) := by
    ext <;> simp only [unit, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, cos_pi, sin_pi,
      cos_add, sin_add, cos_sub, sin_sub]
    · linear_combination cos (h i * ang k) * hr1
    · linear_combination sin (h i * ang k) * hr1
  rw [f1, f2]

theorem word_packing : Target.word_packing := by
  intro k m h hk ho hO hC
  refine ⟨(ang_facts hk).2.2.2.2.2.2.2.1, fun i j hij => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · exact hC i j h1 (by omega)
    · exact (hC j i h1 (by omega)).symm
  · have key : ∀ n (hn : n < m + 1), ∀ R : Fin (m + 1) → Fin (m + 1) → Prop, (∀ i (hi : i < m),
        R ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ∧ R ⟨i + 1, by omega⟩ ⟨i, by omega⟩) →
        ReflTransGen R 0 ⟨n, hn⟩ ∧ ReflTransGen R ⟨n, hn⟩ 0 := by
      intro n hn R H
      induction n with
      | zero => exact ⟨.refl, .refl⟩
      | succ n ih =>
        have := ih (by omega)
        have := H n (by omega)
        exact ⟨.tail (by tauto) this.1, .head this.2 (by tauto)⟩
    intro i j
    have H := fun n (hn : n < m) => common_side hk ho h n (hO.2.1 n hn).1
    have K := fun n hn => key n hn (fun i j : Fin (m + 1) => ∃ u < k, ∃ v < k,
      side k (radius k) (centre k h i) (((i.val : ℝ) + 1) * (π / k)) u =
        side k (radius k) (centre k h j) (((j.val : ℝ) + 1) * (π / k)) v) fun n hn => by
      obtain ⟨u, hu, v, hv, e⟩ := H n hn
      exact ⟨⟨u, hu, v, hv, by simpa using e⟩, ⟨v, hv, u, hu, by simpa using e.symm⟩⟩
    exact (K i i.2).2.trans (K j j.2).1

end OddHulls.B
