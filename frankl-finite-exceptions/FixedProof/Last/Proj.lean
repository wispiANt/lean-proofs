module

public import FixedProof.Last.ExchangeC
public import FixedProof.Last.Cutoff

@[expose] public section

/-! Lemma 30, step (6): the projection of `T` on the centred linear functions of a uniform set, and its monotonicity. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {F : Finset (Finset (Fin n))}

/-- the variance factor `a (M - a) / (M (M - 1))` of a uniform `a`-subset of a side with `M` labels -/
noncomputable def vfac (M a : ℕ) : ℝ := (a : ℝ) * (M - a) / (M * (M - 1))

/-- the covariance of `T` with the indicator of a label in the set `σ A` -/
noncomputable def cov1 (m : ℕ) (T : Equiv.Perm (Fin n) → ℝ) (A : Finset (Fin n)) (x : Fin n) : ℝ := avg n m fun σ => T σ * on x (σ • A)

/-- the coefficient vector of the projection of `T` on the centred linear functions of `σ A` -/
noncomputable def proj (m : ℕ) (T : Equiv.Perm (Fin n) → ℝ) (A : Finset (Fin n)) (x : Fin n) : ℝ :=
  if x.val < m then (cov1 m T A x - (∑ y ∈ inside n m, cov1 m T A y) / m) / vfac m (A ∩ inside n m).card
  else (cov1 m T A x - (∑ y ∈ (inside n m)ᶜ, cov1 m T A y) / (n - m : ℕ)) / vfac (n - m) (A \ inside n m).card

theorem vfac_pos {M a : ℕ} (h0 : 0 < a) (h1 : a < M) : 0 < vfac M a := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast h0
  have a1 : (a : ℝ) + 1 ≤ M := by exact_mod_cast h1
  have : (1 : ℝ) ≤ a := by exact_mod_cast h0
  unfold vfac
  exact div_pos (mul_pos a0 (by linarith)) (mul_pos (by linarith) (by linarith))

theorem lin_on (c : Fin n → ℝ) (X : Finset (Fin n)) : lin c X = ∑ x, c x * on x X := by
  unfold lin on; simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]

/-- the linear function splits over the sides -/
theorem lin_split (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    lin c (σ • A) = lin c (σ • (A ∩ inside n m)) + lin c (σ • (A \ inside n m)) := by
  simp only [lin_smul]; exact (sum_inter_add_sum_sdiff A (inside n m) _).symm

theorem avg_lin {I : Finset (Fin n)} (hI : IsSide n m I) {A : Finset (Fin n)} (hA : A ⊆ I) {c : Fin n → ℝ} (hc : ∑ z ∈ I, c z = 0) :
    avg n m (fun σ => lin c (σ • A)) = 0 := by
  simp only [lin_smul, avg_sum]
  refine sum_eq_zero fun x hx => ?_
  have h := avg_point hI (hA hx) c
  rw [hc] at h
  have : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr ⟨x, hA hx⟩
  exact (mul_eq_zero.mp h).resolve_left this.ne'

theorem cov_side' {I : Finset (Fin n)} (hI : IsSide n m I) {A : Finset (Fin n)} (hA : A ⊆ I) (h1 : 1 < I.card) {c c' : Fin n → ℝ}
    (hc' : ∑ z ∈ I, c' z = 0) : avg n m (fun σ => lin c (σ • A) * lin c' (σ • A)) = vfac I.card A.card * ∑ z ∈ I, c z * c' z := by
  have h := cov_side hI hA (c := c) hc'
  have : (1 : ℝ) < I.card := by exact_mod_cast h1
  have h2 : (I.card : ℝ) * (I.card - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  unfold vfac; rw [div_mul_eq_mul_div, eq_div_iff h2, ← h]; ring

theorem cross_side {A B : Finset (Fin n)} (hA : A ⊆ inside n m) (hB : B ⊆ (inside n m)ᶜ) {c c' : Fin n → ℝ}
    (hc' : ∑ z ∈ (inside n m)ᶜ, c' z = 0) : avg n m (fun σ => lin c (σ • A) * lin c' (σ • B)) = 0 := by
  simp only [lin_smul, sum_mul_sum, avg_sum]
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => avg_cross (Or.inr rfl) (hB hy) (fun h => mem_compl.mp h (hA hx)) hc'

theorem card_out (hm : m ≤ n) : ((inside n m)ᶜ).card = n - m := by rw [card_compl, Fintype.card_fin, card_inside hm]

/-- covariance of two linear functions of `σ A`, the second centred -/
theorem cov_all (hm : 1 < m) (hn : 1 < n - m) (A : Finset (Fin n)) (c : Fin n → ℝ) {c' : Fin n → ℝ} (hc' : Centred m c') :
    avg n m (fun σ => lin c (σ • A) * lin c' (σ • A)) =
      vfac m (A ∩ inside n m).card * (∑ z ∈ inside n m, c z * c' z) + vfac (n - m) (A \ inside n m).card * ∑ z ∈ (inside n m)ᶜ, c z * c' z := by
  have hmn : m ≤ n := by omega
  have a1 : A ∩ inside n m ⊆ inside n m := inter_subset_right
  have a2 : A \ inside n m ⊆ (inside n m)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have h1 := cov_side' (Or.inl rfl) a1 (by rw [card_inside hmn]; exact hm) (c := c) hc'.1
  have h2 := cov_side' (Or.inr rfl) a2 (by rw [card_out hmn]; exact hn) (c := c) hc'.2
  have h3 := cross_side (n := n) a1 a2 (c := c) hc'.2
  have h4 : avg n m (fun σ => lin c (σ • (A \ inside n m)) * lin c' (σ • (A ∩ inside n m))) = 0 := by
    simp only [lin_smul, sum_mul_sum, avg_sum]
    exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => avg_cross (Or.inl rfl) (a1 hy) (mem_sdiff.mp hx).2 hc'.1
  rw [card_inside hmn] at h1; rw [card_out hmn] at h2
  rw [← h1, ← h2, ← add_zero (avg n m _ + avg n m _), ← add_zero (avg n m _ + avg n m _ + 0), ← h3]
  nth_rw 2 [h3]; rw [← h4, ← avg_add, ← avg_add, ← avg_add]
  refine avg_congr fun σ _ => ?_
  rw [lin_split (m := m) c, lin_split (m := m) c']; ring

theorem split_sides (g : Fin n → ℝ) : ∑ x, g x = ∑ x ∈ inside n m, g x + ∑ x ∈ (inside n m)ᶜ, g x := (sum_add_sum_compl _ _).symm

variable {T : Equiv.Perm (Fin n) → ℝ} {A : Finset (Fin n)}

theorem proj_in {x : Fin n} (h : x ∈ inside n m) :
    proj m T A x = (cov1 m T A x - (∑ y ∈ inside n m, cov1 m T A y) / m) / vfac m (A ∩ inside n m).card := ite_eq_left (mem_inside.mp h)
theorem proj_out {x : Fin n} (h : x ∈ (inside n m)ᶜ) :
    proj m T A x = (cov1 m T A x - (∑ y ∈ (inside n m)ᶜ, cov1 m T A y) / (n - m : ℕ)) / vfac (n - m) (A \ inside n m).card :=
  ite_eq_right fun h' => mem_compl.mp h (mem_inside.mpr h')

theorem proj_centred (hm : 0 < m) (hn : m < n) : Centred m (proj m T A) := by
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have n0 : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - m ≠ 0)
  constructor <;> unfold lin
  · rw [sum_congr rfl fun x hx => proj_in hx, ← sum_div, sum_sub_distrib, sum_const, card_inside hn.le, nsmul_eq_mul, mul_div_cancel₀ _ m0, sub_self, zero_div]
  · rw [sum_congr rfl fun x hx => proj_out hx, ← sum_div, sum_sub_distrib, sum_const, card_out hn.le, nsmul_eq_mul, mul_div_cancel₀ _ n0, sub_self, zero_div]

/-- the projection has the same covariances as `T` -/
theorem proj_inner (hm : 1 < m) (hn : 1 < n - m) (h1 : vfac m (A ∩ inside n m).card ≠ 0) (h2 : vfac (n - m) (A \ inside n m).card ≠ 0)
    {c : Fin n → ℝ} (hc : Centred m c) :
    avg n m (fun σ => T σ * lin c (σ • A)) = avg n m fun σ => lin (proj m T A) (σ • A) * lin c (σ • A) := by
  rw [cov_all hm hn A _ hc, mul_sum, mul_sum]
  have e1 : avg n m (fun σ => T σ * lin c (σ • A)) = ∑ x, cov1 m T A x * c x := by
    unfold cov1
    simp only [lin_on, mul_sum, avg_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_comm (avg n m _), ← avg_mul]; exact avg_congr fun σ _ => by ring
  rw [e1, split_sides (m := m)]
  have s1 : ∀ x ∈ inside n m, vfac m (A ∩ inside n m).card * (proj m T A x * c x) = cov1 m T A x * c x - (∑ y ∈ inside n m, cov1 m T A y) / m * c x := fun x hx => by
    rw [proj_in hx]; field_simp
  have s2 : ∀ x ∈ (inside n m)ᶜ, vfac (n - m) (A \ inside n m).card * (proj m T A x * c x) =
      cov1 m T A x * c x - (∑ y ∈ (inside n m)ᶜ, cov1 m T A y) / (n - m : ℕ) * c x := fun x hx => by
    rw [proj_out hx]; field_simp
  rw [sum_congr rfl s1, sum_congr rfl s2, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have c1 : ∑ x ∈ inside n m, c x = 0 := hc.1
  have c2 : ∑ x ∈ (inside n m)ᶜ, c x = 0 := hc.2
  rw [c1, c2]; ring

/-- the projection is the best centred linear approximation -/
theorem proj_opt (hm : 1 < m) (hn : 1 < n - m) (h1 : vfac m (A ∩ inside n m).card ≠ 0) (h2 : vfac (n - m) (A \ inside n m).card ≠ 0)
    {c : Fin n → ℝ} (hc : Centred m c) :
    avg n m (fun σ => (T σ - lin (proj m T A) (σ • A)) ^ 2) ≤ avg n m fun σ => (T σ - lin c (σ • A)) ^ 2 := by
  have hp : Centred m (proj m T A) := proj_centred (by omega) (by omega)
  have a1 := proj_inner (T := T) hm hn h1 h2 hc
  have a2 := proj_inner (T := T) hm hn h1 h2 hp
  have a3 : 0 ≤ avg n m fun σ => (lin (proj m T A) (σ • A) - lin c (σ • A)) ^ 2 := avg_nonneg fun _ _ => sq_nonneg _
  have e1 : ∀ f g : Equiv.Perm (Fin n) → ℝ, avg n m (fun σ => (f σ - g σ) ^ 2) =
      avg n m (fun σ => f σ ^ 2) - 2 * avg n m (fun σ => f σ * g σ) + avg n m fun σ => g σ * g σ := fun f g => by
    rw [← avg_mul, ← avg_sub, ← avg_add]; exact avg_congr fun σ _ => by ring
  rw [e1] at a3 ⊢; rw [e1, a1, a2]
  have e2 : avg n m (fun σ => lin (proj m T A) (σ • A) ^ 2) = avg n m fun σ => lin (proj m T A) (σ • A) * lin (proj m T A) (σ • A) :=
    avg_congr fun σ _ => sq _
  rw [e2] at a3; linarith

/-- if exchanging `x` for a later `y` does not lower `T`, then the projection is nondecreasing on each side -/
theorem proj_mono (h1 : 0 ≤ vfac m (A ∩ inside n m).card) (h2 : 0 ≤ vfac (n - m) (A \ inside n m).card)
    (hT : ∀ σ ∈ sides n m, ∀ x y : Fin n, x < y → (x.val < m ↔ y.val < m) → x ∈ σ • A → y ∉ σ • A → T σ ≤ T (Equiv.swap x y * σ)) :
    MonoSides m (proj m T A) := by
  intro x y hxy hs
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have key : cov1 m T A x ≤ cov1 m T A y := by
    have hτ := swap_mem hs
    have o1 : ∀ σ : Equiv.Perm (Fin n), on x ((Equiv.swap x y * σ) • A) = on y (σ • A) := fun σ => by
      have : x ∈ (Equiv.swap x y * σ) • A ↔ y ∈ σ • A := by rw [mul_smul, mem_smul_iff, Equiv.swap_inv, Equiv.swap_apply_left]
      simp only [on, this]
    have o2 : ∀ σ : Equiv.Perm (Fin n), on y ((Equiv.swap x y * σ) • A) = on x (σ • A) := fun σ => by
      have : y ∈ (Equiv.swap x y * σ) • A ↔ x ∈ σ • A := by rw [mul_smul, mem_smul_iff, Equiv.swap_inv, Equiv.swap_apply_right]
      simp only [on, this]
    let g : Equiv.Perm (Fin n) → ℝ := fun σ => T σ * (on y (σ • A) - on x (σ • A))
    have e1 : cov1 m T A y - cov1 m T A x = avg n m g := by
      unfold cov1; rw [← avg_sub]; exact avg_congr fun σ _ => by ring
    have e2 : 2 * avg n m g = avg n m fun σ => (T (Equiv.swap x y * σ) - T σ) * (on x (σ • A) - on y (σ • A)) := by
      rw [two_mul]; nth_rw 2 [← avg_mul_left hτ g]
      rw [← avg_add]; refine avg_congr fun σ _ => ?_
      simp only [g, o1, o2]; ring
    have e3 : 0 ≤ avg n m fun σ => (T (Equiv.swap x y * σ) - T σ) * (on x (σ • A) - on y (σ • A)) := by
      refine avg_nonneg fun σ hσ => ?_
      unfold on
      by_cases a : x ∈ σ • A <;> by_cases b : y ∈ σ • A
      · simp [a, b]
      · have := hT σ hσ x y hlt hs a b
        simp only [a, b, ite_true, ite_false]; linarith
      · have := hT _ ((sides n m).mul_mem hτ hσ) x y hlt hs (by rw [mul_smul, mem_smul_iff, Equiv.swap_inv, Equiv.swap_apply_left]; exact b)
          (by rw [mul_smul, mem_smul_iff, Equiv.swap_inv, Equiv.swap_apply_right]; exact a)
        rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at this
        simp only [a, b, ite_true, ite_false]; linarith
      · simp [a, b]
    linarith
  by_cases hx : x.val < m
  · rw [proj_in (mem_inside.mpr hx), proj_in (mem_inside.mpr (hs.mp hx))]; gcongr
  · rw [proj_out (mem_compl.mpr fun h => hx (mem_inside.mp h)), proj_out (mem_compl.mpr fun h => hx (hs.mpr (mem_inside.mp h)))]; gcongr

/-- the cutoff satisfies the exchange condition -/
theorem cutoff_swap (hF : Shifted F) (L : ℕ) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) {x y : Fin n} (hxy : x < y)
    (hs : x.val < m ↔ y.val < m) (hx : x ∈ σ • start n m d K) (hy : y ∉ σ • start n m d K) :
    cutoff r m d K L F σ ≤ cutoff r m d K L F (Equiv.swap x y * σ) := by
  unfold cutoff
  refine add_le_add_right (Nat.cast_le.mpr (card_le_card fun j hj => ?_)) _
  rw [mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hj := hj.2
  rw [chain_eq] at hj ⊢; rw [mul_smul]
  by_cases h : x ∈ σ • start n m d (rank K j) ↔ y ∈ σ • start n m d (rank K j)
  · rw [swap_smul_same h]; exact hj
  have hsx : (σ⁻¹ x).val < m ↔ x.val < m := (sides n m).inv_mem hσ x
  have hsy : (σ⁻¹ y).val < m ↔ y.val < m := (sides n m).inv_mem hσ y
  rw [mem_smul_iff, mem_start] at hx hy
  have h' := h
  rw [mem_smul_iff, mem_smul_iff, mem_start, mem_start] at h'
  have a1 : x ∈ σ • start n m d (rank K j) ∧ y ∉ σ • start n m d (rank K j) := by
    rw [mem_smul_iff, mem_smul_iff, mem_start, mem_start]
    generalize (σ⁻¹ x).val = p at *; generalize (σ⁻¹ y).val = q at *; generalize rank K j = a at *
    omega
  rw [swap_smul a1.1 a1.2]
  exact hF _ hj x y hxy a1.1 a1.2

end Last
