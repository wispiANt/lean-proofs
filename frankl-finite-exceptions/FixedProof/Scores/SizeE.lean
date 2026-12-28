module

public import FixedProof.Scores.SizeD
public import FixedProof.Last.Charge
public import FixedProof.Last.Moments

@[expose] public section

/-! Lemma 44 for the cutoff of the family (the mass comparison is Lemma 28 (a) with `s = 0`), and with the errors in the form `ε (1 + h S²)`. -/
open Finset

namespace Last.Sc
variable {r n t u d m K : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))}

theorem avg_cut (c : Cut r n t u d m K h η F) (L : ℕ) {j : ℤ} (hj : j ∈ Ioc (-((r - 1 : ℕ) * L : ℤ)) (L : ℤ)) :
    avg n m (fun σ => if j ≤ cutoff r m d K L F σ then (1 : ℝ) else 0) = acc m d F (rank K j) := by
  rw [acc_avg]
  refine avg_congr fun σ hσ => ?_
  rw [mem_Ioc] at hj
  have := le_cutoff (r := r) (K := K) (L := L) c.sized c.shifted c.hdm c.hd0 hσ hj.1 hj.2
  unfold ind; simp only [this]

/-- the ranks in the clip have at least the mass of the block, up to `U(L)` -/
theorem clip_mass (c : Cut r n t u d m K h η F) {L : ℕ} (hL : (r - 1) * L ≤ K) :
    -(upper m d K F L) ≤ ∑ j ∈ Ioc (-((r - 1 : ℕ) * L : ℤ)) (L : ℤ), weight n d m (rank K j) *
      (avg n m (fun σ => if j ≤ cutoff r m d K L F σ then 1 else 0) - if j ≤ 0 then 1 else 0) := by
  have W := weight_nonneg n d m
  have p0 := acc_nonneg (m := m) (d := d) F
  have p1 := acc_le_one (m := m) (d := d) F
  have hKd := c.hKd
  rw [sum_congr rfl fun j hj => by rw [avg_cut c L hj]]
  set b : ℤ := ((r - 1 : ℕ) * L : ℤ) with hb
  have hbK : b ≤ K := by rw [hb]; exact_mod_cast hL
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have un : Ioc (-b) (L : ℤ) = Ioc (-b) 0 ∪ Ioc 0 (L : ℤ) := (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  have dj : Disjoint (Ioc (-b) 0) (Ioc 0 (L : ℤ)) := by rw [disjoint_left]; intro x; simp only [mem_Ioc]; omega
  rw [un, sum_union dj]
  have e1 : ∑ j ∈ Ioc (-b) 0, weight n d m (rank K j) * (acc m d F (rank K j) - if j ≤ 0 then 1 else 0) =
      -∑ j ∈ Ioc (-b) 0, weight n d m (rank K j) * (1 - acc m d F (rank K j)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_Ioc.mp hj).2]; ring
  have e2 : ∑ j ∈ Ioc 0 (L : ℤ), weight n d m (rank K j) * (acc m d F (rank K j) - if j ≤ 0 then 1 else 0) =
      ∑ j ∈ Ioc 0 (L : ℤ), weight n d m (rank K j) * acc m d F (rank K j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (by have := (mem_Ioc.mp hj).1; omega), sub_zero]
  rw [e1, e2]
  have i1 : Set.InjOn (rank K) (Ioc (-b) 0 : Finset ℤ) := fun x hx y hy h => by
    simp only [coe_Ioc, Set.mem_Ioc] at hx hy; unfold rank at h; omega
  have i2 : Set.InjOn (rank K) (Ioc 0 (L : ℤ) : Finset ℤ) := fun x hx y hy h => by
    simp only [coe_Ioc, Set.mem_Ioc] at hx hy; unfold rank at h; omega
  have f1 : ∑ j ∈ Ioc (-b) 0, weight n d m (rank K j) * (1 - acc m d F (rank K j)) ≤ lower m d K F 0 := by
    rw [← sum_image (f := fun a => weight n d m a * (1 - acc m d F a)) i1]
    unfold lower
    refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => mul_nonneg (W a) (by linarith [p1 a])
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    simp only [mem_Ioc] at hj; simp only [mem_filter, mem_range]; unfold rank; omega
  have f2 : upper m d K F 0 ≤ upper m d K F L + ∑ j ∈ Ioc 0 (L : ℤ), weight n d m (rank K j) * acc m d F (rank K j) := by
    rw [← sum_image (f := fun a => weight n d m a * acc m d F a) i2]
    unfold upper
    refine (sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => mul_nonneg (W a) (p0 a)).trans
      (sum_union_inter (f := fun a => weight n d m a * acc m d F a) (s₁ := (range (d + 1)).filter (K + L < ·))
        (s₂ := (Ioc 0 (L : ℤ)).image (rank K)) ▸ le_add_of_nonneg_right (sum_nonneg fun a _ => mul_nonneg (W a) (p0 a)))
    simp only [mem_filter, mem_range, mem_union, mem_image, mem_Ioc] at ha ⊢
    by_cases h : K + L < a
    · exact Or.inl ⟨ha.1, h⟩
    · exact Or.inr ⟨(a : ℤ) - K, by omega, by unfold rank; omega⟩
  have f3 := c.charge 0
  rw [mul_zero] at f3
  linarith

/-- **Lemma 44** for the family: `T = T_L` with `b L ≤ m^{2/3}`, `h P ≤ 1`. -/
theorem lemma44_cutoff (c : Cut r n t u d m K h η F) (hP : h * √(m : ℝ) ≤ 1) {L : ℕ} (hL3 : (((r - 1) * L : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2)
    (hL1 : (((r - 1) * L : ℕ) : ℝ) ≤ m / (32 * r)) :
    -(h / v r) * avg n m (fun σ => (cutoff r m d K L F σ : ℝ) * (cutoff r m d K L F σ + 1)) - upper m d K F L / weight n d m K -
        Csz r * avg n m (fun σ => |(cutoff r m d K L F σ : ℝ)| * Er m h η |(cutoff r m d K L F σ : ℝ)|) ≤
      avg n m fun σ => √(m : ℝ) * psi (lam r n m) (cutoff r m d K L F σ / √(m : ℝ)) := by
  have hr := c.hr
  have hLA : L ≤ (r - 1) * L := Nat.le_mul_of_pos_left L (by omega)
  refine lemma44 c hP hLA hL3 hL1 (fun σ _ => ⟨by push_cast; exact cutoff_ge L σ, cutoff_le L σ⟩) ?_
  rw [div_mul_cancel₀ _ c.W0.ne']
  have := clip_mass c (L := L) (by exact_mod_cast hL1.trans c.K_ge)
  push_cast; exact_mod_cast this

/-- the errors of Lemma 44 are `o(1 + h S²)` if the first four moments of `T` are of order `S^k`, `S = o(P)`, `h P = o(1)` -/
theorem errors_small (hr : 3 ≤ r) {C₀ ε : ℝ} (hC : 0 ≤ C₀) (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {n t u d m K : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ κ → h * √(m : ℝ) ≤ κ → ∀ S : ℝ, 1 ≤ S → S ≤ κ * √(m : ℝ) →
      ∀ T : Equiv.Perm (Fin n) → ℤ, (∀ k ∈ Icc 1 4, avg n m (fun σ => |(T σ : ℝ)| ^ k) ≤ C₀ * S ^ k) →
        h / v r * avg n m (fun σ => (T σ : ℝ)) + Csz r * avg n m (fun σ => |(T σ : ℝ)| * Er m h η |(T σ : ℝ)|) ≤ ε * (1 + h * S ^ 2) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have Cs : 0 < Csz r := by unfold Csz; positivity
  set D := C₀ * (2 * r + 3 * Csz r) + 1 with hD
  have D0 : 0 < D := by positivity
  refine ⟨min 1 (ε / D), by positivity, min_le_left _ _, fun {n t u d m K h η F} c hη hP S hS hSP T hT => ?_⟩
  set κ := min 1 (ε / D)
  have κ0 : 0 < κ := by positivity
  have κ1 : κ ≤ 1 := min_le_left _ _
  have κD : κ * D ≤ ε := by have := min_le_right 1 (ε / D); rwa [le_div_iff₀ D0] at this
  have h0 := c.hh
  have η0 := c.η0
  have m0 := c.m0'
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr m0
  have P2 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt m0.le
  have v0 := v_pos r3
  have S0 : 0 < S := by linarith
  have κκ : κ * κ ≤ κ := mul_le_of_le_one_left κ0.le κ1
  have hS1 : h * S ≤ κ := by
    calc h * S ≤ h * (κ * √(m : ℝ)) := by gcongr
      _ = κ * (h * √(m : ℝ)) := by ring
      _ ≤ κ * κ := by gcongr
      _ ≤ κ := κκ
  have Sm : S ^ 2 / m ≤ κ := by
    rw [div_le_iff₀ m0]
    calc S ^ 2 ≤ (κ * √(m : ℝ)) ^ 2 := by gcongr
      _ = κ * κ * m := by rw [mul_pow, P2]; ring
      _ ≤ κ * m := by gcongr
  have Sm0 : 0 ≤ S ^ 2 / m := by positivity
  set g := h * S ^ 2 with hg
  have g0 : 0 ≤ g := by positivity
  have t1 : h / v r * avg n m (fun σ => (T σ : ℝ)) ≤ 2 * r * C₀ * κ := by
    have a1 : avg n m (fun σ => (T σ : ℝ)) ≤ C₀ * S := by
      have := hT 1 (by simp)
      simp only [pow_one] at this
      exact (avg_mono fun σ _ => le_abs_self _).trans this
    calc _ ≤ h / v r * (C₀ * S) := by gcongr
      _ = (1 / v r) * C₀ * (h * S) := by ring
      _ ≤ (2 * r) * C₀ * κ := by gcongr; exact v_inv_le r3
  have e : avg n m (fun σ => |(T σ : ℝ)| * Er m h η |(T σ : ℝ)|) = (η * h + 1 / m) * avg n m (fun σ => |(T σ : ℝ)| ^ 2) +
      h ^ 2 * avg n m (fun σ => |(T σ : ℝ)| ^ 3) + (1 / (m : ℝ) ^ 2 + h / m) * avg n m (fun σ => |(T σ : ℝ)| ^ 4) := by
    rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_add, ← avg_add]
    refine avg_congr fun σ _ => ?_
    unfold Er; ring
  have t2 : avg n m (fun σ => |(T σ : ℝ)| * Er m h η |(T σ : ℝ)|) ≤ C₀ * (3 * κ * (1 + g)) := by
    rw [e]
    calc _ ≤ (η * h + 1 / m) * (C₀ * S ^ 2) + h ^ 2 * (C₀ * S ^ 3) + (1 / (m : ℝ) ^ 2 + h / m) * (C₀ * S ^ 4) := by
          gcongr
          · exact hT 2 (by simp)
          · exact hT 3 (by simp)
          · exact hT 4 (by simp)
      _ = C₀ * (η * g + S ^ 2 / m + (h * S) * g + (S ^ 2 / m) * (S ^ 2 / m) + (S ^ 2 / m) * g) := by rw [hg]; field_simp; ring
      _ ≤ C₀ * (κ * g + κ + κ * g + κ * κ + κ * g) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          exact add_le_add (add_le_add (add_le_add (add_le_add (by gcongr) Sm) (by gcongr)) (mul_le_mul Sm Sm Sm0 κ0.le)) (by gcongr)
      _ ≤ C₀ * (3 * κ * (1 + g)) := by gcongr; linarith
  calc _ ≤ 2 * r * C₀ * κ + Csz r * (C₀ * (3 * κ * (1 + g))) := add_le_add t1 (mul_le_mul_of_nonneg_left t2 Cs.le)
    _ ≤ 2 * r * C₀ * κ * (1 + g) + Csz r * (C₀ * (3 * κ * (1 + g))) := by
        refine add_le_add ?_ le_rfl; exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = κ * (D - 1) * (1 + g) := by rw [hD]; ring
    _ ≤ κ * D * (1 + g) := by gcongr; linarith
    _ ≤ ε * (1 + g) := by gcongr

/-- **Lemma 44** as in the paper, for any cutoff with moments of order `S^k`: `P E ψ(T/P) ≥ -(h/v) E T² - δ - ε (1 + h S²)` -/
theorem lemma44_o (hr : 3 ≤ r) {C₀ ε : ℝ} (hC : 0 ≤ C₀) (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ {n t u d m K : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))}, Cut r n t u d m K h η F → η ≤ κ → h * √(m : ℝ) ≤ κ → ∀ S : ℝ, 1 ≤ S → S ≤ κ * √(m : ℝ) →
      ∀ (A L : ℕ), L ≤ A → (A : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 → (A : ℝ) ≤ m / (32 * r) →
      ∀ T : Equiv.Perm (Fin n) → ℤ, (∀ σ ∈ sides n m, -(A : ℤ) ≤ T σ ∧ T σ ≤ L) →
        (∀ k ∈ Icc 1 4, avg n m (fun σ => |(T σ : ℝ)| ^ k) ≤ C₀ * S ^ k) → ∀ δ : ℝ,
        -(δ * weight n d m K) ≤ ∑ j ∈ Ioc (-(A : ℤ)) L, weight n d m (rank K j) *
          (avg n m (fun σ => if j ≤ T σ then 1 else 0) - if j ≤ 0 then 1 else 0) →
        -(h / v r) * avg n m (fun σ => (T σ : ℝ) ^ 2) - δ - ε * (1 + h * S ^ 2) ≤
          avg n m fun σ => √(m : ℝ) * psi (lam r n m) (T σ / √(m : ℝ)) := by
  obtain ⟨κ, κ0, κ1, H⟩ := errors_small hr hC hε
  refine ⟨κ, κ0, κ1, fun {n t u d m K h η F} c hη hP S hS hSP A L hLA h3 h1 T hT hM δ hs => ?_⟩
  have a := lemma44 c (hP.trans κ1) hLA h3 h1 hT hs
  have b := H c hη hP S hS hSP T hM
  have e : avg n m (fun σ => (T σ : ℝ) * (T σ + 1)) = avg n m (fun σ => (T σ : ℝ) ^ 2) + avg n m fun σ => (T σ : ℝ) := by
    rw [← avg_add]; exact avg_congr fun σ _ => by ring
  rw [e, mul_add] at a
  linarith

end Last.Sc
