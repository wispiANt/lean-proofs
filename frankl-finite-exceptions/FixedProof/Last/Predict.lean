module

public import FixedProof.Last.Proj

@[expose] public section

/-! Lemma 30, step (6): from the bases to the set of rank `K`, and to the projection. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {r n t u d m K : ℕ} {F : Finset (Finset (Fin n))}

/-- `T_{L₁}` is `T_L` clipped to `[-b L₁, L₁]` -/
theorem clip_diff (hF : Sized d F) (hs : Shifted F) (hd : d + m ≤ n) (h0 : 0 < d) (hr : 3 ≤ r) {L L₁ : ℕ} (h1 : 1 ≤ L₁) (hL : L₁ ≤ L)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) :
    ((cutoff r m d K L F σ : ℝ) - cutoff r m d K L₁ F σ) ^ 2 * L₁ ^ 2 ≤ |(cutoff r m d K L F σ : ℝ)| ^ 4 := by
  obtain ⟨x, hx⟩ : ∃ x, x = cutoff r m d K L F σ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = cutoff r m d K L₁ F σ := ⟨_, rfl⟩
  have y1 := cutoff_ge (r := r) (m := m) (d := d) (K := K) (F := F) L₁ σ
  have y2 := cutoff_le (r := r) (m := m) (d := d) (K := K) (F := F) L₁ σ
  have b1 : ((r - 1 : ℕ) : ℤ) * L₁ ≤ (r - 1 : ℕ) * L := by gcongr
  have b2 : (L₁ : ℤ) ≤ (r - 1 : ℕ) * L₁ := le_mul_of_one_le_left (by omega) (by omega)
  have key : ∀ j : ℤ, -((r - 1 : ℕ) * L₁ : ℤ) < j → j ≤ L₁ → (j ≤ x ↔ j ≤ y) := fun j j1 j2 => by
    rw [hx, hy, le_cutoff hF hs hd h0 hσ (by linarith) (by omega), le_cutoff hF hs hd h0 hσ j1 j2]
  rw [← hx, ← hy]; rw [← hy] at y1 y2
  generalize ((r - 1 : ℕ) : ℤ) * L₁ = b at *
  have main : |x - y| * L₁ ≤ |x| ^ 2 := by
    rcases lt_or_ge (L₁ : ℤ) x with h | h
    · have : y = L₁ := le_antisymm y2 ((key L₁ (by omega) le_rfl).mp h.le)
      rw [this, abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; nlinarith
    rcases le_or_gt x (-b) with h' | h'
    · have : y = -b := by
        by_contra hne
        have := (key y (by omega) y2).mpr le_rfl
        omega
      rw [this, abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; nlinarith
    · have a1 := (key x h' h).mp le_rfl
      have : x = y := by
        refine le_antisymm a1 ?_
        exact (key y (by omega) y2).mpr le_rfl
      rw [this]; simp; positivity
  have m2 : |(x : ℝ) - y| * L₁ ≤ |(x : ℝ)| ^ 2 := by exact_mod_cast main
  calc _ = (|(x : ℝ) - y| * L₁) ^ 2 := by rw [mul_pow, sq_abs]
    _ ≤ (|(x : ℝ)| ^ 2) ^ 2 := by gcongr
    _ = _ := by ring

theorem avg_add_sq (f g : Equiv.Perm (Fin n) → ℝ) :
    avg n m (fun σ => (f σ + g σ) ^ 2) ≤ 2 * avg n m (fun σ => f σ ^ 2) + 2 * avg n m fun σ => g σ ^ 2 := by
  rw [← avg_mul, ← avg_mul, ← avg_add]; exact avg_mono fun σ _ => by nlinarith [sq_nonneg (f σ - g σ)]

set_option maxHeartbeats 1000000 in
/-- from affine functions of the bases to a centred linear function of `σ A` -/
theorem transfer (hm : 1 < m) (hn : 1 < n - m) {A V : Finset (Fin n)} (hV : V ⊆ A \ inside n m) {T T₁ : Equiv.Perm (Fin n) → ℝ}
    {ε C Q ρ a : ℝ} {c c' : Fin n → ℝ} (hQ : 0 ≤ Q) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (H1 : avg n m (fun σ => (T₁ σ - (a + lin c (σ • (A ∩ inside n m)) + lin c' (σ • V))) ^ 2) ≤ ε * Q)
    (H2 : avg n m T₁ ^ 2 ≤ ε * Q) (H3 : avg n m (fun σ => (T σ - T₁ σ) ^ 2) ≤ ε * Q) (H4 : avg n m (fun σ => T σ ^ 2) ≤ C * Q)
    (H5 : ρ ≤ vfac (n - m) V.card) (H6 : vfac (n - m) ((A \ inside n m) \ V).card ≤ ε * ρ) (H7 : 0 ≤ vfac m (A ∩ inside n m).card) :
    ∃ e : Fin n → ℝ, Centred m e ∧ avg n m (fun σ => (T σ - lin e (σ • A)) ^ 2) ≤ ε * (24 * C + 108) * Q := by
  have hmn : m ≤ n := by omega
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have n0 : ((n - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - m ≠ 0)
  have hJ : A \ inside n m ⊆ (inside n m)ᶜ := fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2
  have cI := card_inside (n := n) hmn
  have cJ := card_out (n := n) hmn
  -- centre the two vectors
  obtain ⟨s, hs⟩ : ∃ s, s = (∑ y ∈ inside n m, c y) / m := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = (∑ y ∈ (inside n m)ᶜ, c' y) / (n - m : ℕ) := ⟨_, rfl⟩
  let e : Fin n → ℝ := fun x => if x ∈ inside n m then c x - s else c' x - s'
  have ei : ∀ x ∈ inside n m, e x = c x - s := fun x hx => ite_eq_left hx
  have eo : ∀ x ∈ (inside n m)ᶜ, e x = c' x - s' := fun x hx => ite_eq_right (mem_compl.mp hx)
  have ce : Centred m e := by
    constructor <;> unfold lin
    · rw [sum_congr rfl ei, sum_sub_distrib, sum_const, cI, nsmul_eq_mul, hs, mul_div_cancel₀ _ m0, sub_self]
    · rw [sum_congr rfl eo, sum_sub_distrib, sum_const, cJ, nsmul_eq_mul, hs', mul_div_cancel₀ _ n0, sub_self]
  refine ⟨e, ce, ?_⟩
  set U := A ∩ inside n m
  set W := (A \ inside n m) \ V
  have hU : U ⊆ inside n m := inter_subset_right
  have hVJ : V ⊆ (inside n m)ᶜ := hV.trans hJ
  have hWJ : W ⊆ (inside n m)ᶜ := sdiff_subset.trans hJ
  obtain ⟨a', ha'⟩ : ∃ a', a' = a + U.card * s + V.card * s' := ⟨_, rfl⟩
  have re : ∀ σ ∈ sides n m, a + lin c (σ • U) + lin c' (σ • V) = a' + lin e (σ • U) + lin e (σ • V) := fun σ hσ => by
    have e1 : lin e (σ • U) = lin c (σ • U) - U.card * s := by
      rw [lin_smul, lin_smul, sum_congr rfl fun x hx => ei _ ((side_apply (Or.inl rfl) hσ).mpr (hU hx)), sum_sub_distrib, sum_const, nsmul_eq_mul]
    have e2 : lin e (σ • V) = lin c' (σ • V) - V.card * s' := by
      rw [lin_smul, lin_smul, sum_congr rfl fun x hx => eo _ ((side_apply (Or.inr rfl) hσ).mpr (hVJ hx)), sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [e1, e2, ha']; ring
  let R : Equiv.Perm (Fin n) → ℝ := fun σ => T₁ σ - (a' + lin e (σ • U) + lin e (σ • V))
  have hR : avg n m (fun σ => R σ ^ 2) ≤ ε * Q := by
    refine le_trans (le_of_eq (avg_congr fun σ hσ => ?_)) H1
    simp only [R]; rw [re σ hσ]
  have zU := avg_lin (n := n) (Or.inl rfl) hU ce.1
  have zV := avg_lin (n := n) (Or.inr rfl) hVJ ce.2
  have eQ : 0 ≤ ε * Q := mul_nonneg h0 hQ
  have ea : a' ^ 2 ≤ 4 * (ε * Q) := by
    have : a' = avg n m T₁ - avg n m R := by
      simp only [R]; rw [avg_sub, avg_add, avg_add, avg_const, zU, zV]; ring
    have h := (avg_sq_le (m := m) R).trans hR
    rw [this]; nlinarith [sq_nonneg (avg n m T₁ + avg n m R)]
  have hT₁ : avg n m (fun σ => T₁ σ ^ 2) ≤ 2 * (C * Q) + 2 * (ε * Q) := by
    have h := avg_add_sq (m := m) T fun σ => T₁ σ - T σ
    have h' : avg n m (fun σ => (T₁ σ - T σ) ^ 2) = avg n m fun σ => (T σ - T₁ σ) ^ 2 := avg_congr fun σ _ => by ring
    rw [h'] at h; simp only [add_sub_cancel] at h; linarith
  have varV := cov_side' (n := n) (Or.inr rfl) hVJ (by rw [cJ]; exact hn) (c := e) ce.2
  have varU := cov_side' (n := n) (Or.inl rfl) hU (by rw [cI]; exact hm) (c := e) ce.1
  have varW := cov_side' (n := n) (Or.inr rfl) hWJ (by rw [cJ]; exact hn) (c := e) ce.2
  have crs := cross_side (n := n) hU hVJ (c := e) ce.2
  rw [cJ] at varV varW; rw [cI] at varU
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ z ∈ (inside n m)ᶜ, e z * e z := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  rw [← hX] at varV varW
  have Y0 : 0 ≤ ∑ z ∈ inside n m, e z * e z := sum_nonneg fun _ _ => mul_self_nonneg _
  have big : ρ * X ≤ (6 * C + 21) * Q := by
    have h1' : avg n m (fun σ => (lin e (σ • U) + lin e (σ • V)) ^ 2) = avg n m (fun σ => lin e (σ • U) * lin e (σ • U)) +
        2 * avg n m (fun σ => lin e (σ • U) * lin e (σ • V)) + avg n m fun σ => lin e (σ • V) * lin e (σ • V) := by
      rw [← avg_mul, ← avg_add, ← avg_add]; exact avg_congr fun σ _ => by ring
    have h2' : avg n m (fun σ => (lin e (σ • U) + lin e (σ • V)) ^ 2) ≤ 3 * avg n m (fun σ => T₁ σ ^ 2) + 3 * avg n m (fun σ => R σ ^ 2) + 3 * a' ^ 2 := by
      rw [← avg_mul, ← avg_mul, ← avg_const (n := n) (m := m) (3 * a' ^ 2), ← avg_add, ← avg_add]
      refine avg_mono fun σ _ => ?_
      have : lin e (σ • U) + lin e (σ • V) = T₁ σ - R σ - a' := by simp only [R]; ring
      rw [this]; nlinarith [sq_nonneg (T₁ σ + R σ), sq_nonneg (T₁ σ + a'), sq_nonneg (R σ - a')]
    rw [h1', crs, varU, varV] at h2'
    have h3' : ρ * X ≤ vfac (n - m) V.card * X := by gcongr
    have h4' : 0 ≤ vfac m U.card * ∑ z ∈ inside n m, e z * e z := mul_nonneg H7 Y0
    have h5' : ε * Q ≤ Q := mul_le_of_le_one_left hQ h1
    rw [add_mul]; linarith only [h2', h3', h4', h5', hT₁, hR, ea]
  have hW : avg n m (fun σ => lin e (σ • W) ^ 2) ≤ ε * ((6 * C + 21) * Q) := by
    rw [avg_congr fun σ _ => sq (lin e (σ • W)), varW]
    calc _ ≤ ε * ρ * X := by gcongr
      _ = ε * (ρ * X) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ 4 * avg n m (fun σ => (T σ - T₁ σ) ^ 2) + 4 * avg n m (fun σ => R σ ^ 2) + 4 * a' ^ 2 + 4 * avg n m (fun σ => lin e (σ • W) ^ 2) := by
        rw [← avg_mul, ← avg_mul, ← avg_mul, ← avg_const (n := n) (m := m) (4 * a' ^ 2), ← avg_add, ← avg_add, ← avg_add]
        refine avg_mono fun σ _ => ?_
        have s1 : lin e (σ • A) = lin e (σ • U) + (lin e (σ • V) + lin e (σ • W)) := by
          rw [lin_split (m := m) e σ A]; congr 1
          simp only [lin_smul]; rw [add_comm]; exact (sum_sdiff hV).symm
        have : T σ - lin e (σ • A) = (T σ - T₁ σ) + R σ + a' - lin e (σ • W) := by rw [s1]; simp only [R]; ring
        rw [this]
        generalize T σ - T₁ σ = p; generalize R σ = q; generalize lin e (σ • W) = w
        nlinarith [sq_nonneg (p - q), sq_nonneg (p - a'), sq_nonneg (p + w), sq_nonneg (q - a'), sq_nonneg (q + w), sq_nonneg (a' + w)]
    _ ≤ 4 * (ε * Q) + 4 * (ε * Q) + 4 * (4 * (ε * Q)) + 4 * (ε * ((6 * C + 21) * Q)) := by gcongr
    _ = _ := by ring

/-- the properties of the projection -/
theorem proj_bounds (hm : 1 < m) (hn : 1 < n - m) {A : Finset (Fin n)} {T : Equiv.Perm (Fin n) → ℝ} {ε θ C Q ρ w : ℝ} (hQ : 0 ≤ Q)
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hρ : 0 < ρ) (v1 : ρ ≤ vfac m (A ∩ inside n m).card) (v2 : ρ ≤ vfac (n - m) (A \ inside n m).card)
    (w1 : |vfac m (A ∩ inside n m).card - w| ≤ θ) (w2 : |vfac (n - m) (A \ inside n m).card - w| ≤ θ)
    (H4 : avg n m (fun σ => T σ ^ 2) ≤ C * Q) (H : avg n m (fun σ => (T σ - lin (proj m T A) (σ • A)) ^ 2) ≤ ε * Q) :
    normSq (proj m T A) ≤ (2 * C + 2) / ρ * Q ∧ avg n m T ^ 2 ≤ ε * Q ∧
      |avg n m (fun σ => T σ ^ 2) - w * normSq (proj m T A)| ≤ √(ε * (6 * C + 4)) * Q + θ * normSq (proj m T A) := by
  have cp : Centred m (proj m T A) := proj_centred (by omega) (by omega)
  set p := proj m T A
  have hC : 0 ≤ C * Q := (avg_nonneg fun _ _ => sq_nonneg _).trans H4
  have eQ : ε * Q ≤ Q := mul_le_of_le_one_left hQ h1
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ z ∈ inside n m, p z * p z := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ z ∈ (inside n m)ᶜ, p z * p z := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have Y0 : 0 ≤ Y := by rw [hY]; exact sum_nonneg fun _ _ => mul_self_nonneg _
  have nz : normSq p = X + Y := by unfold normSq; rw [split_sides (m := m), hX, hY]; simp only [sq]
  have var := cov_all hm hn A p cp
  rw [← hX, ← hY] at var
  have var' : avg n m (fun σ => lin p (σ • A) ^ 2) = vfac m (A ∩ inside n m).card * X + vfac (n - m) (A \ inside n m).card * Y := by
    rw [← var]; exact avg_congr fun σ _ => sq _
  have Z1 : avg n m (fun σ => lin p (σ • A) ^ 2) ≤ (2 * C + 2) * Q := by
    have h := avg_add_sq (m := m) T fun σ => lin p (σ • A) - T σ
    have h' : avg n m (fun σ => (lin p (σ • A) - T σ) ^ 2) = avg n m fun σ => (T σ - lin p (σ • A)) ^ 2 := avg_congr fun σ _ => by ring
    rw [h'] at h; simp only [add_sub_cancel] at h; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [nz, div_mul_eq_mul_div, le_div_iff₀ hρ]
    refine le_trans ?_ Z1
    rw [var']
    have := mul_le_mul_of_nonneg_right v1 X0; have := mul_le_mul_of_nonneg_right v2 Y0; linarith
  · have z : avg n m (fun σ => lin p (σ • A)) = 0 := by
      rw [avg_congr fun σ _ => lin_split (m := m) p σ A, avg_add, avg_lin (Or.inl rfl) inter_subset_right cp.1,
        avg_lin (Or.inr rfl) (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2) cp.2, add_zero]
    have : avg n m T = avg n m fun σ => T σ - lin p (σ • A) := by rw [avg_sub, z, sub_zero]
    rw [this]; exact (avg_sq_le _).trans H
  · have e1 : avg n m (fun σ => T σ ^ 2) - avg n m (fun σ => lin p (σ • A) ^ 2) = avg n m fun σ => (T σ - lin p (σ • A)) * (T σ + lin p (σ • A)) := by
      rw [← avg_sub]; exact avg_congr fun σ _ => by ring
    have e2 := avg_mul_sq_le (m := m) (fun σ => T σ - lin p (σ • A)) fun σ => T σ + lin p (σ • A)
    have e3 := avg_add_sq (m := m) T fun σ => lin p (σ • A)
    have e4 : |avg n m (fun σ => T σ ^ 2) - avg n m (fun σ => lin p (σ • A) ^ 2)| ≤ √(ε * (6 * C + 4)) * Q := by
      rw [e1, ← Real.sqrt_sq hQ, ← Real.sqrt_mul' _ (sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt (e2.trans ?_)
      have : avg n m (fun σ => (T σ + lin p (σ • A)) ^ 2) ≤ (6 * C + 4) * Q := by linarith
      calc _ ≤ (ε * Q) * ((6 * C + 4) * Q) := mul_le_mul H this (avg_nonneg fun _ _ => sq_nonneg _) (mul_nonneg h0 hQ)
        _ = _ := by ring
    have e5 : |avg n m (fun σ => lin p (σ • A) ^ 2) - w * normSq p| ≤ θ * normSq p := by
      rw [var', nz, show vfac m (A ∩ inside n m).card * X + vfac (n - m) (A \ inside n m).card * Y - w * (X + Y) =
        (vfac m (A ∩ inside n m).card - w) * X + (vfac (n - m) (A \ inside n m).card - w) * Y by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg X0, abs_of_nonneg Y0, mul_add]; gcongr
    calc _ ≤ _ := abs_sub_le _ (avg n m fun σ => lin p (σ • A) ^ 2) _
      _ ≤ _ := add_le_add e4 e5

end Last
