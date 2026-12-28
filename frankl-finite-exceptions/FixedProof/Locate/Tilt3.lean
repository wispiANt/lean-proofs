module

public import FixedProof.Locate.Tilt2
public import FixedProof.Locate.Shift3
public import FixedProof.Locate.Master

@[expose] public section

/-!
# Row means in a tilted design
-/

open Finset LastTools
open scoped BigOperators

namespace Locate

variable {r n d h g : ℕ} [NeZero r]

lemma rep_inter_row (L : Layout r n d h g) (i : Fin r) (ω : Fin L.k → Fin r) : L.rep ∩ row (L.S i) L.pk ω = L.rep ∩ L.S i := by
  ext x; simp only [mem_inter, row, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨hx, h | ⟨p, rfl⟩⟩
    · exact ⟨hx, h⟩
    · exact absurd hx (L.pk_rep _)
  · rintro ⟨hx, h⟩; exact ⟨hx, Or.inl h⟩

lemma rep_sdiff_row (L : Layout r n d h g) (i : Fin r) (ω : Fin L.k → Fin r) : L.rep \ row (L.S i) L.pk ω = L.rep \ L.S i := by
  ext x; simp only [mem_sdiff, row, mem_union, mem_image, mem_univ, true_and, not_or, not_exists]
  constructor
  · rintro ⟨hx, h, -⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, h, fun p e => L.pk_rep _ (e ▸ hx)⟩

lemma hol_disj_row (L : Layout r n d h g) (i : Fin r) (ω : Fin L.k → Fin r) : Disjoint L.hol (row (L.S i) L.pk ω) := by
  rw [disjoint_left]; intro x hx hx'
  simp only [row, mem_union, mem_image, mem_univ, true_and] at hx'
  rcases hx' with h | ⟨p, rfl⟩
  · exact L.hol_S i x hx h
  · exact L.pk_hol _ hx

/-- the tilt vector of row `i` -/
noncomputable def vrow (L : Layout r n d h g) (f w : Fin n → ℝ) (i : Fin r) : Fin n → ℝ := rowV f w d h (L.rep ∩ L.S i).card (L.rep \ L.S i).card

namespace Wt
variable {f w : Fin n → ℝ} {A z : ℝ}

lemma vrow_sum (W : Wt n h g f w A z) (L : Layout r n d h g) (i : Fin r) : ∑ x, vrow L f w i x = 0 := by
  unfold vrow rowV vS vO
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, W.sw, W.sf]; ring

lemma vrow_sq (W : Wt n h g f w A z) (L : Layout r n d h g) {b p₀ : ℝ} (hb : b ^ 2 = A * z ^ 2) (hp : 0 < p₀)
    (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀) (i : Fin r) : ∑ x, vrow L f w i x ^ 2 ≤ 9 * b ^ 2 / p₀ ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have d0 : (0 : ℝ) < d := by have := mul_le_mul_of_nonneg_right lo n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; nlinarith
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := by have := mul_le_mul_of_nonneg_right hi n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; nlinarith
    exact_mod_cast this
  have nd : ((n - d : ℕ) : ℝ) = n - d := by push_cast [dn]; ring
  have nd0 : (0 : ℝ) < n - d := by have := mul_le_mul_of_nonneg_right hi n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; nlinarith
  have j1 : ((L.rep ∩ L.S i).card : ℝ) ≤ g := by
    have := card_le_card (inter_subset_left : L.rep ∩ L.S i ⊆ L.rep); rw [L.rep_card] at this; exact_mod_cast this
  have j2 : ((L.rep \ L.S i).card : ℝ) ≤ g := by
    have := card_le_card (sdiff_subset : L.rep \ L.S i ⊆ L.rep); rw [L.rep_card] at this; exact_mod_cast this
  have r1 : (n : ℝ) / d ≤ 1 / p₀ := by rw [div_le_div_iff₀ d0 hp]; have := mul_le_mul_of_nonneg_right lo n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; linarith
  have r2 : (n : ℝ) / (n - d) ≤ 1 / p₀ := by
    rw [div_le_div_iff₀ nd0 hp]; have := mul_le_mul_of_nonneg_right hi n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; nlinarith
  have Vf : ((h : ℝ) / n) ^ 2 * ∑ x, (f x - 1) ^ 2 ≤ b ^ 2 := hb ▸ W.Vf
  have Vw : ((g : ℝ) / n) ^ 2 * ∑ x, (w x - 1) ^ 2 ≤ b ^ 2 := hb ▸ W.Vw
  have sf0 : 0 ≤ ∑ x, (f x - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have sw0 : 0 ≤ ∑ x, (w x - 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ (k m : ℝ) (D : ℝ), 0 ≤ k → k ≤ m → 0 < D → (n : ℝ) / D ≤ 1 / p₀ → ∀ V : ℝ, 0 ≤ V → (m / n) ^ 2 * V ≤ b ^ 2 → (k / D) ^ 2 * V ≤ b ^ 2 / p₀ ^ 2 := by
    intro k m D k0 km D0 hD V V0 hV
    have : k / D = (k / n) * (n / D) := by field_simp
    rw [this, mul_pow]
    have h1 : (k / n) ^ 2 ≤ (m / n) ^ 2 := by gcongr
    have h2 : ((n : ℝ) / D) ^ 2 ≤ (1 / p₀) ^ 2 := by gcongr
    calc (k / n) ^ 2 * (n / D) ^ 2 * V ≤ (m / n) ^ 2 * (1 / p₀) ^ 2 * V := by gcongr
      _ = (m / n) ^ 2 * V * (1 / p₀) ^ 2 := by ring
      _ ≤ b ^ 2 * (1 / p₀) ^ 2 := by gcongr
      _ = _ := by ring
  have a1 := key _ _ _ (Nat.cast_nonneg _) j1 d0 r1 _ sw0 Vw
  have a2 := key (h : ℝ) h _ (Nat.cast_nonneg _) le_rfl nd0 r2 _ sf0 Vf
  have a3 := key _ _ _ (Nat.cast_nonneg _) j2 nd0 r2 _ sw0 Vw
  unfold vrow rowV vS vO
  rw [nd]
  calc _ ≤ ∑ x, (3 * ((((L.rep ∩ L.S i).card : ℝ) / d) ^ 2 * (w x - 1) ^ 2) + 3 * (((h : ℝ) / (n - d)) ^ 2 * (f x - 1) ^ 2) +
        3 * ((((L.rep \ L.S i).card : ℝ) / (n - d)) ^ 2 * (w x - 1) ^ 2)) := sum_le_sum fun x _ => by
        nlinarith [sq_nonneg (((L.rep ∩ L.S i).card : ℝ) / d * (w x - 1) + (h : ℝ) / (n - d) * (f x - 1)),
          sq_nonneg (((L.rep ∩ L.S i).card : ℝ) / d * (w x - 1) + ((L.rep \ L.S i).card : ℝ) / (n - d) * (w x - 1)),
          sq_nonneg ((h : ℝ) / (n - d) * (f x - 1) - ((L.rep \ L.S i).card : ℝ) / (n - d) * (w x - 1))]
    _ = 3 * ((((L.rep ∩ L.S i).card : ℝ) / d) ^ 2 * ∑ x, (w x - 1) ^ 2) + 3 * (((h : ℝ) / (n - d)) ^ 2 * ∑ x, (f x - 1) ^ 2) +
        3 * ((((L.rep \ L.S i).card : ℝ) / (n - d)) ^ 2 * ∑ x, (w x - 1) ^ 2) := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    _ ≤ _ := by
      have : 9 * b ^ 2 / p₀ ^ 2 = 3 * (b ^ 2 / p₀ ^ 2) + 3 * (b ^ 2 / p₀ ^ 2) + 3 * (b ^ 2 / p₀ ^ 2) := by ring
      rw [this]; gcongr

/-- `|E[G c(X)]| ≤ 3 b / p₀ √(E G)` -/
lemma lin_term (W : Wt n h g f w A z) (L : Layout r n d h g) {b p₀ : ℝ} (hb : b ^ 2 = A * z ^ 2) (b0 : 0 ≤ b) (hp : 0 < p₀)
    (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀) (i : Fin r) {G : Finset (Fin n) → ℝ} (h0 : ∀ X, 0 ≤ G X) (h1 : ∀ X, G X ≤ 1) :
    |E d (fun X => G X * Last.lin (vrow L f w i) X)| ≤ 3 * b / p₀ * √(E d G) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := by have := mul_le_mul_of_nonneg_right hi n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; nlinarith
    exact_mod_cast this
  have n2 : 2 ≤ n := by
    by_contra hc
    have : n ≤ 1 := by omega
    have dn' : d ≤ 1 := dn.trans this
    interval_cases n <;> interval_cases d <;> norm_num at lo hi <;> linarith
  have cs := E_cs (d := d) G (Last.lin (vrow L f w i))
  rw [E_lin_sq dn (W.vrow_sum L i)] at cs
  have g2 : E d (fun X => G X ^ 2) ≤ E d G := E_mono fun X _ => by nlinarith [h0 X, h1 X]
  have v1 := vf_le_one dn n2
  have v0 : 0 ≤ vf n d := by unfold vf; have : (d : ℝ) ≤ n := by exact_mod_cast dn
                             have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
                             positivity
  have s2 := W.vrow_sq L hb hp lo hi i
  have s0 : 0 ≤ ∑ x, vrow L f w i x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e0 : 0 ≤ E d G := E_nonneg fun X _ => h0 X
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt e0]
  calc _ ≤ E d (fun X => G X ^ 2) * (vf n d * ∑ x, vrow L f w i x ^ 2) := cs
    _ ≤ E d G * (1 * (9 * b ^ 2 / p₀ ^ 2)) := by gcongr
    _ = _ := by field_simp; ring

/-- row means of a function between `0` and `1`, both directions -/
theorem rmean_tilt (W : Wt n h g f w A z) (L : Layout r n d h g) {p₀ : ℝ} (hp : 0 < p₀) (lo : p₀ ≤ (d : ℝ) / n) (hi : (d : ℝ) / n ≤ 1 - p₀)
    (hs : 384 * (A * z ^ 2) ≤ p₀) {G : Finset (Fin n) → ℝ} (h0 : ∀ X, 0 ≤ G X) (h01 : ∀ X, G X ≤ 1) :
    |𝔼 σ, tw L.hol L.rep f w σ * rmean L G σ - (𝔼 σ, tw L.hol L.rep f w σ) * (E d G + 𝔼 i, E d (fun X => G X * Last.lin (vrow L f w i) X))| ≤
      (𝔼 σ, tw L.hol L.rep f w σ) * (250 * (A / p₀) * z ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast W.n0
  have dn : d ≤ n := by
    have : (d : ℝ) ≤ n := by have := mul_le_mul_of_nonneg_right hi n0.le; rw [div_mul_cancel₀ _ n0.ne'] at this; nlinarith
    exact_mod_cast this
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 𝔼 σ, tw L.hol L.rep f w σ := ⟨_, rfl⟩
  rw [← hZ]
  have Z0 : 0 ≤ Z := by rw [hZ]; exact ex_nonneg (tw_nonneg W.f0 W.w0)
  have one : ∀ (i : Fin r) (ω : Fin L.k → Fin r) (G' : Finset (Fin n) → ℝ), (∀ X, 0 ≤ G' X) → (∀ X, G' X ≤ 1) →
      𝔼 σ, tw L.hol L.rep f w σ * G' (lab L i σ ω) ≤ Z * (E d G' + E d (fun X => G' X * Last.lin (vrow L f w i) X) + 250 * (A / p₀) * z ^ 2) := by
    intro i ω G' g0 g1
    have := W.row_tilt (H := L.hol) (P := L.rep) (D := row (L.S i) L.pk ω) L.hol_rep (hol_disj_row L i ω) L.hol_card L.rep_card (card_row L i ω)
      hp lo hi hs g0 g1
    rw [rep_inter_row, rep_sdiff_row] at this
    simpa only [lab, vrow, ← hZ] using this
  have up : ∀ i ω, 𝔼 σ, tw L.hol L.rep f w σ * G (lab L i σ ω) ≤ Z * (E d G + E d (fun X => G X * Last.lin (vrow L f w i) X) + 250 * (A / p₀) * z ^ 2) :=
    fun i ω => one i ω G h0 h01
  have dw : ∀ i ω, Z * (E d G + E d (fun X => G X * Last.lin (vrow L f w i) X) - 250 * (A / p₀) * z ^ 2) ≤ 𝔼 σ, tw L.hol L.rep f w σ * G (lab L i σ ω) := by
    intro i ω
    have := one i ω (fun X => 1 - G X) (fun X => by linarith [h01 X]) (fun X => by linarith [h0 X])
    have e1 : 𝔼 σ, tw L.hol L.rep f w σ * (1 - G (lab L i σ ω)) = Z - 𝔼 σ, tw L.hol L.rep f w σ * G (lab L i σ ω) := by
      rw [hZ, ← ex_sub]; exact expect_congr rfl fun σ _ => by ring
    have e2 : E d (fun X => 1 - G X) = 1 - E d G := by rw [E_sub, E_const dn]
    have e3 : E d (fun X => (1 - G X) * Last.lin (vrow L f w i) X) = -E d (fun X => G X * Last.lin (vrow L f w i) X) := by
      have : E d (fun X => (1 - G X) * Last.lin (vrow L f w i) X) = E d (Last.lin (vrow L f w i)) - E d (fun X => G X * Last.lin (vrow L f w i) X) := by
        rw [← E_sub]; exact E_congr fun X _ => by ring
      rw [this, E_lin dn (W.vrow_sum L i), zero_sub]
    rw [e1, e2, e3] at this
    nlinarith
  have rw1 : 𝔼 σ, tw L.hol L.rep f w σ * rmean L G σ = 𝔼 i, 𝔼 ω, 𝔼 σ, tw L.hol L.rep f w σ * G (lab L i σ ω) := by
    unfold rmean
    simp only [← ex_mul]
    rw [expect_comm]; refine expect_congr rfl fun i _ => ?_
    rw [expect_comm]
  rw [rw1, abs_le]
  have T : 𝔼 i : Fin r, E d (fun X => G X * Last.lin (vrow L f w i) X) = 𝔼 i : Fin r, 𝔼 ω : Fin L.k → Fin r, E d (fun X => G X * Last.lin (vrow L f w i) X) := by
    simp only [Fintype.expect_const]
  constructor
  · have := ex_mono (Ω := Fin r) fun i => ex_mono (Ω := Fin L.k → Fin r) fun ω => dw i ω
    simp only [Fintype.expect_const] at this
    have e : 𝔼 i : Fin r, Z * (E d G + E d (fun X => G X * Last.lin (vrow L f w i) X) - 250 * (A / p₀) * z ^ 2) =
        Z * (E d G + 𝔼 i, E d (fun X => G X * Last.lin (vrow L f w i) X)) - Z * (250 * (A / p₀) * z ^ 2) := by
      rw [ex_mul, ex_sub, ex_add, Fintype.expect_const, Fintype.expect_const]; ring
    linarith
  · have := ex_mono (Ω := Fin r) fun i => ex_mono (Ω := Fin L.k → Fin r) fun ω => up i ω
    simp only [Fintype.expect_const] at this
    have e : 𝔼 i : Fin r, Z * (E d G + E d (fun X => G X * Last.lin (vrow L f w i) X) + 250 * (A / p₀) * z ^ 2) =
        Z * (E d G + 𝔼 i, E d (fun X => G X * Last.lin (vrow L f w i) X)) + Z * (250 * (A / p₀) * z ^ 2) := by
      rw [ex_mul, ex_add, ex_add, Fintype.expect_const, Fintype.expect_const]; ring
    linarith

end Wt

end Locate
