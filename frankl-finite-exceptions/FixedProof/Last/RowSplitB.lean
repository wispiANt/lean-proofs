module

public import FixedProof.Last.RowSplit

@[expose] public section

/-! Lemma 30, step (5), continued: the conditional mean given the bases, and the bound. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m r : ℕ}

/-- the permutations of the sides that keep the bases `U`, `V` -/
def stab (n m : ℕ) (U V : Finset (Fin n)) : Subgroup (Equiv.Perm (Fin n)) :=
  sides n m ⊓ (MulAction.stabilizer (Equiv.Perm (Fin n)) U ⊓ MulAction.stabilizer (Equiv.Perm (Fin n)) V)

theorem mem_stab {U V : Finset (Fin n)} {π : Equiv.Perm (Fin n)} : π ∈ stab n m U V ↔ π ∈ sides n m ∧ π • U = U ∧ π • V = V := Iff.rfl

noncomputable instance (U V : Finset (Fin n)) : Fintype (stab n m U V) := Fintype.ofFinite _

/-- the mean over private orders -/
noncomputable def cmean (U V : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ := 𝔼 π : stab n m U V, T (σ * π.1)

theorem cmean_shift {U V : Finset (Fin n)} (T : Equiv.Perm (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) {π : Equiv.Perm (Fin n)}
    (h : π ∈ stab n m U V) : cmean (m := m) U V T (σ * π) = cmean (m := m) U V T σ := by
  unfold cmean
  exact Fintype.expect_equiv (Equiv.mulLeft (⟨π, h⟩ : stab n m U V)) _ _ fun x => by simp [mul_assoc]

/-- the conditional mean is a function of the bases -/
theorem cmean_factor (U V : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) :
    ∃ φ : Finset (Fin n) → Finset (Fin n) → ℝ, ∀ σ ∈ sides n m, cmean (m := m) U V T σ = φ (σ • U) (σ • V) := by
  classical
  refine ⟨fun X Y => if h : ∃ σ ∈ sides n m, σ • U = X ∧ σ • V = Y then cmean (m := m) U V T h.choose else 0, fun σ hσ => ?_⟩
  have h : ∃ σ' ∈ sides n m, σ' • U = σ • U ∧ σ' • V = σ • V := ⟨σ, hσ, rfl, rfl⟩
  dsimp only; rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  set σ' := h.choose
  have : σ⁻¹ * σ' ∈ stab n m U V := mem_stab.mpr ⟨(sides n m).mul_mem ((sides n m).inv_mem hσ) h1,
    by rw [mul_smul, h2, inv_smul_smul], by rw [mul_smul, h3, inv_smul_smul]⟩
  have := cmean_shift T σ this
  rw [mul_inv_cancel_left] at this; exact this.symm

theorem avg_cmean (U V : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) : avg n m (cmean (m := m) U V T) = avg n m T := by
  unfold cmean
  rw [avg_comm]
  have : ∀ π ∈ (univ : Finset (stab n m U V)), avg n m (fun σ => T (σ * π.1)) = avg n m T := fun π _ => avg_mul_right (mem_stab.mp π.2).1 T
  rw [expect_congr rfl this, expect_const univ_nonempty]

/-- the mean of `T` times a function of the bases -/
theorem avg_mul_bases (U V : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) (ψ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    avg n m (fun σ => T σ * ψ (σ • U) (σ • V)) = avg n m fun σ => cmean (m := m) U V T σ * ψ (σ • U) (σ • V) := by
  rw [← avg_cmean U V fun σ => T σ * ψ (σ • U) (σ • V)]
  refine avg_congr fun σ _ => ?_
  unfold cmean; rw [expect_mul]
  exact expect_congr rfl fun π _ => by dsimp only; rw [mul_smul, mul_smul, (mem_stab.mp π.2).2.1, (mem_stab.mp π.2).2.2]

/-- `E (Σ T_i)² = r E T² + Σ_{i ≠ j} E τ(U_i, V_i) τ(U_j, V_j)` -/
theorem rows_sq (U V : Finset (Fin n)) (T : Equiv.Perm (Fin n) → ℝ) {g : Fin r → Equiv.Perm (Fin n)}
    (hg : ∀ i, g i ∈ sides n m) :
    𝔼 ω : Fin r → stab n m U V, avg n m (fun σ => (∑ i, T (σ * (g i * (ω i).1))) ^ 2) =
      r * avg n m (fun σ => T σ ^ 2) + ∑ i, ∑ j ∈ univ.erase i, avg n m fun σ => cmean (m := m) U V T (σ * g i) * cmean (m := m) U V T (σ * g j) := by
  have e1 : ∀ i j, 𝔼 ω : Fin r → stab n m U V, avg n m (fun σ => T (σ * (g i * (ω i).1)) * T (σ * (g j * (ω j).1))) =
      if i = j then avg n m (fun σ => T σ ^ 2) else avg n m fun σ => cmean (m := m) U V T (σ * g i) * cmean (m := m) U V T (σ * g j) := fun i j => by
    split
    · next h =>
      subst h
      rw [← expect_const (univ_nonempty : (univ : Finset (Fin r → stab n m U V)).Nonempty) (avg n m fun σ => T σ ^ 2)]
      refine expect_congr rfl fun ω _ => ?_
      rw [← avg_mul_right ((sides n m).mul_mem (hg i) (mem_stab.mp (ω i).2).1) fun σ => T σ ^ 2]
      exact avg_congr fun σ _ => (sq _).symm
    · next h =>
      rw [← avg_comm]
      refine avg_congr fun σ _ => ?_
      have := expect_pi_mul h (fun π : stab n m U V => T (σ * (g i * π.1))) (fun π => T (σ * (g j * π.1)))
      rw [this]; simp only [cmean, mul_assoc]
  have e2 : ∀ ω : Fin r → stab n m U V, avg n m (fun σ => (∑ i, T (σ * (g i * (ω i).1))) ^ 2) =
      ∑ i, ∑ j, avg n m fun σ => T (σ * (g i * (ω i).1)) * T (σ * (g j * (ω j).1)) := fun ω => by
    simp only [sq, sum_mul_sum, avg_sum]
  rw [expect_congr rfl fun ω _ => e2 ω, expect_sum_comm]
  have e3 : ∀ i, 𝔼 ω : Fin r → stab n m U V, ∑ j, avg n m (fun σ => T (σ * (g i * (ω i).1)) * T (σ * (g j * (ω j).1))) =
      avg n m (fun σ => T σ ^ 2) + ∑ j ∈ univ.erase i, avg n m fun σ => cmean (m := m) U V T (σ * g i) * cmean (m := m) U V T (σ * g j) := fun i => by
    rw [expect_sum_comm, ← add_sum_erase _ _ (mem_univ i), e1, ite_eq_left rfl]
    congr 1
    exact sum_congr rfl fun j hj => by rw [e1, ite_eq_right (ne_of_mem_erase hj).symm]
  rw [sum_congr rfl fun i _ => e3 i, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

open Lev in
theorem DD_val {I J : Finset (Fin n)} {A A' : ℕ} (φ : Finset (Fin n) → Finset (Fin n) → ℝ) (X : powersetCard A I) (Y : powersetCard A' J) :
    DD I J A A' (fun X Y => φ X.1 Y.1) X Y = 𝔼 X' ∈ powersetCard A (I \ X.1), 𝔼 Y' ∈ powersetCard A' (J \ Y.1), φ X' Y' := by
  have h2 : ∀ X : powersetCard A I, l2 (D J A' A') (fun X Y => φ X.1 Y.1) X Y = 𝔼 Y' ∈ powersetCard A' (J \ Y.1), φ X.1 Y' := fun X =>
    congrArg (fun z : E J A' => z Y) (D_res (A := A') (B := A') (I := J) (φ X.1))
  have h1 := congrArg (fun z : E I A => z X) (D_res (A := A) (B := A) (I := I) fun X' => 𝔼 Y' ∈ powersetCard A' (J \ Y.1), φ X' Y')
  rw [DD_apply]
  refine Eq.trans ?_ h1
  change D I A A (WithLp.toLp 2 fun X => l2 (D J A' A') (fun X Y => φ X.1 Y.1) X Y) X = _
  exact congrArg (fun z : E I A => D I A A z X) (congrArg (WithLp.toLp 2) (funext h2))

open Lev in
/-- the distance of `T` from the affine functions of the bases -/
theorem rows_form (hr : 3 ≤ r) {I J : Finset (Fin n)} (hI : I = inside n m) (hJ : J = (inside n m)ᶜ) {U V : Finset (Fin n)}
    (hU : U ⊆ I) (hV : V ⊆ J) (hU2 : U.card + U.card ≤ I.card) (hV2 : V.card + V.card ≤ J.card)
    (hc : ∀ j, cf I.card U.card U.card j ≤ (1 / ((r - 1 : ℕ) : ℝ)) ^ j) (hc' : ∀ j, cf J.card V.card V.card j ≤ (1 / ((r - 1 : ℕ) : ℝ)) ^ j)
    (T : Equiv.Perm (Fin n) → ℝ) {g : Fin r → Equiv.Perm (Fin n)} (hg : ∀ i, g i ∈ sides n m)
    (hgU : ∀ i j, i ≠ j → Disjoint (g i • U) (g j • U)) (hgV : ∀ i j, i ≠ j → Disjoint (g i • V) (g j • V)) :
    ∃ (a : ℝ) (c c' : Fin n → ℝ), avg n m (fun σ => (T σ - (a + lin c (σ • U) + lin c' (σ • V))) ^ 2) ≤
      2 / r * 𝔼 ω : Fin r → stab n m U V, avg n m fun σ => (∑ i, T (σ * (g i * (ω i).1))) ^ 2 := by
  obtain ⟨φ, hφ⟩ := cmean_factor (m := m) U V T
  have b2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - 1)
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ((r - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hb] at b2 hc hc'
  obtain ⟨G, R, ⟨a, c, c', hG⟩, hFG, hR⟩ := form_ge (b := b) (by linarith) hU2 hV2 hc hc' (fun X Y => φ X.1 Y.1)
  refine ⟨a, c, c', ?_⟩
  -- means over pairs of bases are normalised sums
  have nI : (0 : ℝ) < (powersetCard U.card I).card := by
    exact_mod_cast card_pos.mpr ⟨U, mem_powersetCard.mpr ⟨hU, rfl⟩⟩
  have nJ : (0 : ℝ) < (powersetCard V.card J).card := by
    exact_mod_cast card_pos.mpr ⟨V, mem_powersetCard.mpr ⟨hV, rfl⟩⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (powersetCard U.card I).card * (powersetCard V.card J).card := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have norm : ∀ ψ : Finset (Fin n) → Finset (Fin n) → ℝ, avg n m (fun σ => ψ (σ • U) (σ • V)) =
      (∑ X : powersetCard U.card I, ∑ Y : powersetCard V.card J, ψ X.1 Y.1) / Z := fun ψ => by
    rw [avg_pair hI hJ hU hV, expect_eq_sum_div_card, sum_congr rfl fun X _ => expect_eq_sum_div_card _ _, ← sum_div, div_div, hZ, mul_comm (((powersetCard V.card J).card : ℕ) : ℝ)]
    rw [← sum_coe_sort (powersetCard U.card I) fun X => ∑ Y ∈ powersetCard V.card J, ψ X Y]
    congr 1; exact sum_congr rfl fun X _ => (sum_coe_sort (powersetCard V.card J) fun Y => ψ X.1 Y).symm
  set Φ : Fn I J U.card V.card := fun X Y => φ X.1 Y.1
  -- the cross terms
  have cross : ∀ i, ∀ j ∈ univ.erase i, avg n m (fun σ => cmean (m := m) U V T (σ * g i) * cmean (m := m) U V T (σ * g j)) =
      bil Φ (DD I J U.card V.card Φ) / Z := fun i j hj => by
    have hij := (ne_of_mem_erase hj).symm
    have gI : ∀ i, g i • U ⊆ I := fun i => by rw [← smul_side (Or.inl hI) (hg i)]; exact smul_finset_subset_smul_finset hU
    have gJ : ∀ i, g i • V ⊆ J := fun i => by rw [← smul_side (Or.inr hJ) (hg i)]; exact smul_finset_subset_smul_finset hV
    have e1 := avg_bases hI hJ (gI i) (A' := g j • U) (subset_sdiff.mpr ⟨gI j, (hgU i j hij).symm⟩) (gJ i) (B' := g j • V)
      (subset_sdiff.mpr ⟨gJ j, (hgV i j hij).symm⟩) fun X Y X' Y' => φ X Y * φ X' Y'
    rw [card_smul', card_smul'] at e1
    have e2 : avg n m (fun σ => cmean (m := m) U V T (σ * g i) * cmean (m := m) U V T (σ * g j)) =
        avg n m (fun σ => φ (σ • g i • U) (σ • g i • V) * φ (σ • g j • U) (σ • g j • V)) := avg_congr fun σ hσ => by
      rw [hφ _ ((sides n m).mul_mem hσ (hg i)), hφ _ ((sides n m).mul_mem hσ (hg j))]; simp only [mul_smul]
    rw [e2, e1]
    have e3 := avg_mul_right (hg i) fun σ => 𝔼 X' ∈ powersetCard U.card (I \ σ • U), 𝔼 Y' ∈ powersetCard V.card (J \ σ • V),
      φ (σ • U) (σ • V) * φ X' Y'
    simp only [mul_smul] at e3
    rw [e3, norm fun X Y => 𝔼 X' ∈ powersetCard U.card (I \ X), 𝔼 Y' ∈ powersetCard V.card (J \ Y), φ X Y * φ X' Y']
    congr 1
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    rw [DD_val]; simp only [← mul_expect]; rfl
  have hsq := rows_sq U V T hg
  rw [sum_congr rfl fun i _ => sum_congr rfl (cross i)] at hsq
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq
  rw [← hb] at hsq
  -- the distance
  have e1 : avg n m (fun σ => (T σ - (a + lin c (σ • U) + lin c' (σ • V))) ^ 2) = avg n m (fun σ => T σ ^ 2) - bil Φ Φ / Z + bil R R / Z := by
    have x1 := avg_mul_bases (m := m) U V T fun X Y => a + lin c X + lin c' Y
    have x2 : avg n m (fun σ => cmean (m := m) U V T σ * (a + lin c (σ • U) + lin c' (σ • V))) =
        avg n m (fun σ => φ (σ • U) (σ • V) * (a + lin c (σ • U) + lin c' (σ • V))) := avg_congr fun σ hσ => by rw [hφ σ hσ]
    have x3 := norm fun X Y => (φ X Y - (a + lin c X + lin c' Y)) ^ 2
    have x4 := norm fun X Y => φ X Y ^ 2
    have x5 : bil R R / Z = avg n m fun σ => (φ (σ • U) (σ • V) - (a + lin c (σ • U) + lin c' (σ • V))) ^ 2 := by
      rw [x3]; congr 1
      refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
      have := congrFun (congrFun hFG X) Y
      have h1 : φ X.1 Y.1 = G X Y + R X Y := this
      have h2 := hG X Y
      unfold lin; rw [h1, h2]; ring
    have x6 : bil Φ Φ / Z = avg n m fun σ => φ (σ • U) (σ • V) ^ 2 := by
      rw [x4]; congr 1; exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => (sq _).symm
    have y1 : avg n m (fun σ => (T σ - (a + lin c (σ • U) + lin c' (σ • V))) ^ 2) = avg n m (fun σ => T σ ^ 2) -
        2 * avg n m (fun σ => T σ * (a + lin c (σ • U) + lin c' (σ • V))) + avg n m (fun σ => (a + lin c (σ • U) + lin c' (σ • V)) ^ 2) := by
      rw [← avg_mul, ← avg_sub, ← avg_add]; exact avg_congr fun σ _ => by ring
    have y2 : avg n m (fun σ => (φ (σ • U) (σ • V) - (a + lin c (σ • U) + lin c' (σ • V))) ^ 2) = avg n m (fun σ => φ (σ • U) (σ • V) ^ 2) -
        2 * avg n m (fun σ => φ (σ • U) (σ • V) * (a + lin c (σ • U) + lin c' (σ • V))) + avg n m (fun σ => (a + lin c (σ • U) + lin c' (σ • V)) ^ 2) := by
      rw [← avg_mul, ← avg_sub, ← avg_add]; exact avg_congr fun σ _ => by ring
    rw [x5, x6, y1, y2, x1, x2]; ring
  have e2 : 0 ≤ avg n m (fun σ => T σ ^ 2) - bil Φ Φ / Z := by
    have x1 := avg_mul_bases (m := m) U V T φ
    have x2 : avg n m (fun σ => cmean (m := m) U V T σ * φ (σ • U) (σ • V)) = avg n m fun σ => φ (σ • U) (σ • V) ^ 2 :=
      avg_congr fun σ hσ => by rw [hφ σ hσ, sq]
    have x4 := norm fun X Y => φ X Y ^ 2
    have x6 : bil Φ Φ / Z = avg n m fun σ => φ (σ • U) (σ • V) ^ 2 := by
      rw [x4]; congr 1; exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => (sq _).symm
    have y : 0 ≤ avg n m fun σ => (T σ - φ (σ • U) (σ • V)) ^ 2 := avg_nonneg fun σ _ => sq_nonneg _
    have y1 : avg n m (fun σ => (T σ - φ (σ • U) (σ • V)) ^ 2) = avg n m (fun σ => T σ ^ 2) -
        2 * avg n m (fun σ => T σ * φ (σ • U) (σ • V)) + avg n m (fun σ => φ (σ • U) (σ • V) ^ 2) := by
      rw [← avg_mul, ← avg_sub, ← avg_add]; exact avg_congr fun σ _ => by ring
    rw [y1, x1, x2] at y; rw [x6]; linarith
  have hR' : bil R R / Z ≤ 2 * (bil Φ Φ / Z + b * (bil Φ (DD I J U.card V.card Φ) / Z)) := by
    have h1 : 1 / b ≤ 1 / 2 := by gcongr
    have h2 := bil_self R
    have h3 : bil R R ≤ 2 * (bil Φ Φ + b * bil Φ (DD I J U.card V.card Φ)) := by nlinarith
    calc _ ≤ 2 * (bil Φ Φ + b * bil Φ (DD I J U.card V.card Φ)) / Z := by gcongr
      _ = _ := by ring
  rw [e1, hsq]
  have : 2 / (r : ℝ) * (r * avg n m (fun σ => T σ ^ 2) + r * (b * (bil Φ (DD I J U.card V.card Φ) / Z))) =
      2 * (avg n m (fun σ => T σ ^ 2) + b * (bil Φ (DD I J U.card V.card Φ) / Z)) := by field_simp
  rw [this]; linarith

end Last
