module

public import FixedProof.Greedy.TiltB

@[expose] public section

/-! Lemma 33: the likelihood ratio of a row chain. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}

/-- the likelihood ratio of a row chain, as a function of the sets of the chain -/
noncomputable def ratioOf (n m t u L r : ℕ) (φ : Fin n → ℝ) (lo hi : Clip r L) (D : ℕ) (X : Clip r L → Finset (Fin n)) : ℝ :=
  Greedy.lik (inside n m) (wt m φ) (t - 1) (inside n m \ X hi) *
    Greedy.lik (inside n m)ᶜ (wt m φ) (u + t - 1) (if D = 0 then (inside n m)ᶜ \ X lo else X hi ∩ (inside n m)ᶜ)

theorem ratio_eq (φ : Fin n → ℝ) (lo hi : Clip r L) (hlo : lo.1 = -(((r - 1) * L : ℕ) : ℤ) + 1) (hhi : hi.1 = L) (D : ℕ) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sides n m) : ratioOf n m t u L r φ lo hi D (chainSets n m d K L r σ) =
      Greedy.lik (inside n m) (wt m φ) (t - 1) (σ • Zin n m d K L) * Greedy.lik (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • Zout n m d K L r D) := by
  unfold ratioOf chainSets Zin Zout
  rw [hlo, hhi, chain_eq, chain_eq, smul_sdiff'', smul_side (.inl rfl) hσ]
  congr 2
  split
  · rw [smul_sdiff'', smul_side (.inr rfl) hσ]
  · rw [smul_inter', smul_side (.inr rfl) hσ]

/-- the positions of the repeats after the rotation -/
theorem reps_turn {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) (s : Frame r n t u d m K L) {τ : Equiv.Perm (Fin n)}
    (h2 : ∀ x, (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D) :
    τ⁻¹ • holes n m t = holes n m t ∧ τ⁻¹ • reps n (u + t - 1) ⊆ Zout n m d K L r D := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have b6 := s.mn; have b7 := s.hL; have b8 := s.ht
  constructor
  · rw [inv_smul_eq_iff]
    ext x; obtain ⟨x, rfl⟩ := τ.surjective x
    rw [mem_smul']; simp only [holes, mem_filter, mem_univ, true_and, h2]
    by_cases h : x.val < m
    · simp only [h, ite_true]
    · have h' : ¬ (τ x).val < m := by rw [h2, ite_eq_right h]; clear h2; split <;> omega
      rw [← h2]; exact iff_of_false (fun q => h' q.2) fun q => h q.2
  · intro x hx
    have := x.2
    rw [← mem_smul' (σ := τ), smul_inv_smul] at hx
    have hx : n - (u + t - 1) ≤ (τ x).val := by simpa [reps] using hx
    rw [h2] at hx
    have e1 : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
    have e2 : ((rank K (-(((r - 1) * L : ℕ) : ℤ) + 1) : ℕ) : ℤ) = K + (-(((r - 1) * L : ℕ) : ℤ) + 1) := by unfold rank; omega
    unfold Zout
    by_cases hD0 : D = 0
    · rw [ite_eq_left hD0, mem_sdiff, mem_compl, mem_inside, mem_startS (by omega)]
      split_ifs at hx <;> omega
    · rw [ite_eq_right hD0, mem_inter, mem_compl, mem_inside, mem_startS (by omega)]
      split_ifs at hx <;> omega

/-- **Lemma 33, the likelihood.** Under the tilted designation every row chain has a likelihood ratio `ρ` against the uniform chain, with
`E (ρ - 1)² = O(κ² ‖φ‖²)`. -/
theorem row_ratio (s : Frame r n t u d m K L) {φ : Fin n → ℝ} {ε₀ κ β : ℝ} (g : Mildly r n t u m φ ε₀ κ β) {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) :
    ∃ ρ : (Clip r L → Finset (Fin n)) → ℝ, (∀ σ ∈ sides n m, 0 ≤ ρ (chainSets n m d K L r σ)) ∧
      avg n m (fun σ => ρ (chainSets n m d K L r σ)) = 1 ∧
      avg n m (fun σ => (ρ (chainSets n m d K L r σ) - 1) ^ 2) ≤ 5 * (10 * r * κ / ε₀) ^ 2 * normSq φ ∧
      ∀ Ψ : (Clip r L → Finset (Fin n)) → ℝ, dmean n m t u (tilt n m t u φ) (fun σ => Ψ (rowSets n m d K L r D σ)) =
        avg n m fun σ => ρ (chainSets n m d K L r σ) * Ψ (chainSets n m d K L r σ) := by
  have hr := s.hr
  have b7 := s.hL; have b8 := s.ht; have b9 := s.hm; have b6 := s.mn
  have hmn := s.mln
  let hi : Clip r L := ⟨L, by rw [mem_Ioc]; omega⟩
  let lo : Clip r L := ⟨-(((r - 1) * L : ℕ) : ℤ) + 1, by rw [mem_Ioc]; omega⟩
  have cI := card_inside hmn
  have cO := card_out hmn
  have hZi := zin_card s
  have hZo := zout_card s D
  obtain ⟨A1, A2, A3, A4⟩ := g.lik hr (.inl rfl) zin_sub hZi.1 hZi.2.1 hZi.2.2.1 (by rw [cI]; exact g.hi) hZi.2.2.2
  obtain ⟨B1, B2, B3, B4⟩ := g.lik hr (.inr rfl) zout_sub hZo.1 hZo.2.1 hZo.2.2.1 (by rw [cO]; exact g.ho) hZo.2.2.2
  have eρ : ∀ σ ∈ sides n m, _ := fun σ hσ => ratio_eq (d := d) (K := K) (t := t) (u := u) φ lo hi rfl rfl D hσ
  refine ⟨ratioOf n m t u L r φ lo hi D, fun σ hσ => ?_, ?_, ?_, fun Ψ => ?_⟩
  · rw [eρ σ hσ]; exact mul_nonneg (A4 σ hσ) (B4 σ hσ)
  · rw [avg_congr eρ, avg_indep zin_sub zout_sub, A1, B1, one_mul]
  · rw [avg_congr fun σ hσ => by rw [eρ σ hσ], avg_prod zin_sub zout_sub _ _ A1 B1]
    have vb : 0 ≤ avg n m fun σ => (Greedy.lik (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • Zout n m d K L r D) - 1) ^ 2 := avg_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul (A2.trans (show _ ≤ (1 / 2 : ℝ) by linarith)) B2 vb (by norm_num)
    linarith
  · obtain ⟨τ, h1, h2, h3⟩ := s.exists_row (show D ≤ u + t - 1 by omega)
    have h1' := (sides n m).inv_mem h1
    obtain ⟨hol, R0Z⟩ := reps_turn hD s h2
    set R0 := τ⁻¹ • reps n (u + t - 1) with hR0
    have cR0 : R0.card = u + t - 1 := by rw [hR0, card_smul']; exact card_reps (by omega)
    have HZ : holes n m t ⊆ Zin n m d K L := fun x hx => by
      have hx : m < x.val + t ∧ x.val < m := by simpa [holes] using hx
      have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB
      have r3 : 3 * K ≤ r * K := by gcongr
      have rh : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
      rw [Zin, mem_sdiff, mem_inside, mem_startS (by omega)]; omega
    have cH := card_holes (n := n) (m := m) (t := t) (by omega) hmn s.ht
    have chain0 : ∀ σ : Equiv.Perm (Fin n), rowSets n m d K L r D (σ * τ⁻¹) = chainSets n m d K L r σ := fun σ => by
      funext l; unfold rowSets chainSets
      rw [← h3 l.1 l.2, chain_eq, mul_smul, inv_smul_smul]
    have step1 : dmean n m t u (tilt n m t u φ) (fun σ => Ψ (rowSets n m d K L r D σ)) = avg n m fun σ =>
        Greedy.dens (inside n m) (wt m φ) (t - 1) (σ • holes n m t) *
          (Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • R0) * Ψ (chainSets n m d K L r σ)) := by
      unfold dmean tilt
      rw [← avg_mul_right h1' fun σ => Greedy.dens (inside n m) (wt m φ) (t - 1) (σ • holes n m t) *
        Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • reps n (u + t - 1)) * Ψ (rowSets n m d K L r D σ)]
      exact avg_congr fun σ _ => by rw [chain0, mul_smul, mul_smul, hol, mul_assoc]
    have ch : ∀ (σ π : Equiv.Perm (Fin n)), (∀ l : Clip r L, π • start n m d (rank K l.1) = start n m d (rank K l.1)) →
        chainSets n m d K L r (σ * π) = chainSets n m d K L r σ := fun σ π h => by
      funext l; unfold chainSets; rw [chain_eq, chain_eq, mul_smul, h l]
    have B1' : Blind m (Zin n m d K L) fun σ => Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • R0) * Ψ (chainSets n m d K L r σ) := fun σ π _ h => by
      dsimp only
      rw [ch σ π (blind_in s h), mul_smul, smul_disj h (disjoint_left.mpr fun x hx hz => mem_compl.mp (zout_sub (R0Z hx)) (zin_sub hz))]
    have B2' : Blind m (Zout n m d K L r D) fun σ => Greedy.lik (inside n m) (wt m φ) (t - 1) (σ • Zin n m d K L) * Ψ (chainSets n m d K L r σ) := fun σ π _ h => by
      dsimp only
      rw [ch σ π (blind_out s h), mul_smul, smul_disj h (disjoint_left.mpr fun x hx hz => mem_compl.mp (zout_sub hz) (zin_sub hx))]
    rw [step1, avg_blind (.inl rfl) zin_sub HZ _ B1', cH]
    have step2 : avg n m (fun σ => (𝔼 Y ∈ powersetCard (t - 1) (σ • Zin n m d K L), Greedy.dens (inside n m) (wt m φ) (t - 1) Y) *
        (Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • R0) * Ψ (chainSets n m d K L r σ))) = avg n m fun σ =>
          Greedy.dens (inside n m)ᶜ (wt m φ) (u + t - 1) (σ • R0) * (Greedy.lik (inside n m) (wt m φ) (t - 1) (σ • Zin n m d K L) * Ψ (chainSets n m d K L r σ)) :=
      avg_congr fun σ _ => by rw [Greedy.lik_eq]; ring
    rw [step2, avg_blind (.inr rfl) zout_sub R0Z _ B2', cR0]
    exact avg_congr fun σ hσ => by rw [Greedy.lik_eq, eρ σ hσ]; ring

end Last
