module

public import FixedProof.Projection
public import FixedProof.EligiblePositions

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

inductive Prescription where
  | hole
  | repeatLabel
  deriving DecidableEq

def Prescription.side (p : Prescription) (n m : ℕ) : Finset (Fin n) :=
  match p with
  | .hole => inside n m
  | .repeatLabel => (inside n m)ᶜ

noncomputable def pin (p : Prescription) {n : ℕ} (m : ℕ) (G H R : Finset (Fin n)) : ℝ :=
  designationDensity (p.side n m) G (match p with | .hole => H | .repeatLabel => R)

variable {n m d K L r t u : ℕ}

/-- Density of a clipped row, determined by the observed endpoint sets. -/
noncomputable def clippedRatio (p : Prescription) (n m d K L r D : ℕ)
    (G : Finset (Fin n)) (lo hi : Clip r L) (X : Clip r L → Finset (Fin n)) : ℝ :=
  match p with
  | .hole => labelDensity (inside n m) G (Zin n m d K L).card (inside n m \ X hi)
  | .repeatLabel => labelDensity (inside n m)ᶜ G (Zout n m d K L r D).card
      (if D = 0 then (inside n m)ᶜ \ X lo else X hi ∩ (inside n m)ᶜ)

set_option maxHeartbeats 600000 in
theorem clipped_ratio (p : Prescription) (s : Frame r n t u d m K L) (ht : 2 ≤ t)
    {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) {G : Finset (Fin n)}
    (hG : G ⊆ p.side n m) (hG₀ : G.Nonempty) :
    ∃ R : (Clip r L → Finset (Fin n)) → ℝ,
      (∀ σ ∈ sides n m, 0 ≤ R (chainSets n m d K L r σ) ∧
        R (chainSets n m d K L r σ) ≤ 5 * (r : ℝ)) ∧
      avg n m (fun σ => R (chainSets n m d K L r σ)) = 1 ∧
      avg n m (fun σ => (R (chainSets n m d K L r σ) - 1) ^ 2) ≤
        5 * (r : ℝ) / G.card ∧
      ∀ Ψ : (Clip r L → Finset (Fin n)) → ℝ,
        dmean n m t u (pin p m G) (fun σ => Ψ (rowSets n m d K L r D σ)) =
          avg n m fun σ => R (chainSets n m d K L r σ) * Ψ (chainSets n m d K L r σ) := by
  classical
  have hL := s.hL
  let lo : Clip r L := ⟨-(((r - 1) * L : ℕ) : ℤ) + 1, by rw [mem_Ioc]; omega⟩
  let hi : Clip r L := ⟨L, by rw [mem_Ioc]; omega⟩
  obtain ⟨τ, hτ, hrot, hpos⟩ := s.exists_row (show D ≤ u + t - 1 by omega)
  obtain ⟨hol, rep⟩ := reps_turn hD s hrot
  let I := p.side n m
  let H := match p with
    | .hole => holes n m t
    | .repeatLabel => τ⁻¹ • reps n (u + t - 1)
  let Z := match p with
    | .hole => Zin n m d K L
    | .repeatLabel => Zout n m d K L r D
  have rotate (σ : Equiv.Perm (Fin n)) :
      rowSets n m d K L r D (σ * τ⁻¹) = chainSets n m d K L r σ := by
    funext l
    unfold rowSets chainSets
    rw [← hpos l.1 l.2, chain_eq, mul_smul, inv_smul_smul]
  have hI : IsSide n m I := by cases p <;> first | exact .inl rfl | exact .inr rfl
  have hZ : Z ⊆ I := by cases p <;> first | exact zin_sub | exact zout_sub
  have hH : H ⊆ Z := by
    cases p
    · intro x hx
      have hx : m < x.val + t ∧ x.val < m := by simpa [H, holes] using hx
      have b₁ := s.B5
      have b₂ := s.Bd
      have b₃ := s.LB
      have hK : 3 * K ≤ r * K := by have := s.hr; gcongr
      have hrank : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
      have hm := s.hm
      change x ∈ Zin n m d K L
      rw [Zin, mem_sdiff, mem_inside, mem_startS (by omega)]
      omega
    · exact rep
  have hH₀ : H.Nonempty := by
    apply card_pos.mp
    have hmn := s.mln
    have ht₁ := s.ht
    have hm := s.hm
    have hmn' := s.mn
    cases p
    · change 0 < (holes n m t).card
      rw [card_holes (by omega) hmn ht₁]
      omega
    · change 0 < (τ⁻¹ • reps n (u + t - 1)).card
      rw [card_smul', card_reps (by omega)]
      omega
  have counts : 0 < Z.card ∧ Z.card < I.card ∧ (I.card : ℝ) ≤ 5 * r * Z.card := by
    cases p
    · have h := zin_card s
      exact ⟨h.1, h.2.1, h.2.2.2⟩
    · have h := zout_card s D
      exact ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨mass, bounded, variance⟩ :=
    row_density hI hZ (by omega) (card_pos.mp counts.1) hG hG₀
  have eR (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) :
      clippedRatio p n m d K L r D G lo hi (chainSets n m d K L r σ) =
        labelDensity I G Z.card (σ • Z) := by
    cases p
    · unfold clippedRatio chainSets
      rw [show hi.val = (L : ℤ) from rfl, chain_eq]
      simp only [I, Z, Prescription.side, Zin, smul_sdiff'', smul_inside hσ]
    · unfold clippedRatio chainSets
      by_cases hd : D = 0
      · simp only [I, Z, Prescription.side, Zout, hd, ite_true, chain_eq,
          show lo.val = -(((r - 1) * L : ℕ) : ℤ) + 1 from rfl, smul_sdiff'', smul_side (.inr rfl) hσ]
      · simp only [I, Z, Prescription.side, Zout, hd, ite_false, chain_eq,
          show hi.val = (L : ℤ) from rfl, smul_inter', smul_side (.inr rfl) hσ]
  have Z₀ : (0 : ℝ) < Z.card := by exact_mod_cast counts.1
  have G₀ : (0 : ℝ) < G.card := by exact_mod_cast card_pos.mpr hG₀
  have I₀ : (0 : ℝ) < I.card := by exact_mod_cast counts.1.trans counts.2.1
  have cap : (I.card : ℝ) / Z.card ≤ 5 * r := (div_le_iff₀ Z₀).mpr counts.2.2
  refine ⟨clippedRatio p n m d K L r D G lo hi, ?_, (avg_congr eR).trans mass, ?_, ?_⟩
  · intro σ hσ
    rw [eR σ hσ]
    exact ⟨(bounded σ).1, (bounded σ).2.trans cap⟩
  · rw [avg_congr fun σ hσ => by rw [eR σ hσ]]
    refine variance.trans ?_
    rw [show 1 / ((Z.card : ℝ) / I.card * G.card) = (I.card / (Z.card : ℝ)) / G.card by
      rw [div_mul_eq_mul_div, one_div_div, div_div]]
    exact div_le_div_of_nonneg_right cap G₀.le
  · intro Ψ
    have blind : Blind m Z (fun σ => Ψ (chainSets n m d K L r σ)) := by
      intro σ π _ hπ
      apply congrArg Ψ
      funext l
      simp only [chainSets, chain_eq, mul_smul]
      apply congrArg (fun A : Finset (Fin n) => σ • A)
      cases p
      · exact blind_in s hπ l
      · exact blind_out s (D := D) hπ l
    unfold dmean
    rw [← avg_mul_right ((sides n m).inv_mem hτ)]
    calc
      _ = avg n m (fun σ => designationDensity I G (σ • H) * Ψ (chainSets n m d K L r σ)) := by
        apply avg_congr
        intro σ _
        dsimp only
        rw [rotate σ]
        cases p
        · simp only [pin, I, H, mul_smul, hol]
        · simp only [pin, I, H, mul_smul]
      _ = _ := (row_likelihood hI hZ hH hH₀ hG hG₀ blind).trans
        (avg_congr fun σ hσ => by rw [eR σ hσ])

end Last.Signs
