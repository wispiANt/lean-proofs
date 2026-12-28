module

public import Joined.Recover.SectionInputs
public import Joined.Recover.TypedEndPrice

@[expose] public section

open Finset Diffuse MeasureTheory ProbabilityTheory

namespace Window.Recover

/-- The conditional middle rate in §6 is the actual middle count
divided by the middle length. -/
theorem section_mid_rate_from_type (s : Sequence) (σ : SectionSpec s) (i : ℕ)
    (X : Row (s.params i).n) (hCard : X.card = (s.params i).d)
    (hB : 0 < σ.B i) (hn : 2*(σ.B i*(s.params i).r) ≤ (s.params i).n)
    {z : EndCell (σ.B i) → Fin (4*σ.B i+1)}
    (hType : rowEndType (s.params i).r (σ.B i) X=some z) :
    σ.midRate i (some z) = (σ.midCount i (σ.middle i) X : ℝ)/(σ.middle i : ℝ) := by
  let B := σ.B i
  let a := s.params i
  let L := B*a.r
  let R := a.n-L
  let M := σ.middle i
  have hLR : L ≤ R := by dsimp [L,R,B,a]; omega
  have hLM : L+M=R := by
    change L+(a.n-2*B*a.r)=a.n-L
    rw [Nat.mul_assoc]
    change L+(a.n-2*L)=a.n-L
    have h : 2*L ≤ a.n := hn
    omega
  have hleft := encoded_endPrefixCount false X (j := B^2) le_rfl hType
  have hright := encoded_endPrefixCount true X (j := B^2) le_rfl hType
  rw [endCut_last hB,endPrefixCount_left] at hleft
  rw [endCut_last hB,endPrefixCount_right X (by
    change L ≤ a.n
    have h : 2*L ≤ a.n := hn
    omega)] at hright
  simp only [Fin.isLt,ite_true] at hleft hright
  have hSum : (∑ c, (z c).val) =
      Window.prefixCount L X+(X.card-Window.prefixCount R X) := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change _ = Window.prefixCount L X+(X.card-Window.prefixCount R X)
    rw [add_comm,← hleft,← hright]
  have hMid : Window.prefixCount R X=Window.prefixCount L X+σ.midCount i M X := by
    rw [← hLM,prefixCount_add_middle]
    rfl
  have hRcard : Window.prefixCount R X ≤ X.card := card_le_card inter_subset_left
  unfold SectionSpec.midRate
  rw [Option.elim_some,hSum,← hCard]
  have he : X.card-(Window.prefixCount L X+(X.card-Window.prefixCount R X)) =
      σ.midCount i M X := by omega
  rw [he]

/-- The middle carrier lower bound of §6.1 gives the row inequalities
required by the finite two-grid price argument. -/
theorem section_priced_row (s : Sequence) (σ : SectionSpec s) (i : ℕ)
    (hAdm : Admissible (s.params i) (s.family i))
    (hB : 0 < σ.B i) (hN : 2*(σ.B i*(s.params i).r) ≤ (s.params i).n)
    (hCarrier : ∀ τ g, g ∈ σ.carrier i τ →
      ∃ X ∈ s.family i, rowEndType (s.params i).r (σ.B i) X = τ ∧
        ∀ j ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) j) g - σ.H₀ i ≤
          (σ.midCount i j X : ℝ)-σ.midRate i τ*j)
    (τ : EndType (σ.B i)) (g : Vec (σ.middle i)) (hg : g ∈ σ.carrier i τ) :
    ∃ X ∈ s.family i,
      (∀ j ≤ (σ.B i)^2,
        typedEndLeft (s.params i) (σ.H₀ i+1) τ j = leftEndScore (s.params i) X (σ.B i) (σ.H₀ i+1) j) ∧
      (∀ j ≤ (σ.B i)^2,
        typedEndRight (s.params i) (σ.H₀ i+1) τ j = rightEndScore (s.params i) X (σ.B i) (σ.H₀ i+1) j) ∧
      (∀ j ≤ σ.middle i, σ.noiseScale i * inner ℝ (prefixVec (σ.middle i) j) g - σ.H₀ i ≤
        (σ.midCount i j X : ℝ)-
          (σ.midCount i (σ.middle i) X : ℝ)*j/(σ.middle i : ℝ)) := by
  obtain ⟨X,hX,hτ,hMid⟩ := hCarrier τ g hg
  cases τ with
  | none =>
      obtain ⟨u,hu,_,_,_⟩ := hg
      exact False.elim (by simpa [SectionSpec.carrier₀] using hu)
  | some z =>
      refine ⟨X,hX,fun j hj => typedEndLeft_eq _ _ hj hτ,?_,?_⟩
      · intro j hj
        apply typedEndRight_eq _ _ hj hτ
        have h := endCut_monotone (s.params i).r (σ.B i) hj
        rw [endCut_last hB] at h
        omega
      · intro j hj
        have h := hMid j hj
        rw [section_mid_rate_from_type s σ i X (hAdm.1 X hX) hB hN hτ] at h
        exact h.trans_eq (by ring)

end Window.Recover
