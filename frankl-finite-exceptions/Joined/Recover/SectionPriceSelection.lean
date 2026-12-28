module

public import Joined.Recover.BoundedWidthPriceApply
public import Joined.Recover.SectionPriceGeometry

@[expose] public section

open Finset Diffuse MeasureTheory ProbabilityTheory

namespace Window.Recover

noncomputable def sectionCellMarks {B : ℕ} (pl pr : Fin (B^2+1) → ℝ)
    (c : EndCell B) : ℝ :=
  if c.1 then -endMark Fin.val pr c.2.val else endMark Fin.val pl c.2.val

theorem sectionCellMarks_unit {B : ℕ} {pl pr : Fin (B^2+1) → ℝ}
    (hL : ∀ j, 0 ≤ pl j) (hR : ∀ j, 0 ≤ pr j)
    (hSum : (∑ j, pl j)+(∑ j, pr j)=1) (c : EndCell B) :
    |sectionCellMarks pl pr c| ≤ 1 := by
  have hP : 0 ≤ ∑ j, pl j := sum_nonneg fun j _ => hL j
  have hQ : 0 ≤ ∑ j, pr j := sum_nonneg fun j _ => hR j
  unfold sectionCellMarks
  split_ifs with h
  · rw [abs_neg,abs_of_nonneg (endMark_interval _ _ hR _).1]
    exact (endMark_interval _ _ hR _).2.trans (by linarith only [hSum,hP])
  · rw [abs_of_nonneg (endMark_interval _ _ hL _).1]
    exact (endMark_interval _ _ hL _).2.trans (by linarith only [hSum,hQ])

set_option maxHeartbeats 950000 in
/-- Finite version of the priced score (7.1), with its explicit terminal
price correction. -/
theorem section_price_selection (hPrice : PriceTheorem) {B : ℕ} {A : ℝ}
    (hB : 2 ≤ B) (hA : 1 ≤ A) :
    ∃ R : ℕ, ∀ (s : Sequence) (σ : SectionSpec s) (i : ℕ), σ.B i = B →
      (let a := s.params i
       let D := s.family i
       let H := σ.H₀ i+1
       a.Valid → 0 ≤ a.u → Shifted D → Admissible a D →
       R ≤ a.r → (a.r : ℝ)/B+1 < a.r*(2/(B : ℝ)) → 2*(B*a.r) < a.n →
       0 ≤ H →
       ∀ π₀ : PMF (EndType (σ.B i)),
         (∀ (τ : EndType (σ.B i)) (j : ℕ), j ≤ (σ.B i)^2 →
          |typedEndLeft a H τ j| ≤ A ∧ |typedEndRight a H τ j| ≤ A) →
         (∀ τ, MeasurableSet (σ.carrier i τ)) →
         (∀ τ g, g ∈ σ.carrier i τ → ∃ X ∈ D,
           rowEndType a.r (σ.B i) X = τ ∧
           ∀ j ≤ σ.middle i, σ.noiseScale i*inner ℝ (prefixVec (σ.middle i) j) g-σ.H₀ i ≤
             (σ.midCount i j X : ℝ)-σ.midRate i τ*j) →
         ∃ (pl pr : Fin ((σ.B i)^2+1) → ℝ) (v : Vec (σ.middle i)),
           (∀ j, 0 ≤ pl j) ∧ (∀ j, 0 ≤ pr j) ∧ (∑ j, pl j)+(∑ j, pr j)=1 ∧
           priceMass π₀ (fun τ => σ.carrier i τ ∩ {g |
               -a.lam+4/(B : ℝ)+H*(pl (Fin.last ((σ.B i)^2))+pr (Fin.last ((σ.B i)^2))) <
                 σ.endScore i (sectionCellMarks pl pr) τ+inner ℝ v g}) ≤ 1/(B : ℝ)) := by
  obtain ⟨R,hR⟩ := price_on_bounded_width_ends hPrice hB hA
  refine ⟨R,?_⟩
  intro s σ i hB'
  subst B
  dsimp only
  intro ha hu hShift hAdm hr hGap hn hH π₀ hScore hMeas hCar
  let a := s.params i
  let D := s.family i
  let B := σ.B i
  let H := σ.H₀ i+1
  change 2*(B*a.r) < a.n at hn
  let U (τ : EndType B) :
      Fin ((B^2+1)+(B^2+1)) → ℝ :=
    Fin.addCases (fun j => typedEndLeft a H τ j.val) (fun j => typedEndRight a H τ j.val)
  have hU (τ : EndType B) (j : Fin ((B^2+1)+(B^2+1))) : |U τ j| ≤ A := by
    refine Fin.addCases (motive := fun j => |U τ j| ≤ A) ?_ ?_ j
    · intro l
      simp only [U,Fin.addCases_left]
      exact (hScore τ l.val (Nat.lt_succ_iff.mp l.isLt)).1
    · intro l
      simp only [U,Fin.addCases_right]
      exact (hScore τ l.val (Nat.lt_succ_iff.mp l.isLt)).2
  have hRows (τ : EndType B) (g : Vec (σ.middle i)) (hg : g ∈ σ.carrier i τ) :=
    section_priced_row s σ i hAdm ((by decide : 0 < 2).trans_le hB) hn.le hCar τ g hg
  have hH₁ : σ.H₀ i < H := by dsimp [H]; linarith
  have hPrice := hR a D ha hu hShift hAdm hr hGap hn (σ.noiseScale i)
    (σ.H₀ i) H hH₁ hH (EndType B) π₀ U (σ.carrier i) hU hMeas
  have hCarrier (τ : EndType B) (g : Vec (σ.middle i)) (hg : g ∈ σ.carrier i τ) :
      ∃ X ∈ D,
        (∀ j : Fin (B^2+1), U τ (Fin.castAdd (B^2+1) j) = leftEndScore a X B H j.val) ∧
        (∀ j : Fin (B^2+1), U τ (Fin.natAdd (B^2+1) j) = rightEndScore a X B H j.val) ∧
        ∀ y ≤ σ.middle i, σ.noiseScale i*inner ℝ (prefixVec (σ.middle i) y) g-σ.H₀ i ≤
          ((X.filter fun x => B*a.r ≤ x.val ∧ x.val < B*a.r+y).card : ℝ)-
            ((X.filter fun x => B*a.r ≤ x.val ∧ x.val < a.n-B*a.r).card : ℝ)*y/(σ.middle i : ℝ) := by
    obtain ⟨X,hX,hL,hR,hMid⟩ := hRows τ g hg
    refine ⟨X,hX,?_,?_,?_⟩
    · intro j
      simpa only [U,Fin.addCases_left] using hL j.val (Nat.lt_succ_iff.mp j.isLt)
    · intro j
      simpa only [U,Fin.addCases_right] using hR j.val (Nat.lt_succ_iff.mp j.isLt)
    · intro y hy
      have he : B*a.r+σ.middle i=a.n-B*a.r := by
        change B*a.r+(a.n-2*B*a.r)=a.n-B*a.r
        rw [Nat.mul_assoc]
        omega
      simpa only [SectionSpec.midCount,he,B,a] using hMid y hy
  obtain ⟨π,v,hπ,hMass⟩ := hPrice hCarrier
  let pl (j : Fin (B^2+1)) := π (Fin.castAdd (B^2+1) j)
  let pr (j : Fin (B^2+1)) := π (Fin.natAdd (B^2+1) j)
  have hSum : (∑ j, pl j)+(∑ j, pr j)=1 := by
    rw [← Fin.sum_univ_add]
    exact hπ.2
  refine ⟨pl,pr,v,fun j => hπ.1 _,fun j => hπ.1 _,hSum,?_⟩
  refine le_trans ?_ hMass
  unfold priceMass
  apply sum_le_sum
  intro τ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro g hg
  refine ⟨hg.1,?_⟩
  cases τ with
  | none =>
      obtain ⟨y,hy,_,_,_⟩ := hg.1
      exact False.elim (by simpa [SectionSpec.carrier₀] using hy)
  | some z =>
      have hScoreEq := typedEndPrice_sum a H pl pr hSum z
      change (∑ j, pl j*typedEndLeft a H (some z) j.val)+
        (∑ j, pr j*typedEndRight a H (some z) j.val) =
        a.lam+σ.endScore i (sectionCellMarks pl pr) (some z)-
          H*(pl (Fin.last (B^2))+pr (Fin.last (B^2))) at hScoreEq
      have he : (∑ j, π j*U (some z) j) =
          (∑ j, pl j*typedEndLeft a H (some z) j.val)+
          (∑ j, pr j*typedEndRight a H (some z) j.val) := by
        rw [Fin.sum_univ_add]
        simp only [pl,pr,U,B,Fin.addCases_left,Fin.addCases_right]
      change 4/(B : ℝ) ≤ (∑ j, π j*U (some z) j)+inner ℝ v g
      rw [he,hScoreEq]
      have hTest := hg.2
      change -a.lam+4/(B : ℝ)+H*(pl (Fin.last (B^2))+pr (Fin.last (B^2))) <
        σ.endScore i (sectionCellMarks pl pr) (some z)+inner ℝ v g at hTest
      linarith only [hTest]

end Window.Recover
