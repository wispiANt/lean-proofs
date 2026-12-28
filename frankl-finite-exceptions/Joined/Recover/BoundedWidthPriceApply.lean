module

public import Joined.Recover.BoundedWidthMiddle

@[expose] public section

open Finset Diffuse MeasureTheory ProbabilityTheory

namespace Window.Recover


theorem price_on_bounded_width_ends
    (hPrice : PriceTheorem) {B : ℕ} {A : ℝ} (hB : 2 ≤ B) (hA : 1 ≤ A) :
    ∃ R₀ : ℕ, ∀ (a : Parameters) (D : Family a.n) (ha : a.Valid) (hu : 0 ≤ a.u)
      (hShift : Shifted D) (hAdm : Admissible a D) (hLarge : R₀ ≤ a.r)
      (hGap : (a.r : ℝ)/B+1 < a.r*(2/(B : ℝ)))
      (hn : 2*(B*a.r) < a.n) (σ H₀ H₁ : ℝ)
      (hH : H₀ < H₁) (hH₁ : 0 ≤ H₁)
      (T : Type) [Fintype T] (π₀ : PMF T)
      (U : T → Fin ((B^2+1)+(B^2+1)) → ℝ)
      (E : T → Set (Vec (a.n-2*B*a.r))),
      (∀ τ j, |U τ j| ≤ A) → (∀ τ, MeasurableSet (E τ)) →
      (∀ τ g, g ∈ E τ → ∃ X ∈ D,
        (∀ j : Fin (B^2+1), U τ (Fin.castAdd (B^2+1) j) = leftEndScore a X B H₁ j.val) ∧
        (∀ j : Fin (B^2+1), U τ (Fin.natAdd (B^2+1) j) = rightEndScore a X B H₁ j.val) ∧
        (∀ y ≤ a.n-2*B*a.r,
          σ*inner ℝ (prefixVec (a.n-2*B*a.r) y) g-H₀ ≤
            (((X.filter fun k => B*a.r ≤ k.val ∧ k.val < B*a.r+y).card) : ℝ)-
              ((X.filter fun k => B*a.r ≤ k.val ∧ k.val < a.n-B*a.r).card : ℝ)*y/
                ((a.n-2*B*a.r : ℕ) : ℝ))) →
      ∃ (π : Fin ((B^2+1)+(B^2+1)) → ℝ) (v : Vec (a.n-2*B*a.r)),
        probabilityVector π ∧
        priceMass π₀ (fun τ => E τ ∩
          {g | 4/(B : ℝ) ≤ (∑ j, π j*U τ j)+inner ℝ v g}) ≤ 1/(B : ℝ) := by
  let q := (B^2+1)+(B^2+1)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB₀ : 0 < B := (by decide : 0 < 2).trans_le hB
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB₀
  have hη : 0 < 2/(B : ℝ) := by positivity
  have hη₁ : 2/(B : ℝ) ≤ 1 := (div_le_one hBp).mpr hB'
  obtain ⟨R₀,hPR⟩ := hPrice B A (2/(B : ℝ)) q hB' hA hη hη₁
  refine ⟨R₀,?_⟩
  intro a D ha hu hShift hAdm hLarge hGap hn σ H₀ H₁ hH hH₁ T _ π₀ U E hBound hMeas hSections
  let L := B*a.r
  let R := a.n-B*a.r
  have hLR : L < R := by dsimp [L,R]; omega
  let M := a.n-2*B*a.r
  have hDim : M = R-L := by
    unfold M R L
    rw [Nat.sub_sub]
    congr 1
    ring
  have hM : 1 ≤ M := by rw [hDim]; omega
  have h := hPR a.r M hLarge hM T π₀ U E hBound hMeas
  have hq : q ≠ 0 := by dsimp [q]; omega
  rw [if_neg hq] at h
  rcases h with h | h
  · exfalso
    obtain ⟨τ,g,hE,hSum,hScores⟩ := h
    choose X hX hL hR hMid using fun i => hSections (τ i) (g i) (hE i)
    apply bounded_width_priced_witness a D ha hu hShift hAdm X hX hB₀ hGap hn.le hH hH₁
    · intro j hj
      simpa only [hL] using hScores (Fin.castAdd (B^2+1) ⟨j,by omega⟩)
    · intro j hj
      simpa only [hR] using hScores (Fin.natAdd (B^2+1) ⟨j,by omega⟩)
    · intro y hy hy'
      exact bounded_width_middle_interpolation a X hLR hDim g hSum hMid y hy hy'
  · rw [show (4 : ℝ)/(B : ℝ)=2*(2/(B : ℝ)) by ring]
    exact h

end Window.Recover
