module

public import EK.CountingCharges
public import EK.CountingMoments

@[expose] public section


open Finset EMC
namespace EK
open Counting

variable {k : ℕ} {F : Family k}

/-- The four-block moment identities and the errors from deleting one point.
    Here p₀ and p₁ are the probabilities of zero and one successful block. -/
theorem counting (hk : 2 ≤ k) (hf : NoFour F) (up : Up F) :
    let a := avg (layer k univ) (ind F)
    let b := avg (layer (k+1) univ) (ind (univ \ F))
    let c := avg (layer (k-1) univ) (ind F)
    let D := avg (layer (k+2) univ) (ind (univ \ F))
    let t := three (tri F)
    let q := two k k (pair F)
    let e := two (k-1) k (pair F)
    ∃ p₀ p₁ : ℝ, 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ 4*a ≤ 2+4*t ∧
      6*q = 4*a-1+p₀+4*t ∧ p₁/4 = 1/2-a+t-p₀/2 ∧
      0 ≤ t ∧ t ≤ b ∧ e ≤ 2/3*(b-t)+2*D ∧ c ≤ p₁/4 + 3*e ∧
      c ≤ 1/2-a+2*b-t+6*D := by
  intro a b c D t q e
  obtain ⟨p₀,hp,hq,hs,hc⟩ := moments hk hf up
  obtain ⟨ht,hb,he⟩ := errors hk hf up
  refine ⟨p₀,4*(a-3*q+3*t),hp,?_,?_,hq,?_,ht,hb,he,?_,?_⟩ <;>
    dsimp only [a,b,c,D,t,q,e] <;> linarith

theorem count_bounds (hk : 2 ≤ k) (hf : NoFour F)
    (up : ∀ A ∈ F, ∀ B : Finset (Point k), A ⊆ B → B ∈ F) :
    let a := avg (layer k univ) (ind F)
    let b := avg (layer (k+1) univ) (ind (univ \ F))
    let c := avg (layer (k-1) univ) (ind F)
    let D := avg (layer (k+2) univ) (ind (univ \ F))
    (a ≤ 1/2 + b) ∧ (c ≤ 1/2 - a + 2*b + 6*D) ∧
      (a + c ≤ 1/2+b+6*D + (1/2 + b - a)) := by
  obtain ⟨_,_,_,_,ha,_,_,ht,hb,_,_,hc⟩ := counting hk hf up
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

end EK
