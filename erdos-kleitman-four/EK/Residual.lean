module

public import EK.SlopeCore
public import EK.LocalSpecFailure

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Residual
open Counting LocalSpec EK.Finite

variable {k : ℕ}

private theorem avg_map {α β : Type} (f : α ↪ β) (s : Finset α)
    (k : ℕ) (g : Finset β → ℝ) :
    avg (layer k (s.map f)) g = avg (layer k s) (fun X => g (X.map f)) := by
  rw [layer,powersetCard_map,avg,avg,sum_map,card_map]
  rfl

/-- Relabel both the first row and the row drawn from its complement.
    This keeps the ordered disjoint-pair average unchanged. -/
theorem residual_bound (F : Family k) (S : Block k) (hs : S.card = 3*k+1)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 3*k+1 →
      ∀ G : Finset α → ℝ, (∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) →
        C k * (z k G - Cert.p₁ k) ≤ J k G) :
    C k * (avg (layer k S) (ind F) - Cert.p₁ k) ≤ Slope.J F S := by
  let f : S ↪ Point k := Function.Embedding.subtype (· ∈ S)
  have e : univ.map f = S := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨x,_,rfl⟩
      exact x.property
    · intro hi
      exact ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  let G := fun X : Finset S => ind F (X.map f)
  have hG : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1 := by
    intro X _
    unfold G ind
    split <;> simp
  have b := h S (by simpa using hs) G hG
  have ea : avg (layer k S) (ind F) = z k G := by
    simpa only [e,z,G] using avg_map f univ k (ind F)
  have ej : Slope.J F S = J k G := by
    unfold Slope.J
    rw [show ∀ g, avg (layer k S) g = avg (layer k (univ.map f)) g by
      intro g; rw [e], avg_map]
    unfold J Spec.dot
    apply avg_congr
    intro X _
    have eq : S \ X.map f = (univ \ X).map f := by rw [Finset.map_sdiff,e]
    rw [K,eq,avg_map]
    rfl
  rwa [ea,ej]

/-- Local supersaturation gives the reduced nonnegative statistic at every block. -/
theorem Y_nonneg (hk : 4 ≤ k) (F : Family k)
    (h : ∀ (α : Type) [Fintype α] [DecidableEq α], Fintype.card α = 3*k+1 →
      ∀ G : Finset α → ℝ, (∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) →
        C k * (z k G - Cert.p₁ k) ≤ J k G) :
    ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X := by
  intro X hx
  have hc : (univ \ X).card = 3*k+1 := by
    rw [card_sdiff_of_subset (subset_univ _), (mem_powersetCard.mp hx).2,
      card_univ, Fintype.card_fin]
    omega
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have eg : ((3*gamma k/5 : ℚ) : ℝ) * C k = (E k : ℝ) := by
    unfold gamma E C Cert.ρ
    push_cast
    field_simp
    ring
  have ep : (E k : ℝ) * Cert.p₁ k = 1 := by
    unfold E Cert.p₁
    push_cast
    field_simp
  have cg : 0 ≤ ((3*gamma k/5 : ℚ) : ℝ) := by
    have he : 0 < (E k : ℝ) := by unfold E; push_cast; positivity
    exact (pos_of_mul_pos_left (eg.symm ▸ he)
      ((rho_bounds (show 3 ≤ k by omega)).1.trans
        (rho_bounds (show 3 ≤ k by omega)).2.1).le).le
  have l := mul_le_mul_of_nonneg_left (residual_bound F _ hc h) cg
  rw [← mul_assoc,eg,mul_sub,ep] at l
  unfold Slope.Y Slope.T K
  rw [mul_left_comm ((3*gamma k/5 : ℚ) : ℝ), ← mul_add]
  exact mul_nonneg (by unfold ind; split <;> norm_num) (by linarith only [l])

end EK.Residual
