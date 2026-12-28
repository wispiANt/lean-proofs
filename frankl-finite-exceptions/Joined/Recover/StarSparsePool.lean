module

public import Joined.Recover.StarSparseLink

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Remove the second reserved point. Its original link is small because it
is unmarked, and the restriction to the unmarked pool costs at most two. -/
theorem star_sparse_pool {V W : Finset ℕ} {k x : ℕ} (hWV : W ⊆ V)
    (hx : x ∈ W) (hk : 1 ≤ k) (hsize : k ≤ W.card)
    (hgap : ((((V.erase x).card - (W.erase x).card : ℕ) : ℝ) * (k-1 : ℕ) /
      (V.erase x).card) ≤ 1/2)
    (G : Finset ℕ → Prop) (κ : ℝ)
    (hlink : avg (V.erase x) (k-1) (fun A => passRow G (insert x A)) ≤ κ) :
    avg (W.erase x) (k-1) (fun A => passRow G (insert x A)) ≤ 2*κ ∧
    avg W k (passRow G) - ((k : ℝ)/W.card)*(2*κ) ≤ avg (W.erase x) k (passRow G) := by
  have hk0 : k-1+1=k := by omega
  have hkR : ((k-1 : ℕ) : ℝ)+1=k := by exact_mod_cast hk0
  have hW : (0 : ℝ) < W.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hsub : W.erase x ⊆ V.erase x := erase_subset_erase x hWV
  have hsize' : k-1 ≤ (W.erase x).card := by rw [card_erase_of_mem hx]; omega
  let p : ℝ := k/W.card
  let f := passRow G
  have hf0 : ∀ A, 0 ≤ f A := fun A => by by_cases h : G A <;> simp [f,passRow,h]
  have hl : avg (W.erase x) (k-1) (fun A => f (insert x A)) ≤ 2*κ :=
    (star_conditioning hsub hsize' hgap (fun A => hf0 (insert x A))).trans (by linarith)
  refine ⟨hl,?_⟩
  have hs := avg_split (a := k-1) hx (by rwa [hk0]) f
  rw [hk0,hkR] at hs
  change avg W k f = p * _ + (1-p) * _ at hs
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hn := avg_nonneg (V := W.erase x) (a := k) (fun A _ _ => hf0 A)
  have h1 := mul_le_mul_of_nonneg_left hl hp
  have h2 := mul_nonneg hp hn
  change avg W k f - p*(2*κ) ≤ avg (W.erase x) k f
  rw [hs]
  nlinarith only [h1,h2]

end Window.Recover
