module

public import Shen.Structure.Balance.Agreement
public import Shen.Structure.Staircase.Repair
public import Shen.Structure.Staircase.Eliminate
import Mathlib.Tactic.Linarith

@[expose] public section
namespace BrualdiShen.Restore
open Staircase Finset
variable {m n : ℕ} {A B : Board m n}

theorem paired_near (em : Even m) (en : Even n) (ha : Balanced A)
    (hs : ∀ i x, IsSign (B i x)) (h : SignedStaircase B) :
    ∃ D, Balanced D ∧ Paired D ∧ SignedStaircase D ∧ edits A D ≤ 3 * edits A B := by
  obtain ⟨p,hp⟩ := consistent em hs h
  have ht : ∀ x i, IsSign (transpose B x i) := fun x i => hs i x
  obtain ⟨q,hq⟩ := consistent en ht (trans h)
  have hc := agreement ha.transpose ht hq
  have he : edits (transpose A) (transpose B) = edits A B := by
    rw [edits_sum,edits_sum,sum_comm]
    rfl
  rw [he,sum_comm] at hc
  obtain ⟨D,hd,pa,sc,cost⟩ := repair hs h p q _ (agreement ha hs hp) hc
  exact ⟨D,hd,pa,sc,(edits_triangle A B D).trans (by omega)⟩

theorem stable_of_sparse (hm : 0 < m) (hn : 0 < n) (em : Even m) (en : Even n)
    (ha : Balanced A) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (cols : ((robustTriples A (δ^4)).card : ℝ) ≤ δ^4 * (n : ℝ)^3)
    (rows : ((robustTriples (transpose A) (δ^4)).card : ℝ) ≤ δ^4 * (m : ℝ)^3) :
    ∃ B, Balanced B ∧ Paired B ∧ SignedStaircase B ∧
      (edits A B : ℝ) ≤ 390 * δ * m * n := by
  obtain ⟨T,ht,hs,he⟩ := two_sided hm hn ha.signs hd hu cols rows
  obtain ⟨D,hb,hp,hst,hc⟩ := paired_near em en ha ht hs
  have hc' : (edits A D : ℝ) ≤ 3 * (edits A T : ℝ) := by exact_mod_cast hc
  exact ⟨D,hb,hp,hst,by linarith only [he,hc']⟩

end BrualdiShen.Restore
