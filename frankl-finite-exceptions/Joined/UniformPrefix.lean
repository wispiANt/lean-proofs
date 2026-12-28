module

public import Joined.Last.Avg
public import Joined.Window.Defs

@[expose] public section

open Finset Window
open scoped Pointwise BigOperators

namespace WindowRanks

def orderedPrefix {n : ℕ} (e : Equiv.Perm (Fin n)) (k : ℕ) : Row n :=
  univ.filter fun x => (e.symm x).val < k

private theorem orderedPrefix_map {n : ℕ} (e : Equiv.Perm (Fin n)) (k : ℕ) :
    orderedPrefix e k = (initialSegment n k).map e.toEmbedding := by
  ext x
  simp [orderedPrefix, initialSegment, mem_map_equiv]

private def full_sides_equiv (n : ℕ) : Last.sides n n ≃ Equiv.Perm (Fin n) where
  toFun σ := σ.val
  invFun σ := ⟨σ, fun x => iff_of_true (σ x).isLt x.isLt⟩
  left_inv σ := by cases σ; rfl
  right_inv _ := rfl

/-- A prefix in a uniform order is a uniform slice, including empty
and full prefixes. -/
theorem uniform_order_prefix {n k : ℕ} (hk : k ≤ n) (G : Row n → ℝ) :
    (𝔼 e : Equiv.Perm (Fin n), G (orderedPrefix e k)) = 𝔼 X ∈ slice n k, G X := by
  classical
  let X := initialSegment n k
  have hX : X ∈ slice n k := by
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    have he : X = Last.inside n k := rfl
    rw [he,Last.card_inside hk]
  have hmap (σ : Equiv.Perm (Fin n)) : orderedPrefix σ k = σ • X := by
    rw [orderedPrefix_map]
    ext x
    rw [mem_map_equiv,Last.mem_smul_iff]
    rfl
  have htrans (Y : Row n) (hY : Y ∈ slice n k) :
      ∃ e ∈ Last.sides n n, e • X = Y := by
    have hc : X.card = Y.card := (mem_powersetCard.mp hX).2.trans (mem_powersetCard.mp hY).2.symm
    have hbool (p : Bool) :
        (univ.filter fun x => decide (x ∈ X) = p).card =
          (univ.filter fun x => decide (x ∈ Y) = p).card := by
      cases p
      · simp only [decide_eq_false_iff_not]
        have h₁ : (univ.filter fun x => x ∉ X) = Xᶜ := by ext x; simp
        have h₂ : (univ.filter fun x => x ∉ Y) = Yᶜ := by ext x; simp
        rw [h₁,h₂,card_compl,card_compl,hc]
      · simp only [decide_eq_true_eq]
        change (univ.filter (· ∈ X)).card = (univ.filter (· ∈ Y)).card
        simp [filter_mem_eq_inter,hc]
    obtain ⟨e,he⟩ := Last.exists_perm (fun x => decide (x ∈ X)) (fun x => decide (x ∈ Y)) hbool
    refine ⟨e,(full_sides_equiv n).symm e |>.property,?_⟩
    ext x
    rw [Last.mem_smul_iff]
    have h := he (e.symm x)
    rw [e.apply_symm_apply x] at h
    exact (decide_eq_decide.mp h).symm
  have horb := Last.avg_orbit (n := n) (m := n)
    (fun σ _ Y hY => mem_powersetCard.mpr ⟨subset_univ _,(Last.card_smul' σ Y).trans
      (mem_powersetCard.mp hY).2⟩) hX htrans G
  change _ = 𝔼 X ∈ univ.powersetCard k, G X
  rw [← horb, Last.avg_eq, ← Fintype.expect_equiv (full_sides_equiv n)]
  exact fun σ => congrArg G (hmap σ.val).symm

end WindowRanks
