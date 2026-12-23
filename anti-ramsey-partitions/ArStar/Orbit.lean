module

public import ArStar.Arc
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public section

/-! Averaging over permutations. -/

namespace ArStar

open Finset Pointwise

/-- Average over a transitive orbit. -/
lemma orbit_sum {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] (𝒯 : Finset Ω)
    (hcl : ∀ σ : G, ∀ ω ∈ 𝒯, σ • ω ∈ 𝒯) (htr : ∀ ω ∈ 𝒯, ∀ ω' ∈ 𝒯, ∃ σ : G, σ • ω = ω')
    (g : Ω → ℚ) {ω₀ : Ω} (h₀ : ω₀ ∈ 𝒯) :
    (𝒯.card : ℚ) * ∑ σ : G, g (σ • ω₀) = Fintype.card G * ∑ ω ∈ 𝒯, g ω := by
  have h1 : ∀ ω ∈ 𝒯, ∑ σ : G, g (σ • ω) = ∑ σ : G, g (σ • ω₀) := by
    intro ω hω
    obtain ⟨τ, rfl⟩ := htr ω₀ h₀ ω hω
    simp only [smul_smul]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl
  have h2 : ∀ σ : G, ∑ ω ∈ 𝒯, g (σ • ω) = ∑ ω ∈ 𝒯, g ω := by
    intro σ
    refine sum_nbij' (fun ω => σ • ω) (fun ω => σ⁻¹ • ω) (hcl σ) (hcl σ⁻¹) ?_ ?_ ?_ <;>
      intro ω _ <;> simp
  calc (𝒯.card : ℚ) * ∑ σ : G, g (σ • ω₀) = ∑ ω ∈ 𝒯, ∑ σ : G, g (σ • ω) := by
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    _ = ∑ σ : G, ∑ ω ∈ 𝒯, g (σ • ω) := sum_comm
    _ = _ := by rw [sum_congr rfl fun σ _ => h2 σ, sum_const, nsmul_eq_mul, card_univ]

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma exists_perm_pair {R E R' E' : Finset W} (hd : Disjoint R E) (hd' : Disjoint R' E')
    (h1 : R.card = R'.card) (h2 : E.card = E'.card) :
    ∃ σ : Equiv.Perm W, σ • R = R' ∧ σ • E = E' := by
  let f : W → Bool × Bool := fun x => (decide (x ∈ R), decide (x ∈ E))
  let f' : W → Bool × Bool := fun x => (decide (x ∈ R'), decide (x ∈ E'))
  have hc : ∀ (R E : Finset W), Disjoint R E → ∀ c : Bool × Bool,
      Fintype.card {x // ((decide (x ∈ R), decide (x ∈ E)) : Bool × Bool) = c} =
        match c with
        | (true, true) => 0
        | (true, false) => R.card
        | (false, true) => E.card
        | (false, false) => Fintype.card W - (R.card + E.card) := by
    intro R E hd c
    rw [Fintype.card_subtype]
    rw [Finset.disjoint_left] at hd
    rcases c with ⟨_ | _, _ | _⟩ <;> simp only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not]
    · rw [← card_union_of_disjoint (Finset.disjoint_left.2 hd), ← card_compl]
      congr 1; ext x; simp
    · congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun h' => hd h' h, h⟩⟩
    · congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, hd h⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ h; exact hd h.1 h.2
  have he : ∀ c : Bool × Bool, Nonempty ({x // f x = c} ≃ {x // f' x = c}) := by
    intro c
    refine Fintype.card_eq.1 ?_
    rw [hc R E hd c, hc R' E' hd' c, h1, h2]
  let σ : Equiv.Perm W := Equiv.ofFiberEquiv fun c => (he c).some
  have hσ : ∀ x, f' (σ x) = f x := fun x => Equiv.ofFiberEquiv_map _ x
  refine ⟨σ, ?_, ?_⟩
  · refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset, h1])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.1 hy
    have := congrArg Prod.fst (hσ x)
    simp only [f, f', decide_eq_decide] at this
    exact this.2 hx
  · refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset, h2])
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.1 hy
    have := congrArg Prod.snd (hσ x)
    simp only [f, f', decide_eq_decide] at this
    exact this.2 hx

lemma sum_perm_set (g : Finset W → ℚ) (S : Finset W) :
    ((Fintype.card W).choose S.card : ℚ) * ∑ σ : Equiv.Perm W, g (σ • S) =
      (Fintype.card W).factorial * ∑ T ∈ powersetCard S.card univ, g T := by
  have := orbit_sum (G := Equiv.Perm W) (powersetCard S.card (univ : Finset W))
    (fun σ ω h => by simp only [mem_powersetCard, subset_univ, true_and] at h ⊢; rw [card_smul_finset, h])
    (fun ω h ω' h' => by
      simp only [mem_powersetCard, subset_univ, true_and] at h h'
      obtain ⟨σ, h, -⟩ := exists_perm_pair (disjoint_empty_right ω) (disjoint_empty_right ω')
        (h.trans h'.symm) rfl
      exact ⟨σ, h⟩) g (ω₀ := S) (by simp)
  rwa [card_powersetCard, card_univ, Fintype.card_perm] at this

end ArStar
