module
public import AsymmetricCovering.Web

/-! Exact formulas for both types of initial degree. -/
@[expose] public section
namespace AsymmetricCovering.Web
open Finset
open scoped Classical
noncomputable section
variable {X A L W : Type} [Fintype A] [Fintype X] [Fintype W] [DecidableEq A]
  [DecidableEq X] [DecidableEq W] [DecidableEq L] (G : Web X A L)
variable {B U : Type} (d : ℕ) (read : X → W → Finset B)
    (live : (B → U) → Finset (Vertex X A L W))
    (ht : ∀ x w t t', (∀ b ∈ read x w, t b = t' b) →
      (G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t ↔
        G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t'))
    (t : B → U)

def eligible (x : X) (w : W) := G.tile (p := pad X W d) (.inl (x,w)) ⊆ live t

theorem star_iff (e : Edge X W (pad X W d)) (v : Vertex X A L W) :
    e ∈ ((G.offers d read live ht).board univ (live t) t).star v ↔
      G.tile e ⊆ live t ∧ v ∈ G.tile e := by
  rw [Board.star,mem_filter,Offers.board]
  dsimp only
  rw [mem_filter]
  change (_ ∧ (∃ x w, e = Sum.inl (x,w)) ∧ _) ∧ _ ↔ _
  constructor
  · exact fun h => ⟨h.1.2.2,h.2⟩
  · rintro ⟨he,hv⟩
    rcases e with ⟨x,w⟩|i
    · exact ⟨⟨mem_univ _,⟨x,w,rfl⟩,he⟩,hv⟩
    · simp [tile] at hv

theorem initial_point (x : X) :
    ((G.offers d read live ht).board univ (live t) t).deg (.inl x) =
      ∑ w : W, if G.eligible d live t x w then (1:ℝ) else 0 := by
  let f : W → Edge X W (pad X W d) := fun w => .inl (x,w)
  have eq : ((G.offers d read live ht).board univ (live t) t).star (.inl x) =
      (univ.filter (G.eligible d live t x)).image f := by
    ext e
    rw [star_iff]
    rcases e with ⟨y,w⟩|i
    · rw [point]
      by_cases he : x = y
      · subst y
        simp [f,eligible]
      · simp [he,f]
    · simp [tile,f]
  rw [sum_boole,Board.deg,eq,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)

theorem initial_line (w : W) (a : A) (l : L) :
    ((G.offers d read live ht).board univ (live t) t).deg (.inr (w,a,l)) =
      ∑ x ∈ univ.filter (fun x => G.line a x = l),
        if G.eligible d live t x w then (1:ℝ) else 0 := by
  let f : X → Edge X W (pad X W d) := fun x => .inl (x,w)
  have eq : ((G.offers d read live ht).board univ (live t) t).star (.inr (w,a,l)) =
      ((univ.filter fun x => G.line a x = l).filter fun x => G.eligible d live t x w).image f := by
    ext e
    rw [star_iff]
    rcases e with ⟨y,u⟩|i
    · rw [on_line]
      by_cases he : w = u
      · subst u
        simp [f,eligible,eq_comm,and_comm]
      · simp [he,f]
    · simp [tile,f]
  rw [sum_boole,Board.deg,eq,card_image_of_injective]
  exact fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)

end
end AsymmetricCovering.Web
