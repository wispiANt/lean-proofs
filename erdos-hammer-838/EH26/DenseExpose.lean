module

public import EH26.DenseContext

/-! Expose the completed sibling trees, then average over the
continuation selected by mass. There is no dependence on tree depth. -/

@[expose] public section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process Laws
variable {X : Type} {b : Rat} {f : Law X → X → Rat}

theorem split_bound (c : Coin) (L R : Process X)
    (u : ∀ M, Occurs R.trees M → weighted L (fun T => f (c.mix T M)) ≤ b)
    (v : ∀ T, Occurs L.trees T → weighted R (fun M => f (c.mix T M)) ≤ b) :
    weighted (.split c L R) f ≤ b := by
  rw [weighted,trees,independent_mean]
  simp only [Coin.mix_mean,Law.add,Law.scale]
  apply c.bound
  · rw [exchange]
    conv => rhs; rw [← R.trees.constant b]
    exact mono R.trees u
  · conv => rhs; rw [← L.trees.constant b]
    exact mono L.trees v

theorem expose {ts us : List (Test X)} {xs : List X} {h : 0 < xs.length}
    (u : Uniform ts us xs h f b) : weighted (compile (ts++us) xs h) f ≤ b := by
  induction ts generalizing xs f with
  | nil => exact no_prefix u
  | cons t ts ih =>
    let l := xs.filter t.take
    let r := xs.filter fun x => !t.take x
    have left : ∀ x ∈ l, pool [t] xs x = l := by
      intro x hx
      simp [l,pool,Process.agrees,(List.mem_filter.mp hx).2]
    have right : ∀ x ∈ r, pool [t] xs x = r := by
      intro x hx
      have e : t.take x = false := by simpa using (List.mem_filter.mp hx).2
      simp [r,pool,Process.agrees,e]
    have sl : l ⊆ xs := List.filter_sublist.subset
    have sr : r ⊆ xs := List.filter_sublist.subset
    rw [List.cons_append,compile]
    dsimp only
    split
    · rename_i hl
      split
      · rename_i hr
        unfold node
        split
        · rename_i br
          apply split_bound
          · intro M hm
            apply ih
            refine descend u left sl _ ?_ ?_
            · intro T ht
              rw [List.cons_append,compile,dif_pos hl,dif_pos hr,node,if_pos br,trees,
                independent_occurs]
              exact ⟨T,ht,M,hm,rfl⟩
            · intro T A y e
              rw [Coin.mix_occurs,Coin.mix_occurs,e]
          · intro T ht
            apply ih
            refine descend u right sr _ ?_ ?_
            · intro M hm
              rw [List.cons_append,compile,dif_pos hl,dif_pos hr,node,if_pos br,trees,
                independent_occurs]
              exact ⟨T,ht,M,hm,rfl⟩
            · intro M A y e
              rw [Coin.mix_occurs,Coin.mix_occurs,e]
        · rename_i br
          rw [weighted,trees,Coin.mix_mean]
          apply Coin.bound
          · apply ih
            refine descend u left sl id ?_ (fun _ _ _ e => e)
            intro T ht
            rw [List.cons_append,compile,dif_pos hl,dif_pos hr,node,if_neg br,trees,Coin.mix_occurs]
            exact .inl ht
          · apply ih
            refine descend u right sr id ?_ (fun _ _ _ e => e)
            intro T ht
            rw [List.cons_append,compile,dif_pos hl,dif_pos hr,node,if_neg br,trees,Coin.mix_occurs]
            exact .inr ht
      · rename_i hr
        apply ih
        refine descend u left sl id ?_ (fun _ _ _ e => e)
        intro T ht
        rw [List.cons_append,compile,dif_pos hl,dif_neg hr]
        exact ht
    · rename_i hl
      have e : r = xs := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp only [Bool.not_eq_true']
        exact Bool.eq_false_iff.mpr (fun h => hl
          (List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,h⟩)))
      rw [e] at right
      apply ih
      refine descend u right (List.Subset.refl _) id ?_ (fun _ _ _ e => e)
      intro T ht
      rw [List.cons_append,compile,dif_neg hl]
      exact ht

end EH26.Dense
