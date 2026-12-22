module

public import EH26.MarkerDecay

/-! Sampling with bounded descriptions. No union over a domain of
real parameters, or over all possible choices of the actual piece,
is needed. This isolates the geometric format hypothesis. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Marker
open Erdos838.Core EH25.Geo

variable {A D : Type}

theorem short_length (d : Nat) (xs : List A) : (short d xs).length ≤ (xs.length+1)^d := by
  induction xs generalizing d with
  | nil => simp [short]
  | cons x xs ih =>
    cases d with
    | zero => simpa only [short,List.append_nil,Nat.pow_zero] using ih 0
    | succ d =>
      rw [short,List.length_append,List.length_map,List.length_cons]
      apply Nat.le_trans (Nat.add_le_add (ih (d+1)) (ih d))
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)

namespace Dist

variable (L : Dist A) (hit : A → D → Prop) (ε : Rat)

theorem simultaneous (pos : 0 ≤ ε) (small : ε ≤ 1) (n d : Nat) (rs : List (List A → D))
    (room : (rs.length:Rat)*decay ε n d < 1) :
    ∃ xs, xs.length = n ∧ xs ⊆ L.atoms ∧ ∀ r ∈ rs, ∀ ys ∈ short d xs,
      (∀ a ∈ xs, ¬hit a (r ys)) → L.rate hit (r ys) ≤ ε := by
  let f := fun xs r => L.cost hit ε d r xs
  have bound : L.draw n (fun xs => total rs (f xs)) < 1 := by
    rw [L.draw_sum]
    have a := total_mono_bound rs (fun r => L.draw n (fun xs => f xs r)) (decay ε n d)
      (fun r _ => L.estimate hit ε pos small n d r)
    exact Rat.not_le.mp fun h => Rat.not_le.mpr room (Rat.le_trans h a)
  obtain ⟨xs,len,sub,good⟩ := L.choose n _ bound
  refine ⟨xs,len,sub,?_⟩
  intro r hr ys hy quiet
  apply Rat.not_lt.mp
  intro heavy
  have nn (v : List A → D) (_ : v ∈ rs) : 0 ≤ f xs v :=
    total_nonneg _ _ (fun _ _ => flag_nn _)
  have u := Cutting.item_le nn hr
  have a : flagOf (L.Failed hit ε xs (r ys)) ≤ f xs r :=
    Cutting.item_le (w:=fun y => flagOf (L.Failed hit ε xs (r y))) (fun _ _ => flag_nn _) hy
  rw [flag_hit (show L.Failed hit ε xs (r ys) from ⟨heavy,quiet⟩)] at a
  exact Rat.not_le.mpr good (Rat.le_trans a u)

end Dist

/-- A bounded list of decoding rules suffices to describe a cover
by pieces on which all sampled predicates are constant. Each rule
may use up to d sampled entries in their original order. -/
def Described (L : Dist A) (hit : A → D → Prop) (U : D → D → Prop)
    (n d : Nat) (rs : List (List A → D)) :=
  ∀ xs, List.length xs = n → xs ⊆ L.atoms → ∀ y, ∃ r ∈ rs, ∃ zs,
    zs.Sublist xs ∧ zs.length ≤ d ∧ U (r zs) y ∧ ∀ a ∈ xs, ¬hit a (r zs)

structure Cover (U : D → D → Prop) (good : D → Prop) (m : Nat) where
  book : List D
  length : book.length ≤ m
  covers : ∀ y, ∃ z ∈ book, U z y
  rare : ∀ z ∈ book, good z

theorem cut {L : Dist A} {hit : A → D → Prop} {U : D → D → Prop}
    {n d : Nat} {rs : List (List A → D)} {ε : Rat}
    (desc : Described L hit U n d rs) (pos : 0 ≤ ε) (small : ε ≤ 1)
    (room : (rs.length:Rat)*decay ε n d < 1) :
    Nonempty (Cover U (fun z => L.rate hit z ≤ ε) (rs.length*(n+1)^d)) := by
  classical
  obtain ⟨xs,len,sub,safe⟩ := L.simultaneous hit ε pos small n d rs room
  let raw := grid rs (short d xs) (fun r zs => r zs)
  let book := raw.filter fun z => decide (∀ a ∈ xs, ¬hit a z)
  refine ⟨⟨book,?_,?_,?_⟩⟩
  · apply Nat.le_trans (List.length_filter_le ..)
    unfold raw
    rw [grid_len,← len]
    exact Nat.mul_le_mul_left _ (short_length d xs)
  · intro y
    obtain ⟨r,hr,zs,s,h,u,quiet⟩ := desc xs len sub y
    refine ⟨r zs,List.mem_filter.mpr ⟨?_,decide_eq_true quiet⟩,u⟩
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨zs,short_mem s h,rfl⟩⟩
  · intro z hz
    obtain ⟨h,q⟩ := List.mem_filter.mp hz
    obtain ⟨r,hr,e⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp e
    exact safe _ hr _ hy (of_decide_eq_true q)

end EH26.Geo.Words.Game.Marker
