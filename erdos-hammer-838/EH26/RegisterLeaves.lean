module

public import EH26.RegisterProcess

/-! In a compiled tree the mass of a leaf is determined by its
trajectory: ordinary draws contribute 1 and splits contribute the
conditional probability of the selected child. -/

@[expose] public section
namespace EH26.Registers
open Erdos838.Core Erdos838.Extraction EH25.Geo
variable {X : Type}

def flag (b : Bool) : Rat := if b then 1 else 0

def light (L : Law X) (r : Rat) := total L.atoms (fun x => if x.2 < r then x.2 else 0)

theorem light_bound (L : Law X) {r : Rat} (hr : 0 ≤ r) {B : Nat} (few : L.atoms.length ≤ B) :
    light L r ≤ (B:Rat)*r := by
  have h := total_le L.atoms (fun x => if x.2 < r then x.2 else 0) (fun _ => r)
    (fun _ _ => by split <;> grind)
  rw [total_const] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few) hr)

namespace Process

def odds : List (Test X) → (xs : List X) → 0 < xs.length → X → Rat
  | [], _, _, _ => 1
  | t::ts, xs, h, x =>
    let l := xs.filter t.take
    let r := xs.filter (fun y => !t.take y)
    if hl : 0 < l.length then
      if hr : 0 < r.length then
        let c := coin l.length r.length hl hr
        if t.take x then (if t.branch then c.p else 1)*odds ts l hl x
        else (if t.branch then c.q else 1)*odds ts r hr x
      else odds ts l hl x
    else odds ts xs h x

private theorem step {l r : Process X} {c : Coin} {T : Law X} {x : X} {w : Rat}
    {b : Bool} (tree : Occurs (node b c l r).trees T) (leaf : (x,w) ∈ T.atoms) :
    (∃ S p, Occurs l.trees S ∧ (x,p) ∈ S.atoms ∧ w = (if b then c.p else 1)*p) ∨
    (∃ S p, Occurs r.trees S ∧ (x,p) ∈ S.atoms ∧ w = (if b then c.q else 1)*p) := by
  cases b with
  | false =>
    rcases c.mix_occurs.mp tree with h|h
    · exact Or.inl ⟨_,_,h,leaf,by simp⟩
    · exact Or.inr ⟨_,_,h,leaf,by simp⟩
  | true =>
    obtain ⟨L,hL,M,hM,rfl⟩ := (independent_occurs l.trees r.trees c.mix).mp tree
    rcases List.mem_append.mp leaf with h|h
    · obtain ⟨⟨y,p⟩,hy,e⟩ := List.mem_map.mp h
      cases e
      exact Or.inl ⟨_,_,hL,hy,rfl⟩
    · obtain ⟨⟨y,p⟩,hy,e⟩ := List.mem_map.mp h
      cases e
      exact Or.inr ⟨_,_,hM,hy,rfl⟩

theorem leaf (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    {T : Law X} (tree : Occurs (compile ts xs h).trees T)
    {x : X} {w : Rat} (mem : (x,w) ∈ T.atoms) :
    x ∈ xs ∧ w = odds ts xs h x := by
  induction ts generalizing xs T w with
  | nil =>
    rw [compile,trees,independent_occurs] at tree
    obtain ⟨y,⟨p,hy⟩,_,_,rfl⟩ := tree
    obtain ⟨z,hz,e⟩ := List.mem_map.mp hy
    cases e
    simp only [point,List.mem_singleton,Prod.mk.injEq] at mem
    exact ⟨mem.1.symm ▸ hz,mem.2⟩
  | cons t ts ih =>
    rw [compile] at tree
    rw [odds]
    dsimp only at tree
    split at tree
    · rename_i hl
      rw [dif_pos hl]
      split at tree
      · rename_i hr
        rw [dif_pos hr]
        rcases step tree mem with ⟨S,p,u,v,z⟩|⟨S,p,u,v,z⟩
        · obtain ⟨i,j⟩ := ih _ _ u v
          obtain ⟨k,m⟩ := List.mem_filter.mp i
          exact ⟨k,by rw [if_pos m,← j,z]⟩
        · obtain ⟨i,j⟩ := ih _ _ u v
          obtain ⟨k,m⟩ := List.mem_filter.mp i
          have n : ¬ t.take x = true := by simp at m; simp [m]
          exact ⟨k,by rw [if_neg n,← j,z]⟩
      · rename_i hr
        rw [dif_neg hr]
        obtain ⟨i,j⟩ := ih _ _ tree mem
        exact ⟨(List.mem_filter.mp i).1,j⟩
    · rename_i hl
      rw [dif_neg hl]
      exact ih _ _ tree mem

theorem small_leaves (ts : List (Test X)) (xs : List X) (h : 0 < xs.length)
    {B : Nat} (few : ∀ T, Occurs (compile ts xs h).trees T → T.atoms.length ≤ B)
    {r : Rat} (hr : 0 ≤ r) :
    (empirical xs h).mean (fun x => flag (decide (odds ts xs h x < r))) ≤ (B:Rat)*r := by
  rw [← compiled ts,← marginal,← (compile ts xs h).trees.constant ((B:Rat)*r)]
  apply mono
  intro T ht
  apply Rat.le_trans _ (light_bound T hr (few T ht))
  rw [Law.mean,sum_total]
  apply total_le
  rintro ⟨x,w⟩ hw
  obtain ⟨_,e⟩ := leaf ts xs h ht hw
  simp only [flag,decide_eq_true_eq,← e]
  split <;> simp [Rat.le_refl]

end Process
end EH26.Registers
