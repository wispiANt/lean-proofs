module

public import Spanning.MinimalSide
public import Spanning.TightRepair
public import Spanning.ManyHeads

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {s F : List (Fin n)} {X : Fin n → Prop}
  {x y : Fin n}

/-- The score counts two-step detours outside the separator. -/
theorem cut_score (m : Minimum T D) (cut : Sep T s X)
    (xs : x ∉ s) (ax : X x) (ys : y ∉ s) (ny : ¬ X y) (yx : D y x)
    (Z : List (Fin n)) (nz : Z.Nodup) (hit : ∀ z ∈ Z, z ∈ s ∧ T z y) :
    (winsIn T s X x).length + (lossesIn T s X y).length + Z.length ≤ s.length := by
  let P := winsIn T s X x
  let Q := lossesIn T s X y
  have np : P.Nodup := (List.nodup_finRange n).filter _
  have nq : Q.Nodup := (List.nodup_finRange n).filter _
  have wp (a) : a ∈ P ↔ a ∉ s ∧ X a ∧ T x a := win_mem
  have lq (b) : b ∈ Q ↔ b ∉ s ∧ ¬ X b ∧ T b y := loss_mem
  have nd : (P ++ Q).Nodup := by
    refine List.nodup_append.mpr ⟨np,nq,?_⟩
    intro a ha b hb eq
    subst b
    exact ((lq a).mp hb).2.1 ((wp a).mp ha).2.1
  have short (l) (hl : l ∈ P ++ Q) : l ∉ s ∧ T x l ∧ T l y := by
    rcases List.mem_append.mp hl with p|q
    · obtain ⟨ls,al,xl⟩ := (wp l).mp p
      exact ⟨ls,xl,cut l y ls ys al ny⟩
    · obtain ⟨ls,nl,ly⟩ := (lq l).mp q
      exact ⟨ls,cut x l xs ls ax nl,ly⟩
  simpa only [List.length_append] using (flex_gap m cut xs ax ys ny yx _ nd short Z nz hit).1

end Spanning
