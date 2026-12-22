module

public import EH26.SpliceTails

/-! Given a retained chain, list the candidate inputs for one direction.
The guard handles arbitrary lists, including those that miss one of the halves. -/

@[expose] public section
namespace EH26.Splice
open EH26.Geo Erdos838.Geometry EH25.Geo.Cutting
open EH26.Alt (val)

variable {xs a b A B S T L R : List Point} {d : Dir} {u v : Point}

noncomputable def restoreFrom (xs : List Point) (d : Dir) (L R : List Point) :=
  let t := val d (last L) (first R)
  pairs (fun S E => (L++S, E.reverse ++ R.tail))
    (tails xs d (last L) t) (ends xs d (first R) t)

open Classical in
noncomputable def decode (xs a b : List Point) (d : Dir) (l : List Point) :=
  let L := keep (· ∈ a) l
  let R := keep (· ∈ b) l
  if last L ∈ a ∧ first R ∈ b then restoreFrom xs d L R else []

theorem decode_bound (h : Valid xs) (ab : (a++b).Sublist xs)
    {s : Nat} (g : ClosePairs (heights xs .cup) (heights xs .cap) s (a++b))
    (d : Dir) (l : List Point) :
    (decode xs a b d l).length ≤ count xs d * 2^s := by
  let u := last (keep (· ∈ a) l)
  let v := first (keep (· ∈ b) l)
  unfold decode
  dsimp only
  split
  · next both =>
      have hu : u ∈ a := both.1
      have hv : v ∈ b := both.2
      have uv := (List.pairwise_append.mp (h.sub ab).order).2.2 u hu v hv
      have m : u ∈ a++b := List.mem_append.mpr (.inl hu)
      have w := g u m v (List.mem_append.mpr (.inr hv)) uv
      unfold restoreFrom
      rw [length_pairs]
      exact lost_bound h d u v (ab.subset m) (by cases d; exact w.1; exact w.2)
  · exact Nat.zero_le _

theorem read_halves (o : Ordered (a++b)) (left : L ⊆ a) (right : R ⊆ b) :
    keep (· ∈ a) (L++R) = L ∧ keep (· ∈ b) (L++R) = R := by
  have sep := (List.pairwise_append.mp o).2.2
  have x : ∀ p ∈ L, p ∈ a := fun _ hp => left hp
  have y : ∀ p ∈ R, p ∈ b := fun _ hp => right hp
  have z : ∀ p ∈ L, p ∉ b := fun p hp k => Rat.lt_irrefl (sep p (x p hp) p k)
  have w : ∀ p ∈ R, p ∉ a := fun p hp k => Rat.lt_irrefl (sep p k p (y p hp))
  rw [keep_join L R,keep_join L R,keep_all x,keep_all y,keep_none z,keep_none w]
  simp

theorem decode_mem (o : Ordered (a++b)) (left : A++[u] ⊆ a) (right : v::B ⊆ b)
    (tail : S ∈ tails xs d u (val d u v)) (head : v::T.reverse ∈ ends xs d v (val d u v)) :
    (A++u::S,T++v::B) ∈ decode xs a b d ((A++[u])++(v::B)) := by
  obtain ⟨l,r⟩ := read_halves o left right
  have hu : u ∈ a := left (by simp)
  have hv : v ∈ b := right (by simp)
  have k : last (A++[u]) = u := by simp [last,first]
  unfold decode
  dsimp only
  rw [l,r,if_pos (by rw [k]; exact ⟨hu,hv⟩)]
  unfold restoreFrom
  dsimp only
  rw [k]
  apply List.mem_flatMap.mpr
  exact ⟨S,tail,List.mem_map.mpr ⟨v::T.reverse,head,by simp⟩⟩

end EH26.Splice
