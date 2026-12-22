module

public import EH26.Half86.GraphJoin

/-! The partition entropies of the type code of a tree are sums over the
blocks of the tree. -/

@[expose] public section
namespace Half
open EH25.Opt Erdos838.Core
namespace Tr

/-- Sum over all blocks b of h (mass of b). -/
def bsum (n : Nat) (blk : Nat → Nat) (q : Nat → Rat) (h : Rat → Rat) : Rat :=
  total (List.range n) fun b => h (total (List.range n) fun x => if blk x = b then q x else 0)

theorem total_split (m n : Nat) (f : Nat → Rat) :
    total (List.range (m+n)) f = total (List.range m) f + total (List.range n) fun x => f (m+x) := by
  rw [List.range_add, total_append, total_map]

theorem mass_sum : ∀ T : Tr Lf, total (List.range T.size) (fun x => (T.get x).p) = T.mass
  | leaf a => by simp only [size, List.range_one, total_single, get, mass]
  | node s t l r => by
    rw [size, total_split, mass, ← mass_sum l, ← mass_sum r]
    refine congr (congrArg _ (total_congr' _ _ _ fun x hx => ?_)) (total_congr' _ _ _ fun x _ => ?_)
    · rw [get, if_pos (List.mem_range.mp hx)]
    · show (if l.size + x < l.size then _ else _ : Lf).p = _
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem bsum_blocks (h : Rat → Rat) (h0 : h 0 = 0) (j : Nat) (sg : Nat → Nat → Nat → Bool) :
    ∀ T : Tr Lf, T.Mono coarse →
      bsum T.size ((T.of coarse sg).block j) (fun x => (T.get x).p) h = total (T.blocks j) h
  | leaf a, _ => by
    simp only [bsum, size, List.range_one, total_single, blocks, get]
    rfl
  | node s t l r, m => by
    by_cases hj : s ≤ j
    · have z : ∀ x, ((node s t l r).of coarse sg).block j x = 0 :=
        fun x => block_zero j x fun i _ => Nat.le_trans (cuts_le m i) hj
      rw [blocks, if_pos hj, total_single, show l.mass + r.mass = (node s t l r).mass from rfl, ← mass_sum]
      unfold bsum
      simp only [z]
      obtain ⟨n, e⟩ : ∃ n, (node s t l r).size = n+1 := ⟨(node s t l r).size-1, by have := (node s t l r).size_pos; omega⟩
      rw [e, List.range_succ_eq_map, total, total_map, total_zero (List.range n), Rat.add_zero]
      · simp only [if_true]
      · intro b _
        rw [total_zero, h0]
        intro x _
        rw [if_neg (by omega)]
    · have p := l.size_pos
      have bl : ∀ x, x < l.size → ((node s t l r).of coarse sg).block j x = (l.of coarse sg).block j x :=
        fun x hx => block_congr j x fun i hi => cut_left (by omega)
      have br : ∀ x, ((node s t l r).of coarse sg).block j (l.size + x) = l.size + (r.of coarse sg).block j x := by
        intro x
        rw [Nat.add_comm, Nat.add_comm l.size]
        exact block_shift l.size j x p (by rw [cut_mid]; simp only [coarse]; omega) fun i _ => cut_right i
      have gl : ∀ x, x < l.size → (node s t l r).get x = l.get x := fun x hx => by rw [get, if_pos hx]
      have gr : ∀ x, (node s t l r).get (l.size + x) = r.get x := fun x => by
        rw [get, if_neg (by omega), Nat.add_sub_cancel_left]
      rw [blocks, if_neg hj, total_append, ← bsum_blocks h h0 j sg l m.2.2.1, ← bsum_blocks h h0 j sg r m.2.2.2]
      unfold bsum
      rw [size, total_split]
      refine congr (congrArg _ (total_congr' _ _ _ fun b hb => congrArg h ?_))
        (total_congr' _ _ _ fun b _ => congrArg h ?_)
      · have hb := List.mem_range.mp hb
        rw [total_split, total_zero (List.range r.size), Rat.add_zero]
        · exact total_congr' _ _ _ fun x hx => by
            dsimp only
            rw [bl x (List.mem_range.mp hx), gl x (List.mem_range.mp hx)]
        · intro x _
          rw [br, if_neg (by omega)]
      · rw [total_split, total_zero (List.range l.size), Rat.zero_add]
        · exact total_congr' _ _ _ fun x _ => by
            dsimp only
            rw [br, gr]
            by_cases q : (r.of coarse sg).block j x = b
            · rw [if_pos q, if_pos (by omega)]
            · rw [if_neg q, if_neg (by omega)]
        · intro x hx
          have hx := List.mem_range.mp hx
          have := Code.block_le (l.of coarse sg) j x
          rw [bl x hx, if_neg (by omega)]

theorem total_letters (L : Nat) (F : Option Nat → Rat) :
    total (padded (List.range L)) F = total (List.range (L+1)) fun x => F (Code.letter x) := by
  rw [total_padded, List.range_succ_eq_map, total, total_map]
  rfl

theorem letter_inj {x y : Nat} : Code.letter x = Code.letter y ↔ x = y := by
  constructor
  · intro h
    have := congrArg Code.rank h
    rwa [Code.rank_letter, Code.rank_letter] at this
  · exact congrArg _

/-- Mass of the letter with index a in the menu, that is of leaf a+1. -/
def law (T : Tr Lf) (a : Nat) : Rat := if a < T.size - 1 then (T.get (a+1)).p else 0

theorem law_total (T : Tr Lf) (h : T.mass = 1) :
    (T.get 0).p + total (List.range (T.size-1)) T.law = 1 := by
  rw [← h, ← mass_sum]
  have p := T.size_pos
  obtain ⟨n, e⟩ : ∃ n, T.size = n+1 := ⟨T.size-1, by omega⟩
  rw [e, List.range_succ_eq_map, total, total_map, Nat.add_sub_cancel]
  refine congrArg _ (total_congr' _ _ _ fun x hx => ?_)
  rw [law, if_pos (by have := List.mem_range.mp hx; omega)]

theorem pad_law (T : Tr Lf) (h : T.mass = 1) (x : Nat) (hx : x < T.size) :
    pad (List.range (T.size-1)) T.law (Code.letter x) = (T.get x).p := by
  cases x with
  | zero => have := law_total T h; show 1 - _ = _; grind
  | succ a => show T.law a = _; rw [law, if_pos (by omega)]

theorem partition_bsum (T : Tr Lf) (hm : T.mass = 1) (h : Rat → Rat) (g : Option Nat → Option Nat)
    (blk : Nat → Nat) (hg : ∀ x < T.size, g (Code.letter x) = Code.letter (blk x)) :
    partitionH (List.range (T.size-1)) (padded (List.range (T.size-1))) g h T.law =
      bsum T.size blk (fun x => (T.get x).p) h := by
  have p := T.size_pos
  unfold partitionH entropy merge bsum
  rw [total_letters, show T.size - 1 + 1 = T.size by omega]
  refine total_congr' _ _ _ fun b _ => congrArg h ?_
  rw [total_letters, show T.size - 1 + 1 = T.size by omega]
  refine total_congr' _ _ _ fun x hx => ?_
  have hx := List.mem_range.mp hx
  simp only [hg x hx, letter_inj, pad_law T hm x hx]

variable {L b : Nat}

theorem prior_blocks {T : Tr Lf} (w : T.Wf Lf.c L b) (hm : T.mass = 1) (h : Rat → Rat) (h0 : h 0 = 0)
    (j : Nat) :
    partitionH (List.range (T.size-1)) (padded (List.range (T.size-1))) (T.code.prior j) h T.law =
      total (T.blocks j) h := by
  rw [partition_bsum T hm h _ (T.code.block j) fun x _ => by rw [Code.prior, Code.rank_letter]]
  exact bsum_blocks h h0 j _ T w.mono

theorem final_blocks {T : Tr Lf} (w : T.Wf Lf.c L b) (hm : T.mass = 1) (h : Rat → Rat) (h0 : h 0 = 0) :
    partitionH (List.range (T.size-1)) (padded (List.range (T.size-1))) id h T.law =
      total (T.blocks 0) h := by
  rw [partition_bsum T hm h _ (T.code.block 0) fun x hx => ?_]
  · exact bsum_blocks h h0 0 _ T w.mono
  · cases x with
    | zero => rfl
    | succ x =>
      rw [Code.block, if_pos (by have := (w.cut_range x (by omega)).1; exact this)]
      rfl

end Tr
end Half
