module

public import InducedPlanar.Spokes
public import InducedPlanar.SplitBits

@[expose] public section

open List SimpleGraph Replay

namespace PlanarTuran

private theorem seen_at (l : List ℕ) (s j : ℕ) :
    (l.foldl (fun m a => m ||| bit a) s).testBit j = true ↔
      s.testBit j = true ∨ j ∈ l := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true,bit_at,decide_eq_true_eq,mem_cons]
    grind

theorem hasBit (s a : ℕ) : (s &&& bit a != 0) = true ↔ s.testBit a = true := by
  simp only [bne_iff_ne]
  constructor
  · intro h
    by_contra he
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,bit_at]
    by_cases ha : a = j
    · subst j; simp [Bool.eq_false_iff.mpr he]
    simp [ha]
  · intro h e
    have := congrArg (fun r => r.testBit a) e
    simp [h] at this

structure Decoded (n g v : ℕ) (r : List ℕ) : Prop where
  nodup : r.Nodup
  range : ∀ a ∈ r, a < n
  avoid : v ∉ r
  contains : ∀ i, (row g v).testBit i → i ∈ r
  cycle : Forall₂ (fun a b => (row g a).testBit b = true) r (r.drop 1 ++ r.take 1)
  bound : row g v < 2^n

theorem decode {n g v r} (h : rimOK n g v r = true) : Decoded n g v r := by
  let s := r.foldl (fun m a => m ||| bit a) 0
  have hs (a) : s.testBit a = true ↔ a ∈ r := by simpa [s] using seen_at r 0 a
  simp only [rimOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hd,hlt⟩,hn⟩,hc⟩,he⟩ := h
  change s < bit n at hlt
  rw [bit,Nat.shiftLeft_eq,Nat.one_mul] at hlt
  refine ⟨hd,?_,?_,?_,?_,?_⟩
  · intro a ha
    by_contra! e
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (below hlt e)).symm.trans ((hs a).mpr ha))
  · intro hv
    have := (hasBit s v).mpr ((hs v).mpr hv)
    exact (bne_iff_ne.mp this) hn
  · intro i hi
    apply (hs i).mp
    have heq := congrArg (fun r => r.testBit i) hc
    change (s &&& row g v).testBit i = (row g v).testBit i at heq
    simpa [hi] using heq
  · rw [forall₂_iff_zip]
    refine ⟨by simp; omega,?_⟩
    intro a b hab
    exact (hasBit _ _).mp (he (a,b) hab)
  · have hle : row g v ≤ s := hc ▸ (show s &&& row g v ≤ s from Nat.and_le_left)
    exact hle.trans_lt hlt

theorem all_rims {n g P r} (h : AllSplits P n g 0 r) (i : ℕ) (hi : i < n) :
    ∃ l xs, Decoded n g i l ∧ xs = l.filter (fun a => row g i &&& bit a != 0) ∧
    3 ≤ xs.length ∧ Rotations P n (eraseAt g i) i (row g i) xs.length xs xs.length := by
  suffices ∀ k ≤ i, AllSplits P n g k r → _ from this 0 (by omega) h
  clear h
  induction r with
  | nil =>
    intro k hk e
    change k = n at e
    omega
  | cons a r ih =>
    intro k hk e
    rw [AllSplits] at e
    by_cases eq : k = i
    · subst k
      exact ⟨a,_,decode e.1,rfl,e.2.1,e.2.2.1⟩
    exact ih (k+1) (by omega) e.2.2.2

theorem valid_of_table {n g P r} {V : Type} {G : SimpleGraph V}
    (hn : n < 20) (hb : g < 2^(32*n)) (h : AllSplits P n g 0 r)
    (hr : Represents G n g) : Valid n g := by
  obtain ⟨f,hf⟩ := hr
  refine ⟨hn,hb,fun i hi => ?_,?_,?_⟩
  · obtain ⟨_,_,d,_⟩ := all_rims h i hi
    exact d.bound
  · intro i hi j hj
    apply Bool.eq_iff_iff.mpr
    exact (hf ⟨i,hi⟩ ⟨j,hj⟩).symm.trans (Iff.trans ⟨Adj.symm,Adj.symm⟩ (hf ⟨j,hj⟩ ⟨i,hi⟩))
  · intro i hi
    exact Bool.eq_false_iff.mpr (fun e => (show G.Adj _ _ from
      (hf ⟨i,hi⟩ ⟨i,hi⟩).mpr e).ne rfl)

end PlanarTuran
