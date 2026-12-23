module

public import InducedPlanar.Coverage

@[expose] public section

open Replay SimpleGraph

namespace PlanarTuran

theorem at_row (g i : Nat) {j : Nat} (hj : j < 32) :
    (row g i).testBit j = g.testBit (32*i+j) := by
  unfold row
  rw [show (0xffffffff : Nat) = 2^32 - 1 by decide]
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  simp [hj]

theorem axis (i j : Nat) (hi : i < 20) (hj : j < 32) :
    columnMask.testBit (32*i+j) = decide (j = 0) := by
  have h : ∀ a : Fin 20, ∀ b : Fin 32,
      columnMask.testBit (32*a.val+b.val) = decide (b.val = 0) := by decide +kernel
  exact h ⟨i,hi⟩ ⟨j,hj⟩

private theorem found (g p k a : Nat) : (permute g p k).1.testBit a = true ↔
    ∃ i < k, get p i = a := by
  induction k with
  | zero => simp [permute]
  | succ k ih =>
    simp only [permute, Nat.testBit_or, Bool.or_eq_true, ih, bit, Nat.shiftLeft_eq,
      Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun ⟨i,hi,he⟩ => ⟨i,by omega,he⟩)
      (fun he => ⟨k,by omega,he⟩),fun ⟨i,hi,he⟩ => by
        by_cases h : i = k
        · exact .inr (h ▸ he)
        · exact .inl ⟨i,by omega,he⟩⟩

private theorem rows (g p k i j : Nat) (hj : j < 32) :
    (permute g p k).2.1.testBit (32*i+j) =
      (decide (i < k) && g.testBit (32*get p i+j)) := by
  induction k with
  | zero => simp [permute]
  | succ k ih =>
    simp only [permute,Nat.testBit_or,ih,Nat.testBit_shiftLeft,row,Nat.testBit_and,
      Nat.testBit_shiftRight,show (0xffffffff : Nat) = 2^32 - 1 by decide,
      Nat.testBit_two_pow_sub_one]
    rcases lt_trichotomy i k with h|rfl|h
    · simp [h,show i < k+1 by omega,show ¬ (32*i+j ≥ 32*k) by omega]
    · simp [hj]
    · simp [show ¬ i < k by omega,show ¬ i < k+1 by omega,
        show ¬ (32*i+j-32*k < 32) by omega]

private theorem cols (g p k i j : Nat) (hk : k ≤ 20) (hi : i < 20) (hj : j < 20) :
    (permute g p k).2.2.testBit (32*i+j) =
      (decide (j < k) && g.testBit (32*i+get p j)) := by
  induction k with
  | zero => simp [permute]
  | succ k ih =>
    simp only [permute,Nat.testBit_or,ih (by omega),Nat.testBit_shiftLeft,
      Nat.testBit_and,Nat.testBit_shiftRight]
    rcases lt_trichotomy j k with h|rfl|h
    · by_cases hz : i = 0
      · subst i
        simp [h,show j < k+1 by omega,show ¬ j ≥ k by omega]
      rw [show 32*i+j-k = 32*(i-1)+(32+j-k) by omega,axis _ _ (by omega) (by omega)]
      simp [h,show j < k+1 by omega,show 32+j-k ≠ 0 by omega]
    · rw [show 32*i+j-j = 32*i+0 by omega,axis _ _ hi (by decide)]
      simp [Nat.add_comm (get p j)]
    · rw [show 32*i+j-k = 32*i+(j-k) by omega,axis _ _ hi (by omega)]
      simp [show ¬ j < k by omega,show ¬ j < k+1 by omega,show j-k ≠ 0 by omega]

theorem iso_sound {V : Type} {G : SimpleGraph V} {n g p t : Nat}
    (hn : n ≤ 20) (hr : Represents G n g) (h : iso n g p t = true) :
    Represents G n t := by
  obtain ⟨q,hq⟩ := hr
  simp only [iso,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hs,rfl⟩ := h
  have exactSet (a : Nat) : (∃ i < n, get p i = a) ↔ a < n := by
    rw [← found g,hs]
    simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  let f : Fin n → Fin n := fun i => ⟨get p i.val,(exactSet _).mp ⟨_,i.isLt,rfl⟩⟩
  have sur : Function.Surjective f := by
    intro j
    obtain ⟨i,hi,hj⟩ := (exactSet j.val).mpr j.isLt
    exact ⟨⟨i,hi⟩,Fin.ext hj⟩
  let e := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp sur)
  refine ⟨e.trans q,fun i j => ?_⟩
  change G.Adj (q (f i)) (q (f j)) ↔ _
  have hj : get p j.val < 32 := (f j).isLt.trans_le (by omega)
  rw [hq,at_row _ _ (by omega),at_row _ _ (by omega),
    cols _ _ _ _ _ hn (by omega) (by omega),rows _ _ _ _ _ hj]
  simp [i.isLt,j.isLt,f]

end PlanarTuran
