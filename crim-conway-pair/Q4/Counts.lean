module

public import Q4.Language

@[expose] public section

namespace Crim
open FA

open Classical in
/-- Count words of exactly n letters, splitting on the first letter. -/
noncomputable def wordCount (X : Lang) : Nat → Nat
  | 0 => if X [] then 1 else 0
  | n+1 => wordCount (fun w => X (a::w)) n + wordCount (fun w => X (b::w)) n

/-- Binomial coefficients by Pascal's recursion. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

namespace Counting
open FA.Data

def paths (d : DFA) (i : Nat) : Nat → Nat
  | 0 => if d.out i then 1 else 0
  | n+1 => paths d (d.step a i) n + paths d (d.step b i) n

theorem counts (d : DFA) (i n) :
    wordCount (fun w => d.acc i w) n = paths d i n := by
  induction n generalizing i with
  | zero =>
    rw [wordCount,paths]
    by_cases h : d.out i = true <;> simp [h,DFA.acc]
  | succ n ih =>
    rw [wordCount,paths]
    exact congr (congrArg Nat.add (ih _)) (ih _)

-- Vanishing fourth forward difference with stride two. The relation is
-- linear, so checking it at every state propagates to every later length.
def cubic (f : Nat → Nat) (n : Nat) :=
  f (n+8) + 6*f (n+4) + f n = 4*f (n+6) + 4*f (n+2)

def val (t i n : Nat) := get t (13*i+n)
def test (d : DFA) (k t i : Nat) : Bool :=
  let f := val t i
  let u := d.step a i
  let v := d.step b i
  (u < k && v < k) &&
  (f 0 == (if d.out i then 1 else 0)) &&
  check (fun n => f (n+1) == val t u n + val t v n) 0 12 &&
  (f 12 + 6*f 8 + f 4 == 4*f 10 + 4*f 6)

theorem cert {d k t} (h : check (test d k t) 0 k) {i} (l : i < k) :
    (d.step a i < k ∧ d.step b i < k) ∧
    (∀ n, n ≤ 12 → paths d i n = val t i n) ∧ cubic (val t i) 4 := by
  have aux (j) (r : j < k) := checked h j (Nat.zero_le _) (by omega)
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at aux
  refine ⟨(aux i l).1.1.1,?_,(aux i l).2⟩
  intro n
  induction n generalizing i with
  | zero => exact fun _ => (aux i l).1.1.2.symm
  | succ n ih =>
    intro m
    obtain ⟨⟨⟨⟨u,v⟩,_⟩,s⟩,_⟩ := aux i l
    rw [paths,ih u (by omega),ih v (by omega)]
    exact (beq_iff_eq.mp (checked s n (Nat.zero_le _) (by omega))).symm

theorem propagate {d k t} (h : check (test d k t) 0 k) (n i) (l : i < k) :
    cubic (paths d i) (n+4) := by
  induction n generalizing i with
  | zero =>
    obtain ⟨_,e,z⟩ := cert h l
    unfold cubic at *
    rw [e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide),e _ (by decide)]
    exact z
  | succ n ih =>
    have p := ih _ (cert h l).1.1
    have q := ih _ (cert h l).1.2
    unfold cubic at *
    simp only [Nat.succ_add] at *
    have splitI (m) : paths d i (m+1) = paths d (d.step a i) m + paths d (d.step b i) m := rfl
    simp only [splitI]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.reduceAdd] at p q
    omega

def tc25 := packed "50000000400000003000000020000000100000000000000010000000b000000070000000400000002000000010000000000000000000500000004000000030000000200000001000000010000000000050000000400000003000000020000000100000000000000100000000b000000070000000400000002000000010000000000050000000400000003000000020000000100000000000000000000000000000000000000000000000000000000000000000001000000150000000b0000000500000002000000010000000100000000000f0000000a00000006000000030000000100000000000000000001000000010000000100000001000000010000000100000024000000150000000b0000000500000002000000010000000100010000000100000001000000010000000100000001000000000000000000000000000000000000000000000000000000000000000000160000000c00000006000000030000000200000001000000160000000c0000000600000003000000020000000100000000"
def tc55 := packed "140000000e00000009000000050000000200000000000000000006000000050000000400000003000000020000000100000000000100000001000000010000000100000001000000000000001a000000130000000d0000000800000004000000010000000000070000000600000005000000040000000300000002000000000005000000040000000300000002000000010000000000000001000500000004000000030000000200000001000000000000000000050000000400000003000000020000000100000000000000000000002c0000001d0000001100000008000000020000000000000000001f000000150000000d000000070000000300000000000000000005000000040000000300000002000000010000000100000000000a000000080000000600000004000000020000000000000000000400000003000000020000000100000000000000000000000000050000000400000003000000020000000100000000000000870000004a000000230000000d000000030000000100000001001a000000110000000a000000050000000200000000000000000024000000190000001000000009000000040000000100000000000b0000000900000007000000050000000300000001000000000009000000070000000500000003000000010000000000000000000000000000000000000000000000000000000000000000000100010000000100000001000000010000000100000001000000000000005b0000002d00000012000000050000000100000001000000000022000000170000000e0000000700000002000000000000000000150000000d0000000700000003000000010000000000000000000100000001000000010000000100000001000000010000007d00000044000000200000000c00000003000000010000000100160000000e0000000800000004000000020000000100000000000000000000000000000000000000000000000000000000000000000052000000280000001000000005000000020000000100000052000000280000001000000005000000020000000100000000"
set_option maxHeartbeats 0 in
theorem cTest : check (test dv25 15 tc25) 0 15 := by decide +kernel
set_option maxHeartbeats 0 in
theorem sTest : check (test dv55 30 tc55) 0 30 := by decide +kernel

def countC (m : Nat) := 2 + binom m 3
def countS (m : Nat) := 2 + 3*binom m 3 + 2*binom (m-1) 3

theorem pascal (m) : binom (m+4) 3 + 6*binom (m+2) 3 + binom m 3 =
    4*binom (m+3) 3 + 4*binom (m+1) 3 := by
  simp only [binom, Nat.reduceAdd]
  omega

theorem formula {d k t} (h : check (test d k t) 0 k) (p : 0 < k) (f : Nat → Nat)
    (base : ∀ i : Fin 4, paths d 0 (2*(i.val+2)) = f (i.val+2))
    (step : ∀ m, f (m+6) + 6*f (m+4) + f (m+2) = 4*f (m+5) + 4*f (m+3))
    (m : Nat) : paths d 0 (2*(m+2)) = f (m+2) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m < 4
    · exact base ⟨m,e⟩
    obtain ⟨n,rfl⟩ : ∃ n, m = n+4 := ⟨m-4,by omega⟩
    have a := ih n (by omega)
    have b := ih (n+1) (by omega)
    have c := ih (n+2) (by omega)
    have g := ih (n+3) (by omega)
    have z := propagate h (2*n) 0 p
    unfold cubic at z
    simp only [Nat.mul_add,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd] at a b c g z ⊢
    have := step n
    omega

theorem cFormula (m) : paths dv25 0 (2*(m+2)) = countC (m+2) := by
  apply formula cTest (by decide)
  · intro i
    rw [(cert cTest (i := 0) (by decide)).2.1 _ (by omega)]
    revert i; decide +kernel
  intro n
  have h := pascal (n+2)
  simp only [countC,Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem sFormula (m) : paths dv55 0 (2*(m+2)) = countS (m+2) := by
  apply formula sTest (by decide)
  · intro i
    rw [(cert sTest (i := 0) (by decide)).2.1 _ (by omega)]
    revert i; decide +kernel
  intro n
  have h := pascal (n+2)
  have g := pascal (n+1)
  simp only [countS,Nat.add_assoc,Nat.reduceAdd] at *
  rw [show n+6-1 = n+5 by omega, show n+5-1 = n+4 by omega,
      show n+4-1 = n+3 by omega, show n+3-1 = n+2 by omega, show n+2-1 = n+1 by omega]
  omega

theorem cCount (n) : wordCount C n = paths dv25 0 n := by
  rw [← Bridge.ec,← (show dv25.lang = target from htarget)]
  exact counts _ _ _

theorem sCount (n) : wordCount S n = paths dv55 0 n := by
  rw [← Bridge.es,← (show dv55.lang = strong from hstrong)]
  exact counts _ _ _

end Counting
open Counting

theorem count_two : wordCount C 2 = 1 ∧ wordCount S 2 = 1 := by
  rw [cCount,sCount]
  decide +kernel

theorem count_question_four (m : Nat) (h : 2 ≤ m) :
    wordCount C (2*m) = 2 + binom m 3 := by
  rw [cCount,← Nat.sub_add_cancel h]
  exact cFormula (m-2)

theorem count_even_one (m : Nat) (h : 2 ≤ m) :
    wordCount S (2*m) = 2 + 3*binom m 3 + 2*binom (m-1) 3 := by
  rw [sCount,← Nat.sub_add_cancel h]
  exact sFormula (m-2)
