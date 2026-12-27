module

public import Four.CertBlock
public import Four.SmallGoal

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert
variable {n r : ℕ} [NeZero n]

/-- Small explicit group of label maps fixing zero. -/
structure Autos (n r : ℕ) where
  act : Fin r → Fin n → Fin n
  comp : Fin r → Fin r → Fin r
  minus : Fin n → Fin n

namespace Autos
variable (A : Autos n r)

structure Valid : Prop where
  fix : ∀ a, A.act a 0 = 0
  inj : ∀ a i j, A.act a i = A.act a j → i = j
  shiftInj : ∀ j i k : Fin n, shift i j = shift k j → i = k
  compInj : ∀ a i j, A.comp i a = A.comp j a → i = j
  closure : ∀ a b i j k,
    shift i (A.act a (shift j (A.act b k))) = shift (shift i (A.act a j)) (A.act (A.comp a b) k)
  preserve : ∀ a i j k,
    Gram.numerator n (A.act a i).val (A.act a j).val (A.act a k).val (n == 4) =
    Gram.numerator n i.val j.val k.val (n == 4)
  zero : ∀ i : Fin n, shift i 0 = i

def index (n : ℕ) [NeZero n] (x : ℕ) : Fin n := ⟨x%n,Nat.mod_lt _ (NeZero.pos n)⟩
@[simp] lemma index_val (i : Fin n) : index n i.val = i := by ext; simp [index,Nat.mod_eq_of_lt i.isLt]

def letterMap (b : Fin r) (j : Fin n) (x : ℕ) : ℕ :=
  4 * (shift j (A.act b (index n (x/4)))).val + x%4

def orient (b : Fin r) (w : Word) : Word :=
  let i := index n (w.headD 0 / 4)
  w.map (A.letterMap b (A.minus (A.act b i)))

def pick (u v : Word) : Word := if compare u v == .lt then u else v

def spin : Word → Word
  | [] => []
  | x::xs => xs ++ [x]

def reducePair : Word → Word
  | x::y::zs =>
    if x/4 == y/4 && x%4 == 0 && y%4 == 1 then y::zs
    else if x/4 == y/4 && x%4 == 1 && y%4 == 0 then x::zs
    else spin (x::y::zs)
  | w => w

def normalize : ℕ → Word → Word
  | 0, w => w
  | k+1, w => normalize k (reducePair w)

def best (w : Word) : Word :=
  (List.finRange r).foldl (fun t b => let v := A.orient b w
    pick (pick t v) (match v with | [] => [] | x::xs => x::xs.reverse)) w

def canonical : ℕ → Word → Word
  | 0, w => w
  | k+1, w => pick (A.best w) (canonical k (spin w))

def key (w : Word) : Word := A.canonical w.length (normalize (2*w.length) w)

noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]
variable (s : Fin n → Slot m ℂ 1)

def family (a : Fin r) (i : Fin n) (x : ℕ) := s (shift i (A.act a (index n x)))
def weight (w : Word) : ℝ := ∑ a, ∑ i, tr (word (A.family s a i) w)

lemma reindex (h : A.Valid) (f : Fin r → Fin n → ℝ) (b : Fin r) (j : Fin n) :
    (∑ a, ∑ i, f (A.comp a b) (shift i (A.act a j))) = ∑ a, ∑ i, f a i := by
  have e (a : Fin r) : ∑ i, f (A.comp a b) (shift i (A.act a j)) = ∑ i, f (A.comp a b) i :=
    Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
      (show Function.Injective (fun i => shift i (A.act a j)) from fun _ _ => h.shiftInj _ _ _))) _
  simp_rw [e]
  exact Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
    (show Function.Injective (fun a => A.comp a b) from fun _ _ => h.compInj _ _ _))) (fun a => ∑ i, f a i)

lemma map_weight (h : A.Valid) (b : Fin r) (j : Fin n) (w : Word) :
    A.weight s (w.map (A.letterMap b j)) = A.weight s w := by
  unfold weight
  conv_rhs => rw [← A.reindex h (fun a i => tr (word (A.family s a i) w)) b j]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  have e (x) : atom (A.family s a i) (A.letterMap b j x) =
      atom (A.family s (A.comp a b) (shift i (A.act a j))) x := by
    have g : (A.letterMap b j x)/4 = (shift j (A.act b (index n (x/4)))).val := by
      unfold letterMap; omega
    have u : (A.letterMap b j x)%4 = x%4 := by unfold letterMap; omega
    simp only [atom,g,u,family,index_val,h.closure]
  simp only [word,List.map_map,Function.comp_def,e]

lemma weight_spin (w : Word) : A.weight s (spin w) = A.weight s w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    simp only [word,spin,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,Matrix.mul_one]
    rw [cyc]

lemma weight_rev (w : Word) : A.weight s w.reverse = A.weight s w := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [adj_word,tr,tr,trace_conjTranspose]; simp

lemma weight_reduce (w : Word) : A.weight s (reducePair w) = A.weight s w := by
  cases w with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y zs =>
      rw [reducePair]
      split
      · rename_i h
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨e,f⟩,g⟩ := h
        refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
        simp only [word,List.map_cons,List.prod_cons,atom,f,g,e,← Matrix.mul_assoc,
          Slot.B,one_smul,sub_mul,Matrix.one_mul,Slot.kh,Matrix.zero_mul,sub_zero]
      · split
        · rename_i h
          simp only [Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨⟨e,f⟩,g⟩ := h
          refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
          have k (u : Slot m ℂ 1) : u.h*u.k = 0 := by
            simpa [Slot.adjk,Slot.adjh] using congrArg conjTranspose u.kh
          simp only [word,List.map_cons,List.prod_cons,atom,f,g,e,← Matrix.mul_assoc,
            Slot.B,one_smul,mul_sub,Matrix.mul_one,k,sub_zero]
        · exact A.weight_spin s _

lemma weight_normalize (k : ℕ) (w : Word) :
    A.weight s (normalize k w) = A.weight s w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => rw [normalize,ih,weight_reduce]

lemma weight_pick {x y : Word} (h : A.weight s y = A.weight s x) :
    A.weight s (pick x y) = A.weight s x := by
  unfold pick; split <;> simp_all

lemma weight_best (h : A.Valid) (w : Word) : A.weight s (A.best w) = A.weight s w := by
  have aux (l : List (Fin r)) (z : Word) (hz : A.weight s z = A.weight s w) :
      A.weight s (l.foldl (fun t b => let v := A.orient b w
        pick (pick t v) (match v with | [] => [] | x::xs => x::xs.reverse)) z) =
      A.weight s w := by
    induction l generalizing z with
    | nil => exact hz
    | cons b l ih =>
      rw [List.foldl_cons]
      apply ih
      have hv : A.weight s (A.orient b w) = A.weight s w := A.map_weight s h b _ w
      have e : A.weight s (pick z (A.orient b w)) = A.weight s w :=
        (A.weight_pick s (hv.trans hz.symm)).trans hz
      refine (A.weight_pick s ?_).trans e
      rw [e,← hv]
      cases A.orient b w with
      | nil => rfl
      | cons x xs =>
        change A.weight s (x::xs.reverse) = _
        rw [← A.weight_spin s (x::xs.reverse)]
        simpa [spin] using A.weight_rev s (x::xs)
  exact aux _ w rfl

lemma weight_key (h : A.Valid) (w : Word) : A.weight s (A.key w) = A.weight s w := by
  have e (k : ℕ) (u : Word) : A.weight s (A.canonical k u) = A.weight s u := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      rw [canonical]
      exact (A.weight_pick s (by rw [ih,weight_spin,weight_best _ _ h])).trans (A.weight_best s h u)
  rw [key,e,weight_normalize]

end
end Autos
end UI4.Small.Cert
