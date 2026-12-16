module

public import Duchi.Blocks
public import Duchi.Four

@[expose] public section

/-! Sufficient bounds for a four-position example, padded by zero operators.
Only an upper bound for each collision and a lower bound on the distinct
word are needed, even to establish attainment. -/

noncomputable section
namespace Duchi
open Equiv Finset
open scoped RealInnerProductSpace

structure Bounds where
  p : Fin 7 → ℝ
  t : Fin 6 → ℝ
  d : ℝ

def Q {ι : Type} (u : ι → Plane) (w : ι → ℝ) (i j k l : ι) :=
  w i * |⟪u i,u j⟫| * (w j * |⟪u j,u k⟫| * (w k * |⟪u k,u l⟫| * w l))

def Two {ι : Type} (q : ι → ι → ι → ι → ℝ) (B : Bounds) (i j : ι) :=
  q i i i j ≤ B.p 0 ∧ q i i j i ≤ B.p 1 ∧ q i i j j ≤ B.p 2 ∧
  q i j i i ≤ B.p 3 ∧ q i j i j ≤ B.p 4 ∧ q i j j i ≤ B.p 5 ∧ q i j j j ≤ B.p 6

def Three {ι : Type} (q : ι → ι → ι → ι → ℝ) (B : Bounds) (i j k : ι) :=
  q i i j k ≤ B.t 0 ∧ q i j i k ≤ B.t 1 ∧ q i j j k ≤ B.t 2 ∧
  q i j k i ≤ B.t 3 ∧ q i j k j ≤ B.t 4 ∧ q i j k k ≤ B.t 5

structure Template (u : Fin 4 → Plane) (w : Fin 4 → ℝ) (B : Bounds) : Prop where
  unit : ∀ i, ‖u i‖ = 1
  wt : ∀ i, 0 ≤ w i ∧ w i ≤ 1
  pp : ∀ i, 0 ≤ B.p i
  tp : ∀ i, 0 ≤ B.t i
  dp : 0 < B.d
  two : ∀ i j, i ≠ j → Two (Q u w) B i j
  three : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Three (Q u w) B i j k
  four : B.d ≤ Q u w 0 1 2 3

variable {n : ℕ} {u : Fin 4 → Plane} {w : Fin 4 → ℝ} {B : Bounds}
def slot (i : Fin n) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
def pad (w : Fin 4 → ℝ) (i : Fin n) := if i.val < 4 then w (slot i) else 0
def family (n : ℕ) (u : Fin 4 → Plane) (w : Fin 4 → ℝ) :=
  blocks (u ∘ (slot : Fin n → Fin 4)) (pad w)

lemma slot_ne {i j : Fin n} (hi : i.val < 4) (hj : j.val < 4) (h : i ≠ j) :
    slot i ≠ slot j := fun e => h (Fin.ext (by
      simpa [slot,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val e))

namespace Template
variable (T : Template u w B)
include T

lemma wp (i : Fin n) : 0 ≤ pad w i := by
  unfold pad
  split
  · exact (T.wt _).1
  · exact le_rfl

lemma liftTwo (i j : Fin n) (h : i ≠ j) :
    Two (Q (u ∘ slot) (pad w)) B i j := by
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · simpa [Two,Q,pad,hi,hj] using T.two _ _ (slot_ne hi hj h)
    · simp [Two,Q,pad,hj,T.pp]
  · simp [Two,Q,pad,hi,T.pp]

lemma liftThree (i j k : Fin n) (h : i ≠ j) (g : i ≠ k) (r : j ≠ k) :
    Three (Q (u ∘ slot) (pad w)) B i j k := by
  by_cases hi : i.val < 4
  · by_cases hj : j.val < 4
    · by_cases hk : k.val < 4
      · simpa [Three,Q,pad,hi,hj,hk] using T.three _ _ _
          (slot_ne hi hj h) (slot_ne hi hk g) (slot_ne hj hk r)
      · simp [Three,Q,pad,hk,T.tp]
    · simp [Three,Q,pad,hj,T.tp]
  · simp [Three,Q,pad,hi,T.tp]

lemma upper (i j k l : Fin n) (M : ℝ)
    (h : ∀ σ : Perm (Fin n), Q (u ∘ slot) (pad w) (σ i) (σ j) (σ k) (σ l) ≤ M) :
    score (family n u w) [i,j,k,l] ≤ M :=
  blockUpper _ _ (fun _ => T.unit _) T.wp _ _ _ h

def P (B : Bounds) := B.p 0 + B.p 1 + B.p 2 + B.p 3 + B.p 4 + B.p 5 + B.p 6
def R (B : Bounds) := B.t 0 + B.t 1 + B.t 2 + B.t 3 + B.t 4 + B.t 5

lemma collision (i j k : Fin n) (h : i ≠ j) (g : i ≠ k) (r : j ≠ k) :
    pairs (score (family n u w)) i j ≤ P B ∧
    triples (score (family n u w)) i j k ≤ R B := by
  have p (σ : Perm (Fin n)) := T.liftTwo _ _ (σ.injective.ne h)
  have t (σ : Perm (Fin n)) := T.liftThree _ _ _ (σ.injective.ne h)
    (σ.injective.ne g) (σ.injective.ne r)
  have pb : Two (fun a b c d => score (family n u w) [a,b,c,d]) B i j := by
    refine ⟨T.upper _ _ _ _ _ (fun σ => (p σ).1), T.upper _ _ _ _ _ (fun σ => (p σ).2.1), T.upper _ _ _ _ _ (fun σ => (p σ).2.2.1), T.upper _ _ _ _ _ (fun σ => (p σ).2.2.2.1), T.upper _ _ _ _ _ (fun σ => (p σ).2.2.2.2.1), T.upper _ _ _ _ _ (fun σ => (p σ).2.2.2.2.2.1), T.upper _ _ _ _ _ (fun σ => (p σ).2.2.2.2.2.2)⟩
  have tb : Three (fun a b c d => score (family n u w) [a,b,c,d]) B i j k := by
    refine ⟨T.upper _ _ _ _ _ (fun σ => (t σ).1), T.upper _ _ _ _ _ (fun σ => (t σ).2.1), T.upper _ _ _ _ _ (fun σ => (t σ).2.2.1), T.upper _ _ _ _ _ (fun σ => (t σ).2.2.2.1), T.upper _ _ _ _ _ (fun σ => (t σ).2.2.2.2.1), T.upper _ _ _ _ _ (fun σ => (t σ).2.2.2.2.2)⟩
  unfold Two at pb
  unfold Three at tb
  unfold pairs triples P R
  constructor <;> linarith

lemma constBound (i : Fin n) : score (family n u w) [i,i,i,i] ≤ 1 := by
  apply T.upper
  intro σ
  have e : pad w (σ i) ≤ 1 := by
    unfold pad
    split
    · exact (T.wt _).2
    · norm_num
  simp only [Q,Function.comp_apply,real_inner_self_eq_norm_sq,T.unit,one_pow,abs_one,mul_one]
  have p := T.wp (σ i)
  exact (mul_le_of_le_one_left (by positivity) e).trans ((mul_le_of_le_one_left (by positivity) e).trans ((mul_le_of_le_one_left p e).trans e))

end Template

def first (h : 4 ≤ n) := [Fin.castLE h 0, Fin.castLE h 1, Fin.castLE h 2, Fin.castLE h 3]

lemma first_ne (h : 4 ≤ n) : (first h).Nodup :=
  (show ([0,1,2,3] : List (Fin 4)).Nodup by decide).map (Fin.castLE_injective h)

namespace Template
variable (T : Template u w B)
include T

lemma attained (h : 4 ≤ n) : B.d ≤ score (family n u w) (first h) := by
  apply le_trans _ (blockLower (u ∘ slot) (pad w) (fun _ => T.unit _) T.wp
    (Fin.castLE h 0) [Fin.castLE h 1,Fin.castLE h 2,Fin.castLE h 3] 1)
  have e (i : Fin 4) : pad w (Fin.castLE h i) = w i := by
    simp [pad, show slot (Fin.castLE h i) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  change B.d ≤ Q (u ∘ slot) (pad w) (Fin.castLE h 0) (Fin.castLE h 1)
    (Fin.castLE h 2) (Fin.castLE h 3)
  simpa only [Q,e, Function.comp_apply, show ∀ i : Fin 4, slot (Fin.castLE h i) = i from
    fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)] using T.four

lemma meanLower (h : 4 ≤ n) :
    (Fintype.card (Perm (Fin n)) : ℝ) * B.d ≤ shuffle (first h) (score (family n u w)) := by
  have e := sum_le_sum (s := univ) (fun (σ : Perm (Fin n)) _ =>
    (T.attained h).trans_eq (blockInvariant (u ∘ slot) (pad w) (fun _ => T.unit _)
      T.wp (Fin.castLE h 0) [Fin.castLE h 1,Fin.castLE h 2,Fin.castLE h 3] σ).symm)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  exact e

lemma estimate (h : 4 ≤ n) :
    (Fintype.card (Perm (Fin n)) : ℝ) * iid 4 (score (family n u w)) ≤
    scale n * (((n:ℝ)-3)*shuffle (first h) (score (family n u w)) +
      Fintype.card (Perm (Fin n)) * (R B + α n * P B + γ n)) := by
  have hn : (4:ℝ) ≤ n := by exact_mod_cast h
  have a : 0 ≤ (n:ℝ)-1 := by linarith
  have b : 0 ≤ (n:ℝ)-2 := by linarith
  let f := score (family n u w)
  let i := Fin.castLE h 0
  let j := Fin.castLE h 1
  let k := Fin.castLE h 2
  let l := Fin.castLE h 3
  have p := Fin.castLE_injective h
  have ij : i ≠ j := p.ne (by decide)
  have ik : i ≠ k := p.ne (by decide)
  have jk : j ≠ k := p.ne (by decide)
  rw [countCharge i j k l _ ij ik (p.ne (by decide)) jk (p.ne (by decide))
    (p.ne (by decide)) n (by simp) hn]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  apply add_le_add_right
  have e (σ : Perm (Fin n)) :
      charge n f (σ i) (σ j) (σ k) ≤ R B + α n * P B + γ n := by
    have z := T.collision _ _ _ (σ.injective.ne ij) (σ.injective.ne ik) (σ.injective.ne jk)
    exact add_le_add (add_le_add z.2
      (mul_le_mul_of_nonneg_left z.1 (by unfold α; positivity)))
      (mul_le_of_le_one_right (by unfold γ; positivity) (T.constBound _))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun σ _ => e σ)

lemma violates (h : 4 ≤ n)
    (gap : (n:ℝ)^4 * B.d > scale n * (((n:ℝ)-3)*B.d + R B + α n * P B + γ n)) :
    ¬ comparison (first h) (score (family n u w)) := by
  have hn : (4:ℝ) ≤ n := by exact_mod_cast h
  have hn' : 0 < (n:ℝ)^4 - scale n * ((n:ℝ)-3) := by
    unfold scale
    linarith only [mul_pos (show 0 < (n:ℝ) by linarith)
      (show 0 < 6*(n:ℝ)^2-11*n+6 by nlinarith)]
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  unfold comparison
  rw [Fintype.card_fin, show (first h).length = 4 by rfl]
  intro e
  linarith only [e, T.estimate h, mul_lt_mul_of_pos_left gap cp,
    mul_le_mul_of_nonneg_left (T.meanLower h) hn'.le]

end Template
end Duchi
