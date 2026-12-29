module

public import Myers.RetainList

@[expose] public section

/-! Monotone triples that end in the retained set use a
middle point in the set, or pay for the bonus of an omitted point. -/

open Finset
namespace Myers.Retain
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def weight (W V : Finset (Fin n)) (x : Fin n) :=
  deg (Red π) V x * deg (fl (Red π)) W x +
  deg (Blue π) V x * deg (fl (Blue π)) W x

theorem middle (r : Fin n → Fin n → Prop) [DecidableRel r] (W : Finset (Fin n)) :
    ∑ v ∈ W, ch r 2 univ v = ∑ x, deg r univ x * deg (fl r) W x := by
  simp only [ch, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one,mul_comm]
  rfl

theorem omitted (W : Finset (Fin n)) (t : ℕ) (x : Fin n) (hx : x ∉ aug W) :
    valAt π univ t x ≤ weight π W univ x := by
  have h : ¬ ∀ y ∈ W, y ≤ x := fun e => hx (mem_filter.mpr ⟨mem_univ _,Or.inr e⟩)
  push Not at h
  obtain ⟨y,hy,hxy⟩ := h
  unfold valAt bonus weight
  rcases lt_or_gt_of_ne (π.injective.ne hxy.ne) with e|e
  · have le : 1 ≤ deg (fl (Red π)) W x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy,e⟩⟩
    have := Nat.mul_le_mul_left (deg (Red π) univ x) le
    omega
  · have le : 1 ≤ deg (fl (Blue π)) W x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hxy,e⟩⟩
    have := Nat.mul_le_mul_left (deg (Blue π) univ x) le
    omega

theorem discarded (W : Finset (Fin n)) (t : ℕ) :
    mono π 2 W + (∑ x ∈ (aug W)ᶜ, valAt π univ t x) ≤ ∑ x ∈ W, ending π x := by
  have e : mono π 2 W = ∑ x ∈ W, weight π W W x := by
    rw [mono, ← tot_split (Red π) 1 1, ← tot_split (Blue π) 1 1]
    simp only [weight,ch_one,sum_add_distrib]
  have e' : (∑ x ∈ W, ending π x) = ∑ x, weight π W univ x := by
    simp only [weight,ending,sum_add_distrib,middle]
  rw [e,e',← sum_add_sum_compl (aug W)]
  refine add_le_add ?_ (sum_le_sum fun x hx => omitted π W t x (mem_compl.mp hx))
  refine le_trans ?_ (sum_le_sum_of_subset (sub_aug _))
  refine sum_le_sum fun x _ => ?_
  unfold weight
  have le (r : Fin n → Fin n → Prop) [DecidableRel r] : deg r W x ≤ deg r univ x :=
    card_le_card (filter_subset_filter _ (subset_univ W))
  exact add_le_add (Nat.mul_le_mul_right _ (le (Red π))) (Nat.mul_le_mul_right _ (le (Blue π)))

theorem threshold (t : ℕ) :
    (∑ v, (t.choose 2 - ending π v)) + ∑ v, bonus t (a π v) (b π v) ≤ 4*(t+1).choose 3 := by
  have eq : (∑ v, (t.choose 2 - ending π v)) + (∑ v ∈ keep π t, ending π v) =
      #(keep π t)*t.choose 2 := by
    rw [← sum_subset (subset_univ (keep π t)) (by
      intro x _ h
      simp [keep] at h
      omega), ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2
  have h := discarded π (keep π t) t
  have h' := list_bound π t
  change _ + (∑ v, valAt π univ t v) ≤ _
  rw [← sum_add_sum_compl (aug (keep π t)) (valAt π univ t)]
  omega

def phi (q x : ℕ) := ∑ i ∈ range q, (i.choose 2 - x)
def eta (q x y : ℕ) := (q - max x y).choose 2 - (q - (x+y)).choose 2

theorem eta_eq (q x y : ℕ) : eta q x y = ∑ i ∈ range q, bonus i x y := by
  induction q with
  | zero => simp [eta]
  | succ q ih =>
    rw [sum_range_succ, ← ih]
    have step (i : ℕ) :
        (q+1-i).choose 2 = (q-i).choose 2 + (q-i) := by
      by_cases hi : i ≤ q
      · rw [show q+1-i = (q-i)+1 by omega, Nat.choose_succ_succ', Nat.choose_one_right]
        exact add_comm _ _
      · rw [show q+1-i = 0 by omega, show q-i = 0 by omega]; rfl
    unfold eta bonus
    have h := Nat.choose_le_choose 2 (show q-(x+y) ≤ q-max x y by omega)
    rw [step,step]
    omega

theorem joint (q : ℕ) :
    ∑ v, (phi q (ending π v) + eta q (a π v) (b π v)) ≤ 4*(q+1).choose 4 := by
  have e : (∑ t ∈ range q, (t+1).choose 3) = (q+1).choose 4 := by
    induction q with
    | zero => simp [Nat.choose]
    | succ q ih =>
      rw [sum_range_succ, ih,Nat.choose_succ_succ' (q+1) 3]
      exact add_comm _ _
  have h := sum_le_sum (s := range q) (fun t _ => threshold π t)
  rw [sum_add_distrib,sum_comm,sum_comm (f := fun t v => bonus t (a π v) (b π v)),← mul_sum,e] at h
  simp only [sum_add_distrib,phi,eta_eq]
  exact h

end Myers.Retain
