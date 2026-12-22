module

public import EH25.GeoMean

/-!
Empirical conditional distributions and the exact finite Shannon
inequality under refinement. No full-support assumption on the output
alphabet. Multiplicities of input atoms give arbitrary rational weights.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core
variable {X A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

def pair (a : X → A) (b : X → B) : X → A × B := fun x => (a x,b x)

def freq (xs : List X) (a : X → A) (i : A) : Rat :=
  merge xs a (fun _ => 1) i

def prob (xs : List X) (a : X → A) (b : X → B) (x : X) (j : B) : Rat :=
  freq xs (pair a b) (a x,j) / freq xs a (a x)

def like (xs : List X) (a : X → A) (b : X → B) : Rat :=
  prod xs (fun x => prob xs a b x (b x))

theorem freq_nn (xs : List X) (a : X → A) (i : A) :
    0 ≤ freq xs a i := by
  apply total_nonneg
  intro x _
  split
  · exact (show (0:Rat) ≤ 1 by decide)
  · exact Rat.le_refl

theorem freq_p (xs : List X) (a : X → A) (x : X) (hx : x ∈ xs) :
    0 < freq xs a (a x) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    have v := freq_nn ys a (a x)
    change 0 < (if a y = a x then (1:Rat) else 0) + freq ys a (a x)
    rcases List.mem_cons.mp hx with e|e
    · subst y
      rw [if_pos rfl]
      grind
    · specialize ih e
      split <;> grind

theorem prob_nn (xs : List X) (a : X → A) (b : X → B) (x : X) (hx : x ∈ xs) (j : B) :
    0 ≤ prob xs a b x j :=
  div_nn (freq_nn _ _ _) (freq_p _ _ _ hx)

theorem prob_p (xs : List X) (a : X → A) (b : X → B) (x : X) (hx : x ∈ xs) :
    0 < prob xs a b x (b x) :=
  div_p (freq_p xs (pair a b) x hx) (freq_p _ _ _ hx)

theorem like_p (xs : List X) (a : X → A) (b : X → B) : 0 < like xs a b :=
  prod_pos _ _ (fun x hx => prob_p xs a b x hx)

theorem like_le (xs : List X) (a : X → A) (b : X → B) : like xs a b ≤ 1 := by
  have h : like xs a b ≤ prod xs (fun _ => 1) := by
    apply prod_le
    intro x hx
    refine ⟨Rat.le_of_lt (prob_p xs a b x hx), ?_⟩
    have e := freq_p xs a x hx
    apply Rat.le_of_mul_le_mul_right _ e
    unfold prob
    rw [Rat.div_mul_cancel (Rat.ne_of_gt e), Rat.one_mul]
    apply total_le
    intro y _
    unfold pair
    split <;> split <;> grind
  rwa [prod_const,one_pow] at h

omit [DecidableEq A] [DecidableEq B] in
theorem total_right (xs : List X) (f : X → Rat) (a : Rat) :
    total xs (fun x => f x*a) = total xs f*a := by
  rw [Rat.mul_comm (total xs f), ← total_mul]
  exact total_eq _ _ _ (fun x _ => Rat.mul_comm _ _)

theorem prob_normal (xs : List X) (bs : List B) (a : X → A) (b : X → B)
    (unique : bs.Nodup) (covers : ∀ x ∈ xs, b x ∈ bs) (x : X) (hx : x ∈ xs) :
    total bs (prob xs a b x) = 1 := by
  have joint : (fun j => freq xs (pair a b) (a x,j)) =
      merge xs b (fun y => if a y = a x then 1 else 0) := by
    funext j
    apply total_eq
    intro y _
    simp only [pair, Prod.mk.injEq]
    split <;> split <;> grind
  change total bs (fun j => freq xs (pair a b) (a x,j) * (freq xs a (a x))⁻¹) = 1
  rw [total_right, joint, merge_total xs bs b _ unique covers]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (freq_p xs a x hx))

/-- For a given history y and fixed output j, distribute a nonnegative
prediction over the matching observed occurrences of that output. If the
combination never occurred the assigned mass is zero. -/
private theorem allocate (xs : List X) (a : X → A) (b : X → B) (j : B)
    (y : X) (v : Rat) (hv : 0 ≤ v) :
    total xs (fun x => if pair a b x = (a y,j) then
      v / freq xs (pair a b) (a y,j) else 0) ≤ v := by
  let z := freq xs (pair a b) (a y,j)
  have eq : total xs (fun x => if pair a b x = (a y,j) then v / z else 0) =
      z * (v / z) := by
    change _ = total xs (fun x => if pair a b x = (a y,j) then 1 else 0) * (v / z)
    rw [← total_right]
    apply total_eq
    intro x _
    split <;> simp
  rw [eq]
  by_cases e : z = 0
  · rw [e, Rat.zero_mul]
    exact hv
  · rw [Rat.mul_comm, Rat.div_mul_cancel e]
    exact Rat.le_refl

/-- The expected ratio of any prediction based on the history to the
empirical conditional prediction is at most one, before normalization. -/
theorem ratio (xs : List X) (bs : List B) (a : X → A) (b : X → B)
    (unique : bs.Nodup) (covers : ∀ x ∈ xs, b x ∈ bs)
    (q : X → B → Rat) (nn : ∀ x ∈ xs, ∀ j ∈ bs, 0 ≤ q x j)
    (row : ∀ x ∈ xs, total bs (q x) ≤ 1)
    (fixed : ∀ x ∈ xs, ∀ y ∈ xs, a x = a y → q x = q y) :
    total xs (fun x => q x (b x) / prob xs a b x (b x)) ≤ xs.length := by
  let f := fun y j x => if pair a b x = (a y,j) then
    q y j / freq xs (pair a b) (a y,j) else 0
  have one (x : X) (hx : x ∈ xs) :
      total xs (fun y => f y (b x) x) = q x (b x) / prob xs a b x (b x) := by
    let z := freq xs (pair a b) (a x,b x)
    have eq : total xs (fun y => f y (b x) x) =
        freq xs a (a x) * (q x (b x) / z) := by
      unfold freq merge
      rw [← total_right]
      apply total_eq
      intro y hy
      unfold f pair z
      by_cases e : a x = a y
      · rw [← fixed x hx y hy e, ← e]
        simp; rfl
      · simp [e, Ne.symm e]
    rw [eq]
    have h := freq_p xs a x hx
    have k : 0 < z := freq_p xs (pair a b) x hx
    have t := prob_p xs a b x hx
    apply Rat.le_antisymm
    all_goals
      apply Rat.le_of_mul_le_mul_right _ t
      rw [Rat.div_mul_cancel (Rat.ne_of_gt t)]
      have u := Rat.div_mul_cancel (a:=z) (Rat.ne_of_gt h)
      have v := Rat.div_mul_cancel (a:=q x (b x)) (Rat.ne_of_gt k)
      have ez : prob xs a b x (b x) = z / freq xs a (a x) := rfl
      rw [ez]
      have r : freq xs a (a x) * (q x (b x) / z) * (z / freq xs a (a x)) =
          q x (b x) := by grind
      rw [r]; exact Rat.le_refl
  rw [← merge_total xs bs b _ unique covers]
  have eq : merge xs b (fun x => q x (b x) / prob xs a b x (b x)) =
      fun j => total xs (fun y => total xs (f y j)) := by
    funext j
    rw [total_swap xs xs (fun y x => f y j x)]
    apply total_eq
    intro x hx
    by_cases e : b x = j
    · subst j
      rw [if_pos rfl, one x hx]
    · rw [if_neg e]
      have z : total xs (fun y => f y j x) = total xs (fun _ => 0) := by
        apply total_eq
        intro y _
        simp [f,pair,e]
      rw [z,total_const,Rat.mul_zero]
  rw [eq, total_swap bs xs (fun j y => total xs (f y j))]
  have le : total xs (fun y => total bs (fun j => total xs (f y j))) ≤
      total xs (fun _ => 1) := by
    apply total_le
    intro y hy
    apply Rat.le_trans _ (row y hy)
    apply total_le
    intro j hj
    exact allocate xs a b j y _ (nn _ hy _ hj)
  rwa [total_const,Rat.mul_one] at le


theorem predict (xs : List X) (bs : List B) (a : X → A) (b : X → B)
    (unique : bs.Nodup) (covers : ∀ x ∈ xs, b x ∈ bs)
    (q : X → B → Rat) (nn : ∀ x ∈ xs, ∀ j ∈ bs, 0 ≤ q x j)
    (row : ∀ x ∈ xs, total bs (q x) ≤ 1)
    (fixed : ∀ x ∈ xs, ∀ y ∈ xs, a x = a y → q x = q y) :
    prod xs (fun x => q x (b x)) ≤ like xs a b :=
  gibbs xs _ _ (prob_p xs a b) (fun x hx => nn x hx _ (covers x hx))
    (ratio xs bs a b unique covers q nn row fixed)

omit [DecidableEq B] in
theorem alphabet (xs : List X) (b : X → B) :
    ∃ bs : List B, bs.Nodup ∧ ∀ x ∈ xs, b x ∈ bs := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨bs,u,c⟩ := ih
    by_cases e : b x ∈ bs
    · exact ⟨bs,u,by grind⟩
    · exact ⟨b x :: bs,List.nodup_cons.mpr ⟨e,u⟩,by grind⟩

/-- Finite conditional entropy cannot increase when the history is refined. -/
theorem refine_like (xs : List X) (a : X → A) (b : X → B) (c : X → C)
    (refines : ∀ x ∈ xs, ∀ y ∈ xs, c x = c y → a x = a y) :
    like xs a b ≤ like xs c b := by
  obtain ⟨bs,u,h⟩ := alphabet xs b
  apply predict xs bs c b u h (prob xs a b)
  · exact fun x hx j _ => prob_nn xs a b x hx j
  · intro x hx
    rw [prob_normal xs bs a b u h x hx]
    exact Rat.le_refl
  · intro x hx y hy e
    unfold prob
    rw [refines x hx y hy e]

/-- The likelihood is at least that of the uniform predictor. -/
theorem uniform (xs : List X) (bs : List B) (a : X → A) (b : X → B)
    (u : bs.Nodup) (h : ∀ x ∈ xs, b x ∈ bs) (nonempty : 0 < bs.length) :
    1 ≤ (bs.length:Rat)^xs.length * like xs a b := by
  have p := Rat.natCast_pos.mpr nonempty
  have z := predict xs bs a b u h (fun _ _ => (bs.length:Rat)⁻¹)
    (fun _ _ _ _ => Rat.le_of_lt (Rat.inv_pos.mpr p))
    (fun _ _ => by rw [total_const,Rat.mul_inv_cancel _ (Rat.ne_of_gt p)]; exact Rat.le_refl)
    (fun _ _ _ _ _ => rfl)
  rw [prod_const] at z
  have v := Rat.mul_le_mul_of_nonneg_left z (Rat.pow_nonneg (n:=xs.length) (Rat.le_of_lt p))
  rwa [← pow_mul,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),one_pow] at v

end EH25.Geo
