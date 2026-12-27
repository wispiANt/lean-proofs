module

public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Many small numbers packed into one natural number, one per lane of w+1
bits. A kernel then performs a scan for every endpoint at once with a few long
additions, shifts and bit masks. The specification of a packed number is
`pk w f l`, whose lanes are the values of f along the list l. Every
operation has a lemma of that form, so no carry can pass unnoticed. -/
namespace TwoColours.Lanes

variable {α : Type} {w : ℕ} {f g : α → ℕ} {l : List α}

def pk (w : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => f x + 2^(w+1) * pk w f xs

lemma pk_congr (h : ∀ x ∈ l, f x = g x) : pk w f l = pk w g l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [pk,pk,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

lemma pk_add : pk w f l + pk w g l = pk w (fun x => f x + g x) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [pk]; rw [← ih]; ring

lemma pk_mul (c : ℕ) : pk w f l * c = pk w (fun x => f x * c) l := by
  induction l with
  | nil => simp [pk]
  | cons x xs ih => simp only [pk]; rw [← ih]; ring

lemma pk_map (h : α → α) : pk w f (l.map h) = pk w (fun x => f (h x)) l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,pk,ih]

lemma pk_push (x : α) : pk w f (l ++ [x]) = pk w f l + f x * 2^((w+1)*l.length) := by
  induction l with
  | nil => simp [pk]
  | cons y ys ih =>
    simp only [List.cons_append,pk,List.length_cons]
    rw [ih,Nat.mul_add (w+1),pow_add]
    ring

private lemma and_split {x y X Y : ℕ} (hx : x < 2^(w+1)) (hy : y < 2^(w+1)) :
    (x + 2^(w+1)*X) &&& (y + 2^(w+1)*Y) = (x &&& y) + 2^(w+1)*(X &&& Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.add_comm x,Nat.add_comm y,Nat.add_comm (x &&& y),
    Nat.testBit_two_pow_mul_add _ hx,Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow _ hy)]
  split <;> rw [Nat.testBit_and]

private lemma pk_and (hf : ∀ x ∈ l, f x < 2^(w+1)) (hg : ∀ x ∈ l, g x < 2^(w+1)) :
    pk w f l &&& pk w g l = pk w (fun x => f x &&& g x) l := by
  induction l with
  | nil => simp [pk]
  | cons x xs ih =>
    simp only [pk]
    rw [and_split (hf x (by simp)) (hg x (by simp)),
      ih (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy]))]

private lemma pk_inj (hf : ∀ x ∈ l, f x < 2^(w+1)) (hg : ∀ x ∈ l, g x < 2^(w+1))
    (h : pk w f l = pk w g l) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [pk] at h
    have h1 := congrArg (· % 2^(w+1)) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf x (by simp)),
      Nat.mod_eq_of_lt (hg x (by simp))] at h1
    have h2 : pk w f xs = pk w g xs := by
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact h1
    · exact ih (fun y hy => hf y (by simp [hy])) (fun y hy => hg y (by simp [hy])) h2 y hy

private lemma top (w x : ℕ) (hx : x < 2^(w+1)) :
    x &&& 2^w = if 2^w ≤ x then 2^w else 0 := by
  have h : x.testBit w = decide (2^w ≤ x) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hp : 0 < 2^w := by positivity
    have hd : x / 2^w < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    by_cases h : 2^w ≤ x
    · have := (Nat.one_le_div_iff hp).mpr h
      simp [h,show x/2^w = 1 by omega]
    · simp [h,Nat.div_eq_of_lt (not_le.mp h)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases hi : w = i
  · subst hi
    rw [h]
    by_cases h' : 2^w ≤ x <;> simp [h']
  · by_cases h' : 2^w ≤ x <;> simp [h',hi]

/-- Lane differences offset by 2^w, so that no borrow leaves a lane.
H has the value 2^w in every lane. -/
def diff (H a b : ℕ) := Nat.sub (Nat.add a H) b

private lemma diff_ok (hg : ∀ x ∈ l, g x ≤ 2^w) :
    diff (pk w (fun _ => 2^w) l) (pk w f l) (pk w g l) = pk w (fun x => f x + 2^w - g x) l := by
  change pk w f l + pk w _ l - pk w g l = _
  rw [pk_add]
  apply Nat.sub_eq_of_eq_add
  rw [pk_add]
  exact pk_congr fun x hx => by have := hg x hx; omega

/-- Truncated subtraction in every lane. -/
def sat (w H a b : ℕ) :=
  (fun z => (fun m => Nat.land z (Nat.sub m (Nat.shiftRight m w))) (Nat.land z H)) (diff H a b)

theorem sat_ok (hf : ∀ x ∈ l, f x < 2^w) (hg : ∀ x ∈ l, g x ≤ 2^w) :
    sat w (pk w (fun _ => 2^w) l) (pk w f l) (pk w g l) = pk w (fun x => f x - g x) l := by
  have hp : 2^(w+1) = 2^w+2^w := by rw [pow_succ]; ring
  have p0 : 0 < 2^w := by positivity
  have hz (x) (hx : x ∈ l) : f x + 2^w - g x < 2^(w+1) := by have := hf x hx; omega
  have hh (x) (_ : x ∈ l) : 2^w < 2^(w+1) := by omega
  unfold sat
  rw [diff_ok hg]
  change _ &&& ((_ &&& _) - ((_ &&& _) >>> w)) = _
  rw [pk_and hz hh]
  let e := fun x => if g x ≤ f x then 1 else 0
  have he : pk w (fun x => (f x + 2^w - g x) &&& 2^w) l = pk w e l * 2^w := by
    rw [pk_mul]
    refine pk_congr fun x hx => ?_
    have := hf x hx
    have := hg x hx
    rw [top _ _ (hz x hx)]
    simp only [e]
    split <;> split <;> omega
  rw [he,Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel _ p0]
  have hm : pk w e l * 2^w - pk w e l = pk w (fun x => e x * (2^w-1)) l := by
    rw [← pk_mul,Nat.mul_sub,mul_one]
  rw [hm,pk_and hz (fun x hx => by simp only [e]; split <;> omega)]
  refine pk_congr fun x hx => ?_
  have := hf x hx
  have := hg x hx
  simp only [e]
  split
  · rw [one_mul,Nat.and_two_pow_sub_one_eq_mod,
      show f x + 2^w - g x = (f x - g x) + 2^w by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [zero_mul,Nat.and_zero]
    omega

/-- Comparison in every lane. -/
def leq (H a b : ℕ) : Bool := Nat.beq (Nat.land (diff H b a) H) H

theorem leq_ok (hf : ∀ x ∈ l, f x ≤ 2^w) (hg : ∀ x ∈ l, g x < 2^w)
    (ok : leq (pk w (fun _ => 2^w) l) (pk w f l) (pk w g l) = true) :
    ∀ x ∈ l, f x ≤ g x := by
  have hp : 2^(w+1) = 2^w+2^w := by rw [pow_succ]; ring
  have p0 : 0 < 2^w := by positivity
  have hz (x) (hx : x ∈ l) : g x + 2^w - f x < 2^(w+1) := by have := hg x hx; omega
  have hh (x) (_ : x ∈ l) : 2^w < 2^(w+1) := by omega
  have h := Nat.eq_of_beq_eq_true ok
  rw [diff_ok hf] at h
  change pk w _ l &&& pk w _ l = _ at h
  rw [pk_and hz hh] at h
  have h' := pk_inj (fun x hx => by
    rw [top _ _ (hz x hx)]; split <;> omega) hh h
  intro x hx
  have he := h' x hx
  change (g x + 2^w - f x) &&& 2^w = _ at he
  rw [top _ _ (hz x hx)] at he
  split at he <;> omega

end TwoColours.Lanes
