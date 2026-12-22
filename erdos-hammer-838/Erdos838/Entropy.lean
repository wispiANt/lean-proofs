module

public import Erdos838.Core

@[expose] public section
namespace Erdos838.Core

variable {ι : Type}

def total (is : List ι) (f : ι → Rat) : Rat :=
  match is with
  | [] => 0
  | i :: rest => f i + total rest f

theorem total_add (is : List ι) (f g : ι → Rat) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is <;> simp only [total] <;> grind

theorem total_sub (is : List ι) (f g : ι → Rat) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is <;> simp only [total] <;> grind

theorem total_mul (is : List ι) (a : Rat) (f : ι → Rat) :
    total is (fun i => a * f i) = a * total is f := by
  induction is <;> simp only [total] <;> grind

theorem total_const (is : List ι) (a : Rat) :
    total is (fun _ => a) = (is.length : Rat) * a := by
  induction is <;> simp [total, Rat.natCast_add] <;> grind

theorem total_le (is : List ι) (f g : ι → Rat) (h : ∀ i ∈ is, f i ≤ g i) :
    total is f ≤ total is g := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i rest ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total]
    grind

def pos (x : Rat) := if 0 ≤ x then x else 0
def TV (is : List ι) (x y : ι → Rat) :=
  total is (fun i => pos (y i - x i))

/-- Rational surrogate of a scalar entropy summand. For the Shannon analogue,
use c = log₂ e, L = log₂(B/δ), slack = 2δ/B. -/
structure AtomBound (h : Rat → Rat) (c L slack : Rat) : Prop where
  increment : ∀ x u, 0 ≤ x → 0 ≤ u → x + u ≤ 1 → h (x+u) - h x ≤ h u
  tangent : ∀ u, 0 ≤ u → u ≤ 1 → h u ≤ (L-c)*u + slack
  decline : ∀ x y, 0 ≤ y → y ≤ x → x ≤ 1 → h y - h x ≤ c*(x-y)
  slack_nonneg : 0 ≤ slack

theorem atom_change {h : Rat → Rat} {c L slack : Rat} (hh : AtomBound h c L slack)
    (x y : Rat) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    h y - h x ≤ L * pos (y-x) + c*(x-y) + slack := by
  unfold pos
  split
  · have ha := hh.increment x (y-x) hx (by grind) (by grind)
    rw [show x + (y-x) = y by grind] at ha
    have hb := hh.tangent (y-x) (by grind) (by grind)
    grind
  · have ha := hh.decline x y hy (by grind) hx'
    have hb := hh.slack_nonneg
    grind

def entropy (is : List ι) (h : Rat → Rat) (x : ι → Rat) := total is (fun i => h (x i))

theorem entropy_change (is : List ι) (x y : ι → Rat) {h : Rat → Rat}
    {c L slack δ : Rat} (hh : AtomBound h c L slack) (hl : 0 ≤ L)
    (hx : ∀ i ∈ is, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i ∈ is, 0 ≤ y i ∧ y i ≤ 1)
    (hm : total is x = total is y) (hd : TV is x y ≤ δ)
    (hb : (is.length : Rat)*slack ≤ 2*δ) :
    entropy is h y - entropy is h x ≤ δ*(L + 2) := by
  have hn := total_le is _ _ (fun i hi => atom_change hh (x i) (y i)
    (hx i hi).1 (hx i hi).2 (hy i hi).1 (hy i hi).2)
  rw [total_sub, total_add, total_add, total_mul, total_mul, total_sub, total_const, hm] at hn
  unfold TV at hd
  have he := Rat.mul_le_mul_of_nonneg_left hd hl
  unfold entropy
  grind


def weighted (is : List ι) (w f : ι → Rat) := total is (fun i => w i * f i)

theorem weighted_change (is : List ι) (w v f g : ι → Rat) (d M δ : Rat)
    (hd : 0 ≤ d) (hm : 0 ≤ M) (hv : ∀ i ∈ is, 0 ≤ v i) (ht : total is v ≤ 1)
    (hf : ∀ i ∈ is, 0 ≤ f i ∧ f i ≤ M)
    (hg : ∀ i ∈ is, g i ≤ f i + d)
    (hw : TV is w v ≤ δ) :
    weighted is v g ≤ weighted is w f + (d + M*δ) := by
  have hn : total is (fun i => v i*g i - w i*f i) ≤
      total is (fun i => d*v i + M*pos (v i-w i)) := by
    apply total_le
    intro i hi
    have a := Rat.mul_le_mul_of_nonneg_left (hg i hi) (hv i hi)
    have b : v i - w i ≤ pos (v i - w i) := by unfold pos; split <;> grind
    have c : 0 ≤ pos (v i - w i) := by unfold pos; split <;> grind
    have e := Rat.mul_le_mul_of_nonneg_right b (hf i hi).1
    have l := Rat.mul_le_mul_of_nonneg_right (hf i hi).2 c
    grind
  rw [total_sub, total_add, total_mul, total_mul] at hn
  unfold TV at hw
  have ha := Rat.mul_le_mul_of_nonneg_left hw hm
  have hb := Rat.mul_le_mul_of_nonneg_left ht hd
  unfold weighted
  grind

def suffixError (δ L ℓ : Rat) := 2*δ*(L+2+ℓ)


/-- A chain records the stages charging its successive edges. Include the
zero-edge chain implicitly in each maximum. -/
def longest (W : Nat → Rat) : List (List Nat) → Rat
  | [] => 0
  | e :: es => max (total e W) (longest W es)

private theorem max_formula (x y : Rat) : max x y = if x ≤ y then y else x := rfl

theorem longest_nonneg (W : Nat → Rat) (es : List (List Nat)) :
    0 ≤ longest W es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih =>
    rw [longest, max_formula]
    split <;> grind

theorem longest_change (W V : Nat → Rat) (B E : Rat) (es : List (List Nat))
    (hb : 0 ≤ B) (he : 0 ≤ E) (hlen : ∀ e ∈ es, (e.length : Rat) ≤ B)
    (h : ∀ j, V j ≤ W j + E) :
    longest V es ≤ longest W es + B*E := by
  induction es with
  | nil =>
    have a := Rat.mul_nonneg hb he
    simp only [longest]
    grind
  | cons e es ih =>
    have a := total_le e V (fun j => W j + E) (fun j _ => h j)
    rw [total_add, total_const] at a
    have b := Rat.mul_le_mul_of_nonneg_right (hlen e (by simp)) he
    have c := ih (fun x hx => hlen x (by simp [hx]))
    rw [longest, longest, max_formula, max_formula]
    split <;> split <;> grind

theorem longest_bound (W : Nat → Rat) (B ℓ : Rat) (es : List (List Nat))
    (hb : 0 ≤ B) (hl : 0 ≤ ℓ) (hlen : ∀ e ∈ es, (e.length : Rat) ≤ B)
    (h : ∀ j, W j ≤ ℓ) :
    longest W es ≤ B*ℓ := by
  have hz : longest (fun _ => 0) es = 0 := by
    clear hlen
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [longest, total_const, ih, Rat.mul_zero, max_formula]
      simp
  have ha := longest_change (fun _ => 0) W B ℓ es hb hl hlen (fun j => by simpa [Rat.zero_add] using h j)
  simpa [hz, Rat.zero_add] using ha

structure Chains where
  cups : List (List Nat)
  caps : List (List Nat)

def Chains.cost (x : Chains) (W : Nat → Rat) := longest W x.cups + longest W x.caps

def Chains.bounded (x : Chains) (B : Rat) :=
  (∀ e ∈ x.cups, (e.length : Rat) ≤ B) ∧ (∀ e ∈ x.caps, (e.length : Rat) ≤ B)

def numerator (is : List ι) (w : ι → Rat) (C : ι → Chains) (W : Nat → Rat) :=
  weighted is w (fun i => (C i).cost W)

theorem numerator_change (is : List ι) (w v : ι → Rat) (C : ι → Chains)
    (W V : Nat → Rat) (B ℓ E δ : Rat) (hb : 0 ≤ B) (hl : 0 ≤ ℓ) (he : 0 ≤ E)
    (hlen : ∀ i ∈ is, (C i).bounded B) (h : ∀ j, V j ≤ W j + E)
    (hW : ∀ j, W j ≤ ℓ) (hv : ∀ i ∈ is, 0 ≤ v i) (ht : total is v ≤ 1)
    (hw : TV is w v ≤ 2*δ) :
    numerator is v C V ≤ numerator is w C W + (2*B*E + 4*B*ℓ*δ) := by
  have a := Rat.mul_nonneg hb he
  have b := Rat.mul_nonneg hb hl
  rw [show 4*B*ℓ*δ = 2*B*ℓ*(2*δ) by grind]
  apply weighted_change is w v _ _ _ _ _ (by grind) (by grind) hv ht _ _ hw
  · intro i hi
    have h₁ := longest_nonneg W (C i).cups
    have h₂ := longest_nonneg W (C i).caps
    have h₃ := longest_bound W B ℓ _ hb hl (hlen i hi).1 hW
    have h₄ := longest_bound W B ℓ _ hb hl (hlen i hi).2 hW
    unfold Chains.cost
    grind
  · intro i hi
    have h₁ := longest_change W V B E _ hb he (hlen i hi).1 h
    have h₂ := longest_change W V B E _ hb he (hlen i hi).2 h
    unfold Chains.cost
    grind


theorem square_dyadic (n : Nat) (h : 4 ≤ n) : n*n ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n hn ih =>
    have a := Nat.mul_le_mul_left n hn
    have hn' : 4 ≤ n := hn
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

def constant (B ℓ : Rat) := B*(8 + 32*ℓ)*4 + 16*B*ℓ

def precision (B ℓ η : Rat) :=
  (constant B ℓ / η).floor.toNat + (2*ℓ).floor.toNat + 6

private theorem lt_floor_nat (q : Rat) : q < ((q.floor.toNat+1 : Nat) : Rat) := by
  have h := Rat.lt_floor_add_one q
  have l := Rat.intCast_le_intCast.mpr
    (show q.floor + 1 ≤ ((q.floor.toNat+1 : Nat) : Int) by omega)
  rw [Rat.intCast_natCast] at l
  grind

theorem precision_ok (B ℓ η : Rat) (hη : 0 < η) :
    4 ≤ precision B ℓ η ∧ 2+2*ℓ ≤ (precision B ℓ η : Rat) ∧
    constant B ℓ < η * (precision B ℓ η : Rat) := by
  refine ⟨by unfold precision; omega, ?_, ?_⟩
  · have a := lt_floor_nat (2*ℓ)
    unfold precision
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at a ⊢
    have b : 0 ≤ ((constant B ℓ / η).floor.toNat : Rat) := Rat.natCast_nonneg
    grind
  · have a := lt_floor_nat (constant B ℓ / η)
    have b := Rat.natCast_le_natCast.mpr
      (show (constant B ℓ / η).floor.toNat + 1 ≤ precision B ℓ η by unfold precision; omega)
    apply (Rat.div_lt_iff' hη).mp
    grind


def delta (n : Nat) : Rat := (2^n : Rat)⁻¹

theorem delta_square (n : Nat) (h : 4 ≤ n) :
    0 ≤ delta n ∧ delta n * n * n ≤ 1 := by
  have hp : 0 < (2:Rat)^n := Rat.pow_pos (by decide)
  have hd := Rat.le_of_lt (Rat.inv_pos.mpr hp)
  have a := Rat.natCast_le_natCast.mpr (square_dyadic n h)
  rw [Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] at a
  have b := Rat.mul_le_mul_of_nonneg_left a hd
  unfold delta
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp)] at b
  exact ⟨hd, by rw [Rat.mul_assoc]; exact b⟩

private theorem scale_error (t B ℓ d : Rat) (hb : 0 ≤ B) (hl : 0 ≤ ℓ)
    (ht : 2+2*ℓ ≤ t) (hd : 0 ≤ d) (hs : d*t*t ≤ 1) :
    error B ℓ (suffixError d (t+ℓ) ℓ) d * t ≤ constant B ℓ := by
  have hp : 0 ≤ t := by grind
  have hdt := Rat.mul_nonneg hd hp
  have h1 := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ t by grind) hdt
  have h2 := Rat.mul_le_mul_of_nonneg_left ht hdt
  have h3 : suffixError d (t+ℓ) ℓ * t ≤ 4 := by unfold suffixError; grind
  have h4 := Rat.mul_le_mul_of_nonneg_left h3
    (Rat.mul_nonneg hb (show 0 ≤ 8+32*ℓ by grind))
  have h5 := Rat.mul_le_mul_of_nonneg_left (show d*t ≤ 1 by grind) (Rat.mul_nonneg hb hl)
  unfold error constant
  grind

theorem precision_modulus (B ℓ η : Rat) (hb : 0 ≤ B) (hl : 0 ≤ ℓ) (hη : 0 < η) :
    let t := precision B ℓ η
    error B ℓ (suffixError (delta t) (t+ℓ) ℓ) (delta t) < η := by
  obtain ⟨hn,ht,hc⟩ := precision_ok B ℓ η hη
  obtain ⟨hd,hs⟩ := delta_square _ hn
  have he := scale_error _ B ℓ _ hb hl ht hd hs
  apply Rat.lt_of_mul_lt_mul_right (c := (precision B ℓ η : Rat)) _ Rat.natCast_nonneg
  grind

end Erdos838.Core
