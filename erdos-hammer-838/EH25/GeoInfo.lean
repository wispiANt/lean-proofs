module

public import EH25.GeoConditional

/-!
A finite version of the information accounting in EXTRACTION. All
information quantities are exponentiated after multiplying by the
population size. A context is an arbitrary finite observation function.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core
variable {X A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

def volume (xs : List X) (a : X → A) :=
  prod xs (fun x => freq xs a (a x))

theorem volume_p (xs : List X) (a : X → A) : 0 < volume xs a :=
  prod_pos _ _ (freq_p xs a)

theorem chain (xs : List X) (a : X → A) (b : X → B) :
    like xs a b * volume xs a = volume xs (pair a b) := by
  unfold like volume
  rw [← prod_mul]
  apply prod_eq
  exact fun x hx => Rat.div_mul_cancel (Rat.ne_of_gt (freq_p xs a x hx))

theorem volume_eq (xs : List X) (a : X → A) (b : X → B)
    (e : ∀ x ∈ xs, ∀ y ∈ xs, a x = a y ↔ b x = b y) :
    volume xs a = volume xs b := by
  apply prod_eq
  intro x hx
  apply total_eq
  intro y hy
  simp only [e y hy x hx]

theorem mul_cancel_p {a b c : Rat} (e : a*c = b*c) (h : 0 < c) : a = b :=
  Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [e]; exact Rat.le_refl) h)
    (Rat.le_of_mul_le_mul_right (by rw [e]; exact Rat.le_refl) h)

theorem symmetry (xs : List X) (a : X → A) (b : X → B) (c : X → C) :
    like xs (pair a b) c * like xs a b = like xs (pair a c) b * like xs a c := by
  apply mul_cancel_p _ (volume_p xs a)
  rw [Rat.mul_assoc, chain, chain, Rat.mul_assoc, chain, chain]
  apply volume_eq
  intros
  simp only [pair, Prod.mk.injEq]
  grind

/-- The exponentiated information I(B;C | A). -/
def gain (xs : List X) (a : X → A) (b : X → B) (c : X → C) :=
  like xs (pair a c) b / like xs a b

theorem gain_eq (xs : List X) (a : X → A) (b : X → B) (c : X → C) :
    gain xs a b c * like xs a b = like xs (pair a c) b :=
  Rat.div_mul_cancel (Rat.ne_of_gt (like_p xs a b))

theorem gain_symm (xs : List X) (a : X → A) (b : X → B) (c : X → C) :
    gain xs a b c = gain xs a c b := by
  apply mul_cancel_p _ (Rat.mul_pos (like_p xs a b) (like_p xs a c))
  rw [← Rat.mul_assoc,gain_eq, Rat.mul_comm (like xs a b),← Rat.mul_assoc,gain_eq,symmetry]

theorem gain_ge (xs : List X) (a : X → A) (b : X → B) (c : X → C) :
    1 ≤ gain xs a b c := by
  apply Rat.le_of_mul_le_mul_right _ (like_p xs a b)
  rw [gain_eq, Rat.one_mul]
  exact refine_like xs a b (pair a c) fun _ _ _ _ e => congrArg Prod.fst e

theorem gain_nn (xs : List X) (a : X → A) (b : X → B) (c : X → C) :
    0 ≤ gain xs a b c :=
  Rat.le_trans (by decide) (gain_ge xs a b c)

variable {V T R : Type} [DecidableEq V] [DecidableEq T] [DecidableEq R]

/-- Reveal f(T), while V denotes past selected cells. The excess over
I(B;V | A) can be paid from the information about T in B given A,V. -/
theorem split_gain (xs : List X) (a : X → A) (b : X → B)
    (v : X → V) (t : X → T) (r : X → R)
    (revealed : ∀ x ∈ xs, ∀ y ∈ xs, t x = t y → r x = r y) :
    gain xs a b r * like xs (pair a v) t ≤
      gain xs a b v * like xs (pair (pair a v) b) t := by
  have first : gain xs a b r ≤ gain xs a b v * gain xs (pair a v) b t := by
    apply Rat.le_of_mul_le_mul_right _ (like_p xs a b)
    rw [gain_eq, Rat.mul_comm (gain xs a b v), Rat.mul_assoc, gain_eq, gain_eq]
    apply refine_like
    intro x hx y hy e
    simp only [pair, Prod.mk.injEq] at *
    exact ⟨e.1.1,revealed x hx y hy e.2⟩
  rw [gain_symm xs (pair a v) b t] at first
  have u := Rat.mul_le_mul_of_nonneg_right first (Rat.le_of_lt (like_p xs (pair a v) t))
  rwa [Rat.mul_assoc (gain xs a b v), gain_eq] at u

/-- A selected exposure after the chain draw. The old one-band context
is 'base', the sampled cell 'cell', and 'past' collects previous selected
cells. Different exposures may use different functions. -/
structure Exposure (X A B V R : Type) where
  base : X → A
  cell : X → B
  past : X → V
  register : X → R

namespace Exposure
variable (e : Exposure X A B V R)

def before := pair e.base e.past
def after := pair e.before e.cell

def loss (xs : List X) := gain xs e.base e.cell e.register
def noise (xs : List X) := gain xs e.base e.cell e.past

end Exposure


/-- Context can also grow through ordinary observations between selected
tests. The condition concerns the reduced transcript (base, past cells).
It does not assert that the new register is part of that transcript. -/
def Follows (xs : List X) (e f : Exposure X A B V R) :=
  ∀ x ∈ xs, ∀ y ∈ xs, f.before x = f.before y → e.after x = e.after y

theorem account (xs : List X) (t : X → T) (es : List (Exposure X A B V R))
    (ordered : es.Pairwise (Follows xs))
    (read : ∀ e ∈ es, ∀ x ∈ xs, ∀ y ∈ xs, t x = t y → e.register x = e.register y)
    (u : Rat) (nonneg : 0 ≤ u) (unit : u ≤ 1)
    (start : ∀ e ∈ es, u ≤ like xs e.before t) :
    prod es (fun e => e.loss xs) * u ≤ prod es (fun e => e.noise xs) := by
  induction es generalizing u with
  | nil => simpa [prod] using unit
  | cons e es ih =>
    obtain ⟨follow,rest⟩ := List.pairwise_cons.mp ordered
    have after := ih rest (fun f hf => read f (by simp [hf])) _
      (Rat.le_of_lt (like_p xs e.after t)) (like_le xs e.after t)
      (fun f hf => refine_like xs e.after t f.before (follow f hf))
    have step : e.loss xs * like xs e.before t ≤ e.noise xs * like xs e.after t :=
      split_gain xs e.base e.cell e.past t e.register (read e (by simp))
    have a := Rat.mul_le_mul_of_nonneg_left (start e (by simp))
      (gain_nn xs e.base e.cell e.register)
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a step)
      (Rat.le_of_lt (prod_pos es (fun f => f.loss xs) (fun f _ =>
        show 0 < gain xs f.base f.cell f.register by have := gain_ge xs f.base f.cell f.register; grind)))
    have c := Rat.mul_le_mul_of_nonneg_left after (gain_nn xs e.base e.cell e.past)
    rw [prod,prod]
    unfold Exposure.loss Exposure.noise at *
    grind

theorem transcript (xs : List X) (t : X → T) (ts : List T)
    (distinct : ts.Nodup) (covers : ∀ x ∈ xs, t x ∈ ts) (nonempty : 0 < ts.length)
    (es : List (Exposure X A B V R))
    (ordered : es.Pairwise (Follows xs))
    (read : ∀ e ∈ es, ∀ x ∈ xs, ∀ y ∈ xs, t x = t y → e.register x = e.register y) :
    prod es (fun e => e.loss xs) ≤
      prod es (fun e => e.noise xs) * (ts.length:Rat)^xs.length := by
  let k := (ts.length:Rat)^xs.length
  have p : 0 < k := Rat.pow_pos (Rat.natCast_pos.mpr nonempty)
  have one : 1 ≤ k := by
    have u := Rat.natCast_le_natCast.mpr (show 1 ≤ ts.length by omega)
    have v := pow_mono (show (0:Rat) ≤ 1 by decide) (show 1 ≤ (ts.length:Rat) by simpa using u) xs.length
    rwa [one_pow] at v
  have tiny : k⁻¹ ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt p), Rat.one_mul]
  have first (e : Exposure X A B V R) : k⁻¹ ≤ like xs e.before t := by
    apply Rat.le_of_mul_le_mul_left _ p
    rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)]
    exact uniform xs ts e.before t distinct covers nonempty
  have a := account xs t es ordered read _ (Rat.le_of_lt (Rat.inv_pos.mpr p)) tiny
    (fun e _ => first e)
  have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt p)
  rwa [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.mul_one] at b

end EH25.Geo
