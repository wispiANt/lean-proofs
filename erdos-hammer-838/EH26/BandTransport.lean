module

public import EH26.BandMotion

/-! One record-position displacement on a finite census.
The census is unnormalized. All estimates use denominator T*U. -/

@[expose] public section
namespace EH26.Band.Posterior
open Erdos838.Geometry Erdos838.Core

variable {k d : Nat} {F : Frame k d} (P : Posterior F)
variable {ys : List Point} {i t T R j U : Nat}

private theorem count_loss {α : Type} (l : List α) (ok : α → Bool) (f : α → Rat) (c : Rat)
    (h : ∀ x ∈ l, 0 ≤ f x ∧ (¬ok x → c ≤ f x)) :
    c * ((l.length:Rat) - (l.filter ok).length) ≤ total l f := by
  induction l with
  | nil => simp [total]; grind
  | cons x l ih =>
    obtain ⟨nn,yes⟩ := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    rw [total,List.filter_cons]
    split
    · rw [List.length_cons,List.length_cons,Rat.natCast_add,Rat.natCast_add]
      grind
    · rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
      grind

private theorem finish {n l b h r a m u : Rat}
    (pa : 0 < a) (pr : 0 ≤ r) (pu : 0 ≤ u)
    (room : r*a ≤ m) (eq : h = u*a) (overflow : n ≤ l+h)
    (loss : r*a*(l-b) ≤ 5*m*h + 5*m*h) : r*(n-b) ≤ 11*(m*u) := by
  have o := Rat.mul_le_mul_of_nonneg_left overflow (Rat.mul_nonneg pr (Rat.le_of_lt pa))
  have p := Rat.mul_le_mul_of_nonneg_right room (Rat.mul_nonneg pu (Rat.le_of_lt pa))
  subst h
  apply Rat.le_of_mul_le_mul_right _ pa
  grind

theorem transport (sub : ys ⊆ P.xs) (o : P.Sorted ys i)
    (tracks : ∀ x ∈ ys, ∀ y ∈ ys, P.track i x = P.track i y)
    (dom : P.Dominated ys (T*U)) (light : ∀ z ∈ P.xs, 2*(T:Rat)*P.μ z ≤ 1)
    (pu : 0 < U) (pt : 0 < t) (pr : 0 < R) (room : R*(R^j)*t ≤ T) :
    ∃ pairs : List (Point × Point), (pairs.map Prod.fst).Sublist ys ∧
      (pairs.map Prod.snd).Sublist ys ∧
      (∀ z ∈ pairs, ∀ r ∈ [i,i+1], P.Moved t T r R j z.1 z.2) ∧
      (R:Rat)*((ys.length:Rat) - pairs.length) ≤ 11*((T*U:Nat):Rat) := by
  classical
  let h := U*(R^j)
  let l := slide ys h
  let ok := fun z : Point × Point =>
    decide (∀ r ∈ [i,i+1], P.Moved t T r R j z.1 z.2)
  let f := P.bill t T i R (R^j)
  let g := P.bill t T (i+1) R (R^j)
  let c := (R:Rat)*((R^j:Nat):Rat)
  have paid' (z) (hz : z ∈ l) : 0 ≤ f z + g z ∧ (¬ok z → c ≤ f z + g z) := by
    obtain ⟨x,y⟩ := z
    obtain ⟨a,b⟩ := P.paid sub o dom light pu pt hz
    obtain ⟨d',e⟩ := P.paid sub (P.second_order sub o tracks) dom light pu pt hz
    refine ⟨Rat.add_nonneg a d',?_⟩
    intro no
    unfold f g c
    by_cases m : P.Moved t T i R j x y
    · have n : ¬P.Moved t T (i+1) R j x y := by
        intro w
        apply no
        simp [ok,m,w]
      have := e n
      grind
    have := b m
    grind
  have lost := count_loss l ok (fun z => f z + g z) c paid'
  rw [total_add] at lost
  have add {a b c d : Rat} (h : a ≤ c) (g : b ≤ d) : a+b ≤ c+d := by grind
  have b := Rat.le_trans lost (add (P.bill_total sub pt room i h)
    (P.bill_total sub pt room (i+1) h))
  have sub' : (l.filter ok).Sublist l := List.filter_sublist
  refine ⟨l.filter ok,?_,?_,fun _ hz => by simpa only [ok,decide_eq_true_eq] using (List.mem_filter.mp hz).2,?_⟩
  · have a := sub'.map Prod.fst
    unfold l at a
    rw [slide_fst] at a
    exact a.trans (List.take_sublist ..)
  · have a := sub'.map Prod.snd
    unfold l at a
    rw [slide_snd] at a
    exact a.trans (List.drop_sublist ..)
  · have a := Rat.natCast_le_natCast.mpr (show ys.length ≤ l.length + h by
      rw [show l = slide ys h from rfl,slide_length]; omega)
    rw [Rat.natCast_add] at a
    have e := Rat.natCast_le_natCast.mpr (Nat.le_trans (Nat.le_mul_of_pos_right _ pt) room)
    rw [Rat.natCast_mul] at e
    rw [Rat.natCast_mul]
    exact finish (Rat.natCast_pos.mpr (Nat.pow_pos pr)) Rat.natCast_nonneg Rat.natCast_nonneg
      e (Rat.natCast_mul ..) a b

end EH26.Band.Posterior
