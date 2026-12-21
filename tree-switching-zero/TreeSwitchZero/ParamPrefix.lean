module

public import TreeSwitchZero.ParamShift

@[expose] public section


/-! Integer shifts from a prefix of exchanges. A denominator from the
translated single-step formula is a shifted weight for that prefix. -/
namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial Primitive Primitive.Poly
noncomputable section
variable {J ι V : Type}

open Exchange
variable [DecidableEq ι]

def changes : List (ι × ι) → ι → ℝ
  | [], _ => 0
  | p :: ps, i => changes ps i + (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0)

lemma changes_append (ps : List (ι × ι)) (p : ι × ι) (i : ι) :
    changes (ps ++ [p]) i = changes ps i + (if i = p.1 then 1 else 0) -
      (if i = p.2 then 1 else 0) := by
  induction ps with
  | nil => simp [changes]
  | cons a ps ih => rw [List.cons_append,changes,ih,changes]; ring

lemma sum_changes (ps : List (ι × ι)) (F : Finset ι) :
    ∑ i ∈ F, changes ps i = ((ps.map (shift F)).sum : ℤ) := by
  induction ps with
  | nil => simp [changes]
  | cons p ps ih =>
    simp only [changes, sum_sub_distrib, sum_add_distrib, ih, sum_ite_eq',
      List.map_cons, List.sum_cons, shift]
    push_cast
    ring

lemma possible_shift {order pre post : List (ι × ι)} {p : ι × ι}
    (hpre : pre ≠ []) (hs : order = pre ++ p :: post)
    (F : Finset ι) (hh : p.1 ∈ F) (hb : p.2 ∉ F) :
    Possible order (∑ i ∈ F, (X i + C (changes pre i - if i = p.2 then 1 else 0) :
      MvPolynomial ι ℝ)) := by
  refine ⟨F,pre,p,post,hs,hpre,decide_eq_true ⟨hh,hb⟩,?_⟩
  rw [sum_add_distrib, ← map_sum, sum_sub_distrib, sum_changes, sum_ite_eq', ite_eq_right hb,
    sub_zero]
  rfl

lemma possible_ne {order : List (ι × ι)} {q : MvPolynomial ι ℝ} (hq : Possible order q) :
    q ≠ 0 := by
  obtain ⟨F,pre,p,post,_,_,he,rfl⟩ := hq
  intro hz
  have h := congrArg (eval (fun _ => (0 : ℝ))) hz
  rw [map_add, Exchange.origin, zero_add, eval_C, map_zero] at h
  rw [h, map_zero, add_zero] at hz
  exact (prime_weight ⟨_, (of_decide_eq_true he).1⟩).ne_zero hz

variable [DecidableEq V]

lemma log_mul {x y : RatFun V} (hx : x ≠ 0) (hy : y ≠ 0) (j : V) :
    logarithm (x*y) j = logarithm x j + logarithm y j := by
  simp only [logarithm,log_product]
  field_simp

variable [Fintype ι] {a : ι → Pol V} {q : Pol V} {pre : List (ι × ι)} {g : RatFun V}

def Tracks (a : ι → Pol V) (q : Pol V) (pre : List (ι × ι)) (g : RatFun V) : Prop :=
  ∀ j, logarithm g j = ∑ i, scalar (changes pre i) * twist a q i j

lemma tracks_one (a : ι → Pol V) (q : Pol V) : Tracks a q [] 1 := by
  intro j
  have h := log_scalar (V := V) j 1
  simp [scalar] at h
  simp [logarithm,h,changes,scalar]

lemma Tracks.next (ht : Tracks a q pre g) (hg : g ≠ 0)
    (ha : ∀ i, a i ≠ 0) (p : ι × ι) :
    Tracks a q (pre ++ [p]) (g * (inc (a p.1) / inc (a p.2))) := by
  intro j
  rw [log_mul hg (div_ne_zero (inc_ne (ha _)) (inc_ne (ha _))), ht,
    log_ratio _ _ (inc_ne (ha _)) (inc_ne (ha _))]
  simp only [changes_append, scalar, map_sub, map_add, apply_ite C, apply_ite inc,
    map_zero, map_one, sub_mul, add_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    sum_add_distrib, sum_ite_eq', mem_univ, ite_true, twist, Pi.sub_apply]
  ring

lemma Tracks.translate (ht : Tracks a q pre g) (hg : g ≠ 0)
    (ha : ∀ i, a i ≠ 0) (hq : q ≠ 0) (b : ι) (j : V) :
    logarithm (g * (inc q / inc (a b))) j =
      ∑ i, scalar (changes pre i - if i = b then 1 else 0) * twist a q i j := by
  rw [log_mul hg (div_ne_zero (inc_ne hq) (inc_ne (ha _))), ht,
    log_ratio _ _ (inc_ne hq) (inc_ne (ha _))]
  simp only [scalar, map_sub, apply_ite C, apply_ite inc, map_zero, map_one, sub_mul,
    ite_mul, zero_mul, one_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
    twist, Pi.sub_apply]
  ring

end
end TreeSwitchZero.Residue.Forms
