module

public import Tuza.Basic
public import Tuza.Mixture
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Tuza

open scoped BigOperators
open Finset

section Local

variable {V : Type*} [LinearOrder V]

private def cross (a b : Bool) : Prop := a = false ∧ b = true

/-- Order the false side increasingly and the true side decreasingly. -/
private def forward (a b : Bool) (u v : V) : Prop :=
  cross a b ∨ (a = false ∧ b = false ∧ u < v) ∨ (a = true ∧ b = true ∧ v < u)

private instance (a b : Bool) : Decidable (cross a b) := inferInstanceAs (Decidable (_ ∧ _))

private instance (a b : Bool) (u v : V) : Decidable (forward a b u v) :=
  inferInstanceAs (Decidable (cross a b ∨ (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

private theorem forward_trans {a b c : Bool} {u v w : V}
    (h : forward a b u v) (h' : forward b c v w) : forward a c u w := by
  cases a <;> cases b <;> cases c <;> simp_all [forward, cross] <;> exact lt_trans ‹_› ‹_›

private theorem forward_irrefl (a : Bool) (u : V) : ¬ forward a a u u := by
  cases a <;> simp [forward, cross]

private def light (s : Strategy) (z : ℝ) : Prop := z = 0 ∨ z < s.k

private def kept (s : Strategy) (z : ℝ) (a b : Bool) (u v : V) : Prop :=
  light s z ∨ (z < s.t ∧ forward a b u v) ∨ (z < s.d ∧ cross a b)

private noncomputable instance (s : Strategy) (z : ℝ) (a b : Bool) (u v : V) :
    Decidable (kept s z a b u v) := Classical.propDecidable _

private theorem not_all_kept (s : Strategy) (hv : s.Valid) {x y z : ℝ}
    (hs : 177 ≤ x + y + z) {a b c : Bool} {u v w : V}
    (hx : kept s x a b u v) (hy : kept s y b c v w) (hz : kept s z c a w u) : False := by
  obtain ⟨hkt, htd, hk, hd, hktd⟩ := hv
  have kt : (s.k : ℝ) ≤ s.t := by exact_mod_cast hkt
  have td : (s.t : ℝ) ≤ s.d := by exact_mod_cast htd
  have k3 : 3 * (s.k : ℝ) ≤ 177 := by exact_mod_cast hk
  have k2d : 2 * (s.k : ℝ) + s.d ≤ 177 := by exact_mod_cast hd
  have ktd : (s.k : ℝ) + s.t + s.d ≤ 177 := by exact_mod_cast hktd
  have lk {r : ℝ} (h : light s r) : r ≤ s.k :=
    h.elim (fun hr => hr.symm ▸ Nat.cast_nonneg _) le_of_lt
  have lks {r : ℝ} (h : light s r) (hp : 0 < s.k) : r < s.k :=
    h.elim (fun hr => hr.symm ▸ Nat.cast_pos.mpr hp) id
  have all_light (h₁ : light s x) (h₂ : light s y) (h₃ : light s z) : False := by
    by_cases h : s.k = 0
    · simp only [h, Nat.cast_zero] at k3 ⊢
      have h0 : (s.k : ℝ) = 0 := by simp [h]
      linarith only [hs, h0, lk h₁, lk h₂, lk h₃]
    · linarith only [hs, k3, lks h₁ (Nat.pos_of_ne_zero h), lk h₂, lk h₃]
  have not_cross₂ {a b c : Bool} (h : cross a b) (h' : cross b c) : False := by
    have hh := h.2.symm.trans h'.1
    contradiction
  have no_cycle (h₁ : forward a b u v) (h₂ : forward b c v w) (h₃ : forward c a w u) : False :=
    forward_irrefl a u (forward_trans (forward_trans h₁ h₂) h₃)
  rcases hx with hx | ⟨hx, fox⟩ | ⟨hx, bx⟩ <;>
    rcases hy with hy | ⟨hy, foy⟩ | ⟨hy, by'⟩ <;>
    rcases hz with hz | ⟨hz, foz⟩ | ⟨hz, bz⟩
  all_goals first
    | exact all_light hx hy hz
    | exact not_cross₂ bx by'
    | exact not_cross₂ by' bz
    | exact not_cross₂ bz bx
    | exact no_cycle (by first | exact fox | exact Or.inl bx)
        (by first | exact foy | exact Or.inl by') (by first | exact foz | exact Or.inl bz)
    | (try have hx' := lk hx); (try have hy' := lk hy); (try have hz' := lk hz);
      linarith [hs, kt, td, k3, k2d, ktd]

private theorem sum_four (f : Bool → Bool → ℝ) :
    (∑ p : Bool × Bool, f p.1 p.2) = f false false + f false true + f true false + f true true := by
  simp [Fintype.sum_prod_type, Fintype.univ_bool, add_left_comm, add_comm]

variable [Fintype V]

private noncomputable def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

/-- Only the two endpoints enter an arc's deletion rule. Each bit pair is equally frequent. -/
private theorem mean_endpoints {u v : V} (h : u ≠ v) (f : Bool → Bool → ℝ) :
    mean (fun b : V → Bool => f (b u) (b v)) =
      (f false false + f false true + f true false + f true true) / 4 := by
  let v' : {j : V // j ≠ u} := ⟨v, h.symm⟩
  let R := {j : {j : V // j ≠ u} // j ≠ v'} → Bool
  let equiv : (V → Bool) ≃ (Bool × Bool) × R :=
    (Equiv.funSplitAt u Bool).trans <|
      (Equiv.prodCongr (Equiv.refl Bool) (Equiv.funSplitAt v' Bool)).trans <|
        (Equiv.prodAssoc Bool Bool R).symm
  have sums := Fintype.sum_equiv equiv (fun b => f (b u) (b v))
    (fun b => f b.1.1 b.1.2) (fun _ => rfl)
  have cards := Fintype.card_congr equiv
  have rpos : (0 : ℝ) < Fintype.card R := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩ : 0 < Fintype.card R)
  rw [mean, sums, cards, Fintype.sum_prod_type]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Nat.reduceMul, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [sum_four]
  field_simp

omit [Fintype V] in
private theorem forward_payoff {u v : V} (h : u ≠ v) :
    (∑ p : Bool × Bool, if forward p.1 p.2 u v then (0 : ℝ) else 1) = 2 := by
  classical
  rw [sum_four (fun a b => if forward a b u v then 0 else 1)]
  rcases lt_or_gt_of_ne h with hh | hh <;> simp [forward, cross, hh, hh.not_gt] <;> norm_num

private theorem cross_payoff :
    (∑ p : Bool × Bool, if cross p.1 p.2 then (0 : ℝ) else 1) = 3 := by
  classical
  rw [sum_four (fun a b => if cross a b then 0 else 1)]
  norm_num [cross]

private theorem mean_delete (s : Strategy) (hs : s.Valid) (z : ℝ) {u v : V} (h : u ≠ v) :
    mean (fun b : V → Bool => if kept s z (b u) (b v) u v then (0 : ℝ) else 1) = prob s z := by
  classical
  let f : Bool → Bool → ℝ := fun a b => if kept s z a b u v then 0 else 1
  rw [mean_endpoints h f, ← sum_four f]
  dsimp only [f]
  have kt : (s.k : ℝ) ≤ s.t := by exact_mod_cast hs.1
  have td : (s.t : ℝ) ≤ s.d := by exact_mod_cast hs.2.1
  by_cases hz : z = 0
  · simp [kept, light, hz, prob]
  by_cases hk : z < s.k
  · simp [kept, light, hk, prob, hz, quarters, not_le.mpr hk,
      not_le.mpr (hk.trans_le kt), not_le.mpr (hk.trans_le (kt.trans td))]
  by_cases ht : z < s.t
  · have equiv (a b : Bool) : kept s z a b u v ↔ forward a b u v := by
      simp only [kept, light, hz, hk, ht, false_or, true_and]
      exact or_iff_left_of_imp (fun hb => Or.inl hb.2)
    simp only [equiv, forward_payoff h, prob, hz, ite_false, quarters,
      not_le.mpr ht, not_le.mpr (ht.trans_le td), le_of_not_gt hk, ite_true, Nat.cast_ofNat]
  by_cases hd : z < s.d
  · simp only [kept, light, hz, hk, ht, hd, false_or, false_and, true_and, cross_payoff,
      prob, ite_false, quarters, not_le.mpr hd, le_of_not_gt ht, ite_true, Nat.cast_ofNat]
  simp [kept, light, hz, hk, ht, hd, prob, quarters, le_of_not_gt hd]

end Local

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable (G : Digraph V E)

private noncomputable def deleted [LinearOrder V] (s : Strategy) (z : E → ℝ) (b : V → Bool) :
    Finset E := by
  classical
  exact univ.filter fun e => ¬ kept s (z e) (b (G.tail e)) (b (G.head e)) (G.tail e) (G.head e)

omit [Fintype V] in
private theorem deleted_covers [LinearOrder V] (s : Strategy) (hv : s.Valid) (z : E → ℝ)
    (b : V → Bool) (hc : ∀ C : G.Triangle, 177 ≤ ∑ e ∈ C.val, z e) :
    G.Covers (deleted G s z b) := by
  classical
  intro C
  have h := hc C
  obtain ⟨a, c, d, he, h₁, h₂, h₃⟩ := C.property
  have distinct := G.cycle_distinct h₁ h₂ h₃
  rw [he, sum_insert (by simp [distinct.1, distinct.2.2.symm]),
    sum_insert (by simp [distinct.2.1]), sum_singleton] at h
  by_contra! H
  have Hk (e : E) (hm : e ∈ C.val) :
      kept s (z e) (b (G.tail e)) (b (G.head e)) (G.tail e) (G.head e) := by
    simpa [deleted] using H e hm
  have ha := Hk a (by simp [he])
  have hb := Hk c (by simp [he])
  have hd := Hk d (by simp [he])
  rw [h₁] at ha
  rw [h₂] at hb
  rw [h₃] at hd
  exact not_all_kept s hv (by simpa only [add_assoc] using h) ha hb hd

omit [DecidableEq E] in
private theorem average_cost [LinearOrder V] (s : Strategy) (hs : s.Valid) (z w : E → ℝ) :
    mean (fun b : V → Bool => ∑ e ∈ deleted G s z b, w e) = ∑ e, prob s (z e) * w e := by
  unfold mean
  simp only [deleted, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have h (b : V → Bool) :
      (if ¬ kept s (z e) (b (G.tail e)) (b (G.head e)) (G.tail e) (G.head e) then w e else 0) =
      (if kept s (z e) (b (G.tail e)) (b (G.head e)) (G.tail e) (G.head e) then 0 else 1) * w e := by
    split_ifs <;> simp_all
  simp_rw [h, ← Finset.sum_mul, mul_div_right_comm]
  rw [← mean, mean_delete s hs _ (G.loopless e)]

/-- Every feasible scaled cover rounds to an integral cover of cost at most the mixed mean. -/
theorem rounding (z w : E → ℝ) (hc : ∀ C : G.Triangle, 177 ≤ ∑ e ∈ C.val, z e) :
    ∃ F : Finset E, G.Covers F ∧
      (∀ F' : Finset E, G.Covers F' → (∑ e ∈ F, w e) ≤ ∑ e ∈ F', w e) ∧
      (∑ e ∈ F, w e) ≤ ∑ e, profile (z e) * w e := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let S := (univ : Finset (Finset E)).filter G.Covers
  have hu : G.Covers univ := by
    intro C
    obtain ⟨a, b, c, he, _⟩ := C.property
    exact ⟨a, by simp [he], mem_univ _⟩
  obtain ⟨F, hF, hmin⟩ := S.exists_min_image (fun F => ∑ e ∈ F, w e)
    ⟨univ, by simp [S, hu]⟩
  refine ⟨F, (mem_filter.mp hF).2, fun F' hF' => hmin F' (mem_filter.mpr ⟨mem_univ _, hF'⟩), ?_⟩
  let cost := ∑ e ∈ F, w e
  have lower (s : Strategy) (hs : s.Valid) : cost ≤ ∑ e, prob s (z e) * w e := by
    rw [← average_cost G s hs z w]
    have h (b : V → Bool) := hmin (deleted G s z b) (by simp [S, deleted_covers G s hs z b hc])
    have hp : 0 < (Fintype.card (V → Bool) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩ : 0 < Fintype.card (V → Bool))
    unfold mean
    apply (le_div_iff₀ hp).mpr
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum fun b (_ : b ∈ univ) => h b)
  have sum_lower (l : List Strategy) (hl : ∀ s ∈ l, s.Valid) :
      (l.map fun s => (s.weight : ℝ) * cost).sum ≤
        (l.map fun s => (s.weight : ℝ) * ∑ e, prob s (z e) * w e).sum := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (mul_le_mul_of_nonneg_left (lower s (hl s (by simp))) (by positivity))
        (ih fun x hx => hl x (by simp [hx]))
  have lhs (l : List Strategy) : (l.map fun s => (s.weight : ℝ) * cost).sum =
      ((l.map Strategy.weight).sum : ℝ) * cost := by
    induction l with
    | nil => simp
    | cons s l ih => simp [ih, Nat.cast_add, add_mul]
  have rhs (l : List Strategy) :
      (l.map fun s => (s.weight : ℝ) * ∑ e, prob s (z e) * w e).sum =
        ∑ e, (l.map fun s => (s.weight : ℝ) * prob s (z e)).sum * w e := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Finset.mul_sum]
      simp [add_mul, mul_assoc, Finset.sum_add_distrib]
  have h := sum_lower mixture mixture_valid
  rw [lhs, rhs, mixture_weight] at h
  change cost ≤ _
  simp only [profile, div_mul_eq_mul_div, ← Finset.sum_div]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10944)).mpr
  simpa [mul_comm] using h

end Graph

end Tuza
