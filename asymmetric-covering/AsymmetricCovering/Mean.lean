module

public import AsymmetricCovering.Queries
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A backward exposure estimate. Charge one extra vertex per query batch.
This gives a slightly larger constant than Ye's chain count. -/
@[expose] public section
namespace AsymmetricCovering.Offers
open Finset
variable {E V B A : Type} [DecidableEq V] [DecidableEq B]
variable (o : Offers E V B A) (P : Finset E)

def mass : ℕ → (List E → ℕ) → ℕ
  | 0, f => f []
  | j+1, f => ∑ e ∈ P, mass j (fun es => f (e :: es))

theorem mass_mono (j : ℕ) (f g : List E → ℕ) (h : ∀ es, f es ≤ g es) :
    mass P j f ≤ mass P j g := by
  induction j generalizing f g with
  | zero => exact h []
  | succ j ih =>
    rw [mass, mass]
    exact sum_le_sum fun e _ => ih _ _ (fun es => h (e :: es))

theorem mass_const (j c : ℕ) : mass P j (fun _ => c) = P.card^j * c := by
  induction j with
  | zero => simp [mass]
  | succ j ih => simp [mass, ih, pow_succ]; ring

theorem mass_add (j : ℕ) (f g : List E → ℕ) :
    mass P j (fun es => f es + g es) = mass P j f + mass P j g := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih => simp only [mass, ih, sum_add_distrib]

omit [DecidableEq B] in
theorem hit_bound (d : ℕ)
    (hd : ∀ v, (P.filter fun e => v ∈ o.vertices e).card ≤ d) (S : Finset V) :
    ∑ e ∈ P, (if Disjoint S (o.vertices e) then 0 else 1 : ℕ) ≤ S.card * d := by
  calc
    _ ≤ ∑ e ∈ P, ∑ v ∈ S, (if v ∈ o.vertices e then 1 else 0 : ℕ) := by
      refine sum_le_sum fun e _ => ?_
      split
      · exact Nat.zero_le _
      · rename_i h
        obtain ⟨v,hv,he⟩ := Finset.not_disjoint_iff.mp h
        simpa [he] using single_le_sum (f := fun w => if w ∈ o.vertices e then 1 else 0)
          (fun _ _ => Nat.zero_le _) hv
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s := S) (fun v _ => hd v)

theorem mass_bound (a k d : ℕ) (ha : ∀ e ∈ P, (o.reads e).card ≤ a)
    (hk : ∀ e ∈ P, (o.vertices e).card ≤ k)
    (hd : ∀ v, (P.filter fun e => v ∈ o.vertices e).card ≤ d)
    (j : ℕ) (S : Finset V) :
    mass P j (fun es => (o.queries es S).card + a * S.card) ≤
      a * S.card * (P.card + (k+1)*d)^j := by
  induction j generalizing S with
  | zero => simp [mass, queries]
  | succ j ih =>
    let D := (P.card + (k+1)*d)^j
    have hD : P.card^j ≤ D := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
    rw [mass]
    calc
      _ ≤ ∑ e ∈ P, (a * S.card * D +
          (if Disjoint S (o.vertices e) then 0 else 1 : ℕ) * (a * (k+1) * D)) := by
        refine sum_le_sum fun e he => ?_
        by_cases h : Disjoint S (o.vertices e)
        · simpa [queries, h, D] using ih S
        · let U := S ∪ o.vertices e
          have hu : U.card ≤ S.card + k :=
            (card_union_le _ _).trans (Nat.add_le_add_left (hk e he) _)
          calc
            _ ≤ mass P j (fun es => ((o.queries es U).card + a * U.card) + a) := by
              apply mass_mono
              intro es
              rw [queries, ite_eq_right h]
              have hc := card_union_le (o.reads e) (o.queries es U)
              have hl : S.card ≤ U.card := card_le_card subset_union_left
              change (o.reads e ∪ o.queries es U).card + _ ≤ _
              have := Nat.mul_le_mul_left a hl
              have := ha e he
              omega
            _ ≤ a * (S.card + k) * D + D * a := by
              rw [mass_add P j (fun es => (o.queries es U).card + a * U.card) (fun _ => a),
                mass_const]
              exact Nat.add_le_add ((ih U).trans
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))) (Nat.mul_le_mul_right _ hD)
            _ = _ := by rw [ite_eq_right h]; ring
      _ ≤ P.card * (a * S.card * D) + S.card * d * (a * (k+1) * D) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (o.hit_bound P d hd S)) _
      _ = _ := by rw [pow_succ]; unfold D; ring

/-- The uniform average over all independent offer lists is bounded independently
of the number of states and the size or law of each table entry. -/
theorem mean_queries (a k d N s : ℕ) (v : V) (hn : 0 < N) (hp : 0 < P.card)
    (hsize : P.card = N * d)
    (ha : ∀ e ∈ P, (o.reads e).card ≤ a)
    (hk : ∀ e ∈ P, (o.vertices e).card ≤ k)
    (hd : ∀ w, (P.filter fun e => w ∈ o.vertices e).card ≤ d) :
    (mass P (s*N) (fun es => (o.queries es {v}).card) : ℝ) / (P.card : ℝ)^(s*N)
      ≤ a * Real.exp ((s : ℝ) * (k+1)) := by
  have hm := (mass_mono P (s*N) _ _ (fun es =>
    Nat.le_add_right (o.queries es {v}).card (a * ({v} : Finset V).card))).trans
      (o.mass_bound P a k d ha hk hd (s*N) {v})
  rw [card_singleton, mul_one] at hm
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hp' : (0 : ℝ) < P.card := by exact_mod_cast hp
  have he : (P.card : ℝ) + (k+1 : ℝ)*d ≤
      Real.exp (((k : ℝ)+1)/N) * P.card := by
    have eq : (P.card : ℝ) = N * (d : ℝ) := by exact_mod_cast hsize
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hp'.le)
    rw [eq]
    apply le_of_eq
    field_simp
    ring
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (a : ℝ) * (P.card + ((k : ℝ)+1)*d)^(s*N) := by exact_mod_cast hm
    _ ≤ (a : ℝ) * (Real.exp (((k : ℝ)+1)/N) * P.card)^(s*N) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
      congr 3
      push_cast
      field_simp

end AsymmetricCovering.Offers
