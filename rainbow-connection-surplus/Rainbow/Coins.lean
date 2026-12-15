module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open Finset
namespace Rainbow
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def mass (p : E → ℚ) (e : E) (b : Bool) : ℚ := if b then p e else 1 - p e

def wt (p : E → ℚ) (c : E → Bool) : ℚ := ∏ e, mass p e (c e)

def avg (p : E → ℚ) (f : (E → Bool) → ℚ) : ℚ := ∑ c, wt p c * f c

lemma total (p : E → ℚ) : ∑ c, wt p c = 1 := by
  unfold wt
  rw [← Fintype.prod_sum (κ := fun _ : E => Bool) (mass p)]
  simp [mass]

lemma avg_const (p : E → ℚ) (x : ℚ) : avg p (fun _ => x) = x := by
  unfold avg
  rw [← sum_mul, total, one_mul]

lemma avg_add (p : E → ℚ) (f g : (E → Bool) → ℚ) :
    avg p (fun c => f c + g c) = avg p f + avg p g := by
  simp [avg, mul_add, sum_add_distrib]

/-- Swap a coordinate with a fresh coin to factor an expectation. -/
lemma avg_mul (p : E → ℚ) (e : E) (f : Bool → ℚ) (g : (E → Bool) → ℚ)
    (hg : ∀ c b, g (Function.update c e b) = g c) :
    avg p (fun c => f (c e) * g c) =
      (∑ b, mass p e b * f b) * avg p g := by
  let swap : ((E → Bool) × Bool) → ((E → Bool) × Bool) :=
    fun x => (Function.update x.1 e x.2, x.1 e)
  have inv : Function.Involutive swap := by
    rintro ⟨c,b⟩
    simp [swap]
  have hw (c : E → Bool) (b : Bool) :
      wt p (Function.update c e b) * mass p e (c e) = wt p c * mass p e b := by
    unfold wt
    rw [← mul_prod_erase _ _ (mem_univ e), ← mul_prod_erase _ (fun i => mass p i (c i)) (mem_univ e)]
    rw [Function.update_self]
    have h : ∏ i ∈ univ.erase e, mass p i (Function.update c e b i) =
        ∏ i ∈ univ.erase e, mass p i (c i) :=
      prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [h]
    ring
  let F := fun x : (E → Bool) × Bool => wt p x.1 * (f (x.1 e) * g x.1) * mass p e x.2
  have h := Equiv.sum_comp (inv.toPerm) F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have hs (c : E → Bool) (b : Bool) :
      F ((inv.toPerm) (c,b)) = mass p e b * f b * (wt p c * g c) := by
    change wt p (Function.update c e b) * (f (Function.update c e b e) *
      g (Function.update c e b)) * mass p e (c e) = _
    rw [hg, Function.update_self, mul_right_comm, hw]
    ring
  simp_rw [hs] at h
  unfold F at h
  simp only [← mul_sum, show ∑ b, mass p e b = 1 by simp [mass],
    mul_one, ← sum_mul] at h
  exact h.symm

def same (a b : Bool) : ℚ := if a = b then 1 else 0

def collision (a b : ℚ) := a*b + (1-a)*(1-b)

lemma avg_pair (p : E → ℚ) (e d : E) (hed : e ≠ d) (g : (E → Bool) → ℚ)
    (he : ∀ c b, g (Function.update c e b) = g c)
    (hd : ∀ c b, g (Function.update c d b) = g c) :
    avg p (fun c => same (c e) (c d) * g c) =
      collision (p e) (p d) * avg p g := by
  let I := fun a b : Bool => same a b
  have decomp (c : E → Bool) :
      same (c e) (c d) * g c =
        I true (c e) * (I true (c d) * g c) +
        I false (c e) * (I false (c d) * g c) := by
    cases h : c e <;> cases k : c d <;> simp [I, same]
  have single (b : Bool) :
      avg p (fun c => I b (c e) * (I b (c d) * g c)) =
      mass p e b * (mass p d b * avg p g) := by
    rw [avg_mul p e (I b) (fun c => I b (c d) * g c) (by
      intro c a
      simp only [Function.update_of_ne hed.symm, he]), avg_mul p d (I b) g hd]
    cases b <;> simp [I, same]
  simp_rw [decomp]
  rw [avg_add, single, single]
  simp only [mass, collision, if_true, Bool.false_eq_true, if_false]
  ring

/-- Disjoint pairs of edges have independent colour-collision events. -/
lemma avg_pairs {W : Type*} (p : E → ℚ) (s : Finset W) (a b : W → E)
    (ha : Set.InjOn a s) (hb : Set.InjOn b s)
    (hab : ∀ i ∈ s, ∀ j ∈ s, a i ≠ b j) :
    avg p (fun c => ∏ i ∈ s, same (c (a i)) (c (b i))) =
      ∏ i ∈ s, collision (p (a i)) (p (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | @insert i s hi ih =>
    have sub : (s : Set W) ⊆ ↑(insert i s) := by simp
    have neq (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
    have ii := mem_insert_self i s
    simp_rw [prod_insert hi]
    rw [avg_pair p (a i) (b i) (hab i ii i ii)
      (fun c => ∏ j ∈ s, same (c (a j)) (c (b j)))]
    · rw [ih (ha.mono sub) (hb.mono sub) (fun j hj k hk => hab j (sub hj) k (sub hk))]
    · intro c v
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (show a j ≠ a i from fun h => neq j hj (ha (sub hj) ii h)),
        Function.update_of_ne (hab i ii j (sub hj)).symm]
    · intro c v
      apply prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (hab j (sub hj) i ii),
        Function.update_of_ne (show b j ≠ b i from fun h => neq j hj (hb (sub hj) ii h))]
