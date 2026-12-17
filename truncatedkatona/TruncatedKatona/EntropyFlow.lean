module
public import TruncatedKatona.Entropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Finset Real
noncomputable section
namespace CubeEntropy
variable {α : Type*} [DecidableEq α]

def flow (a : Finset α → ℝ) (t : ℝ) (z : Finset α) :=
  ∑ x ∈ z.powerset, a x * t^(z.card - x.card)

omit [DecidableEq α] in
lemma flow_pos {a : Finset α → ℝ} (ha : ∀ z, 0 < a z) {t : ℝ} (ht : 0 ≤ t) (z : Finset α) :
    0 < flow a t z := by
  apply sum_pos' (fun x _ => mul_nonneg (ha x).le (pow_nonneg ht _))
  exact ⟨z, by simp, by simpa using ha z⟩

omit [DecidableEq α] in
lemma flow_zero (a : Finset α → ℝ) (z : Finset α) : flow a 0 z = a z := by
  unfold flow
  rw [sum_eq_single_of_mem z (by simp)]
  · simp
  intro x hx hne
  have h := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hx, hne⟩)
  rw [zero_pow (Nat.sub_pos_of_lt h).ne', mul_zero]

lemma flow_deriv (a : Finset α → ℝ) (t : ℝ) (z : Finset α) :
    HasDerivAt (fun u => flow a u z) (A (flow a t) z) t := by
  have h := HasDerivAt.fun_sum (u := z.powerset) fun x _ =>
    (hasDerivAt_pow (z.card - x.card) t).const_mul (a x)
  suffices A (flow a t) z = ∑ x ∈ z.powerset,
      a x * (((z.card - x.card : ℕ) : ℝ) * t^(z.card - x.card - 1)) by rw [this]; exact h
  have er (i : α) (hi : i ∈ z) : flow a t (z.erase i) =
      ∑ x ∈ z.powerset, if i ∉ x then a x * t^(z.card - x.card - 1) else 0 := by
    have hp : (z.erase i).powerset = z.powerset.filter (fun x => i ∉ x) := by
      ext x
      simp [subset_erase]
    rw [flow, hp, card_erase_of_mem hi, sum_filter]
    exact sum_congr rfl fun x _ => by rw [show z.card - 1 - x.card = z.card - x.card - 1 by omega]
  rw [A, sum_congr rfl er, sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have he : z.filter (fun i => i ∉ x) = z \ x := by ext; simp
  rw [← sum_filter, he, sum_const, card_sdiff_of_subset (mem_powerset.mp hx), nsmul_eq_mul]
  ring

variable [Fintype α]

def back (a : Finset α → ℝ) (u : ℝ) := rev (flow a (1-u))
def mass (a : Finset α → ℝ) (u : ℝ) (z : Finset α) := flow a u z * back a u z
def flux (a : Finset α → ℝ) (u : ℝ) := ∑ z, back a u z * A (flow a u) z

lemma back_deriv (a : Finset α → ℝ) (t : ℝ) (z : Finset α) :
    HasDerivAt (fun u => back a u z) (-B (back a t) z) t := by
  have h := (flow_deriv a (1-t) zᶜ).comp t ((hasDerivAt_id' t).const_sub 1)
  simpa [back, rev, A, B, compl_insert, Function.comp_def] using h

lemma const_of_zero {p : ℝ → ℝ} (hp : ∀ t, HasDerivAt p 0 t) (t s : ℝ) : p t = p s :=
  is_const_of_deriv_eq_zero (fun x => (hp x).differentiableAt) (fun x => (hp x).deriv) t s

lemma mass_const (a : Finset α → ℝ) (t : ℝ) :
    ∑ z, mass a t z = ∑ z, mass a 0 z := by
  simp only [mass, mul_comm (flow a _ _)]
  apply const_of_zero (p := fun u => ∑ z, back a u z * flow a u z)
  intro u
  simpa using product_sum (p := flow a) (q := A (flow a u)) (flow_deriv a u) (back_deriv a u)

lemma flux_const (a : Finset α → ℝ) (t : ℝ) : flux a t = flux a 0 := by
  apply const_of_zero (p := flux a)
  intro u
  have hp (z : Finset α) : HasDerivAt (fun v => A (flow a v) z) (A (A (flow a u)) z) u :=
    HasDerivAt.fun_sum (u := z) (fun i _ => flow_deriv a u (z.erase i))
  simpa [flux] using! product_sum (p := fun v => A (flow a v)) (q := A (A (flow a u))) hp (back_deriv a u)

def moment (a : Finset α → ℝ) (u : ℝ) := ∑ z, back a u z * (z.card * flow a u z)

lemma moment_deriv (a : Finset α → ℝ) (u : ℝ) : HasDerivAt (moment a) (flux a 0) u := by
  have hp := product_sum (p := fun v z => (z.card : ℝ) * flow a v z)
    (q := fun z => (z.card : ℝ) * A (flow a u) z)
    (fun z => (flow_deriv a u z).const_mul _) (back_deriv a u)
  rw [← flux_const a u]
  convert hp using 1 <;> try rfl
  unfold flux
  refine sum_congr rfl fun z _ => ?_
  congr 1
  simp only [A, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  ring

def delta (a : Finset α → ℝ) := ∑ z, ((Fintype.card α : ℝ) - 2*z.card)*mass a 0 z

lemma flux_eq (a : Finset α → ℝ) (t : ℝ) : flux a t = delta a := by
  have h := const_of_zero (p := fun u => moment a u - u * flux a 0) (fun u => by
    simpa using! (moment_deriv a u).sub ((hasDerivAt_id' u).mul_const (flux a 0))) 1 0
  simp only [one_mul, zero_mul, sub_zero] at h
  rw [flux_const, show flux a 0 = moment a 1 - moment a 0 by linarith]
  unfold moment delta
  rw [reindex, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have hz : (Fintype.card α : ℝ) = z.card + (zᶜ.card : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl z).symm
  simp only [mass, back, rev, compl_compl, sub_self, sub_zero, hz]
  ring

def total (a : Finset α → ℝ) := ∑ z, mass a 0 z
def gap (a : Finset α → ℝ) := (delta a)^2/(2*Fintype.card α*total a)

def part (a : Finset α → ℝ) (t : ℝ) := F (flow a t) (back a t)
def slope (a : Finset α → ℝ) (t : ℝ) := G (flow a t) (back a t)
def bend (a : Finset α → ℝ) (t : ℝ) := K (flow a t) (back a t)

variable {a : Finset α → ℝ}

lemma part_deriv (ha : ∀ z, 0 < a z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (part a) (slope a t) t :=
  first (flow_deriv a t) (back_deriv a t) (flow_pos ha ht)

lemma slope_deriv (ha : ∀ z, 0 < a z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (slope a) (bend a t) t :=
  second (flow_deriv a t) (back_deriv a t) (flow_pos ha ht)

lemma bend_bound (ha : ∀ z, 0 < a z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    8*gap a ≤ bend a t + bend a (1-t) := by
  let c := 2*delta a/(Fintype.card α * total a)
  have h := combined (flow a t) (back a t) (flow_pos ha ht.1)
    (fun z => flow_pos ha (sub_nonneg.mpr ht.2) zᶜ) c
  have hmass : ∑ z, back a t z * flow a t z = total a := by
    simpa [total, mass, mul_comm] using mass_const a t
  have hr : rev (back a t) = flow a (1-t) := by funext z; simp [rev, back]
  have hr' : rev (flow a t) = back a (1-t) := by simp [back]
  rw [hr, hr', hmass, ← flux, flux_eq] at h
  apply le_trans _ h
  dsimp [c, gap]
  by_cases hn : (Fintype.card α : ℝ) = 0
  · simp [hn]
  by_cases hz : total a = 0
  · simp [hz]
  exact le_of_eq (by field_simp; ring)

lemma entropy_eq (ha : ∀ z, 0 < a z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ z, mass a t z * log (mass a t z) = part a t + part a (1-t) := by
  unfold part F
  conv_rhs => rhs; rw [reindex]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [mass, back, rev, compl_compl, sub_sub_cancel]
  rw [Real.log_mul (flow_pos ha ht.1 z).ne' (flow_pos ha (sub_nonneg.mpr ht.2) zᶜ).ne']
  ring

def corrected (a : Finset α → ℝ) (u : ℝ) := part a u + part a (1-u) - 4*gap a*u^2
def correctedSlope (a : Finset α → ℝ) (u : ℝ) := slope a u - slope a (1-u) - 8*gap a*u

lemma corrected_deriv (ha : ∀ z, 0 < a z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (corrected a) (correctedSlope a t) t := by
  have hr := (part_deriv ha (sub_nonneg.mpr ht.2)).comp t ((hasDerivAt_id' t).const_sub 1)
  convert ((part_deriv ha ht.1).add hr).sub ((hasDerivAt_pow 2 t).const_mul (4*gap a)) using 1
  · rfl
  unfold correctedSlope
  norm_num
  ring

lemma correctedSlope_deriv (ha : ∀ z, 0 < a z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (correctedSlope a) (bend a t + bend a (1-t) - 8*gap a) t := by
  have hr := (slope_deriv ha (sub_nonneg.mpr ht.2)).comp t ((hasDerivAt_id' t).const_sub 1)
  convert ((slope_deriv ha ht.1).sub hr).sub ((hasDerivAt_id' t).const_mul (8*gap a)) using 1
  · rfl
  ring

lemma convex_corrected (ha : ∀ z, 0 < a z) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (corrected a) :=
  convexOn_of_hasDerivWithinAt2_nonneg (f' := correctedSlope a)
    (f'' := fun t => bend a t + bend a (1-t) - 8*gap a) (convex_Icc _ _)
    (fun _ ht => (corrected_deriv ha ht).continuousAt.continuousWithinAt)
    (fun _ ht => (corrected_deriv ha (interior_subset ht)).hasDerivWithinAt)
    (fun _ ht => (correctedSlope_deriv ha (interior_subset ht)).hasDerivWithinAt)
    (fun _ ht => sub_nonneg.mpr (bend_bound ha (interior_subset ht)))

theorem midpoint (ha : ∀ z, 0 < a z) :
    ∑ z, mass a (1/2) z * log (mass a (1/2) z) ≤
      ∑ z, mass a 0 z * log (mass a 0 z) - gap a := by
  have h := (convex_corrected ha).2 (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    (show (1:ℝ) ∈ Set.Icc 0 1 by simp) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  rw [entropy_eq ha (by norm_num : (1/2:ℝ) ∈ Set.Icc 0 1),
      entropy_eq ha (by simp : (0:ℝ) ∈ Set.Icc 0 1)]
  norm_num [smul_eq_mul, corrected] at h ⊢
  linarith

end CubeEntropy
