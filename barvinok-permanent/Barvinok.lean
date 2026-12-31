module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset Equiv
noncomputable section
namespace Barvinok

variable {n g k : ℕ}

/-- Independent labelings encode arbitrary permutations of rows and columns. -/
def blocks (r c : Fin n ≃ Fin g × Fin k) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (r i).1 = (c j).1 then (k : ℝ)⁻¹ else 0

def budget (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem size (r : Fin n ≃ Fin g × Fin k) : n = g * k := by
  simpa using Fintype.card_congr r

theorem feasible (r c : Fin n ≃ Fin g × Fin k) (hk : 0 < k) :
    (∀ i j, 0 ≤ blocks r c i j) ∧ (∀ i, ∑ j, blocks r c i j = 1) ∧
    budget (blocks r c) = g := by
  have h : (k : ℝ) ≠ 0 := by positivity
  refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
  · simp only [blocks, Matrix.of_apply]
    split <;> positivity
  · rw [← c.symm.sum_comp (fun j => blocks r c i j)]
    simp only [blocks, Matrix.of_apply, Fintype.sum_prod_type, apply_symm_apply]
    rw [sum_comm]
    simp [h]
  · have row (i : Fin n) : ∑ j, blocks r c i j ^ 2 = (k : ℝ)⁻¹ := by
      rw [← c.symm.sum_comp (fun j => blocks r c i j ^ 2)]
      simp only [blocks, Matrix.of_apply, Fintype.sum_prod_type, apply_symm_apply, ite_pow, zero_pow (by decide : 2 ≠ 0)]
      rw [sum_comm]
      simp
      field_simp
    simp only [budget, row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [size r, Nat.cast_mul]
    field_simp

private def matching (r c : Fin n ≃ Fin g × Fin k) (p : Fin g → Perm (Fin k)) :
    Perm (Fin n) := (c.trans (Equiv.prodCongrRight p)).trans r.symm

private theorem matching_inj (r c : Fin n ≃ Fin g × Fin k) :
    Function.Injective (matching r c) := by
  intro p q h
  funext a
  ext b : 1
  have e := congrArg (fun σ : Perm (Fin n) => (r (σ (c.symm (a,b)))).2) h
  simpa [matching] using e

private theorem matching_range (r c : Fin n ≃ Fin g × Fin k) (σ : Perm (Fin n))
    (h : ∀ j, (r (σ j)).1 = (c j).1) : ∃ p, matching r c p = σ := by
  let f (a : Fin g) (b : Fin k) := (r (σ (c.symm (a,b)))).2
  have fst (a : Fin g) (b : Fin k) : (r (σ (c.symm (a,b)))).1 = a := by
    simpa using h (c.symm (a,b))
  have inj (a : Fin g) : Function.Injective (f a) := by
    intro x y e
    have he : r (σ (c.symm (a,x))) = r (σ (c.symm (a,y))) :=
      Prod.ext ((fst a x).trans (fst a y).symm) e
    exact congrArg Prod.snd (c.symm.injective (σ.injective (r.injective he)))
  let p (a : Fin g) : Perm (Fin k) :=
    Equiv.ofBijective (f a) (Finite.injective_iff_bijective.mp (inj a))
  refine ⟨p, ?_⟩
  ext j : 1
  apply r.injective
  simp only [matching, trans_apply, apply_symm_apply]
  apply Prod.ext
  · exact (h j).symm
  · change (r (σ (c.symm ((c j).1, (c j).2)))).2 = _
    simp

/-- Exact value for every independently relabeled uniform block matrix. -/
theorem permanent_blocks (r c : Fin n ≃ Fin g × Fin k) :
    (blocks r c).permanent = ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g := by
  classical
  let w (σ : Perm (Fin n)) := ∏ j, blocks r c (σ j) j
  have outside (σ : Perm (Fin n)) (hs : σ ∉ univ.image (matching r c)) : w σ = 0 := by
    by_cases h : ∀ j, (r (σ j)).1 = (c j).1
    · obtain ⟨p,hp⟩ := matching_range r c σ h
      exact (hs (mem_image.mpr ⟨p, mem_univ _, hp⟩)).elim
    · obtain ⟨j,hj⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ j) (by simp [blocks,hj])
  have inside (p : Fin g → Perm (Fin k)) : w (matching r c p) = ((k : ℝ)⁻¹)^n := by
    simp [w, blocks, matching]
  change ∑ σ, w σ = _
  rw [← sum_subset (subset_univ (univ.image (matching r c))) (fun σ _ => outside σ),
    sum_image (matching_inj r c).injOn]
  simp only [inside, sum_const, card_univ, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_pow, size r, mul_comm g k,
    pow_mul, mul_pow, div_eq_mul_inv]
end Barvinok

namespace Barvinok
open Real
variable {n : ℕ}

/-- Divergence with the linear correction retained at a zero marginal. -/
def charge (q a : ℝ) := q * log (q / a) - q + a

def contribution (B : ℝ → ℝ) (q a : ℝ) := q * (B q - 1) - charge q a

def slack (B : ℝ → ℝ) (s β q a : ℝ) :=
  q * (B s - 1) + β * (a^2 - s*a) + s*β*(q-a) - contribution B q a

theorem slack_zero_marginal (B : ℝ → ℝ) {s β a : ℝ}
    (hb : 0 < β) (h : s*β < 1/2) (ha : 0 ≤ a) :
    0 ≤ slack B s β 0 a ∧ (slack B s β 0 a = 0 ↔ a = 0) := by
  have e : slack B s β 0 a = a * (1-2*s*β + β*a) := by
    unfold slack contribution charge
    ring
  have hp : 0 < 1-2*s*β + β*a := by nlinarith [mul_nonneg hb.le ha]
  rw [e]
  exact ⟨mul_nonneg ha hp.le, by simp [hp.ne']⟩

theorem slack_ratio (B : ℝ → ℝ) (s β : ℝ) {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    slack B s β q a =
      q * (B s + s*β + ((1-2*s*β)*(a/q) + β*q*(a/q)^2 - 1 - log (a/q)) - B q) := by
  unfold slack contribution charge
  rw [log_div hq.ne' ha.ne', log_div ha.ne' hq.ne']
  field_simp
  ring

/-- Summing the entrywise comparison. The equality conclusion retains both
the budget and every scalar contact, even when an entry vanishes. -/
theorem aggregate {A Q : Matrix (Fin n) (Fin n) ℝ} {B : ℝ → ℝ} {s β : ℝ}
    (ha : ∀ i, ∑ j, A i j = 1) (hq : ∀ i, ∑ j, Q i j = 1)
    (hg : budget A ≤ s*n) (hb : 0 < β)
    (hc : ∀ i j, 0 ≤ slack B s β (Q i j) (A i j))
    (he : log A.permanent ≤ ∑ i, ∑ j, contribution B (Q i j) (A i j)) :
    log A.permanent ≤ n * (B s - 1) ∧
    (log A.permanent = n * (B s - 1) →
      budget A = s*n ∧ log A.permanent = ∑ i, ∑ j, contribution B (Q i j) (A i j) ∧
      ∀ i j, slack B s β (Q i j) (A i j) = 0) := by
  let D i j := slack B s β (Q i j) (A i j)
  have hn (i) : 0 ≤ ∑ j, D i j := sum_nonneg fun j _ => hc i j
  have ht : 0 ≤ ∑ i, ∑ j, D i j := sum_nonneg fun i _ => hn i
  have iden : (∑ i, ∑ j, D i j) =
      n * (B s - 1) + β * (budget A - s*n) -
        ∑ i, ∑ j, contribution B (Q i j) (A i j) := by
    simp only [D, slack, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      hq, ha, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, budget]
    ring
  have hg' := mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hg)
  refine ⟨by linarith, fun e => ?_⟩
  have hd : ∑ i, ∑ j, D i j = 0 := by linarith
  have eq : β * (budget A - s*n) = 0 := by linarith
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left hb.ne'), by linarith, fun i j => ?_⟩
  have row := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hd i (mem_univ i)
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => hc i j)).mp row j (mem_univ j)

theorem exponential_bound {A : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : 0 < A.permanent → log A.permanent ≤ t) : A.permanent ≤ exp t := by
  by_cases hp : 0 < A.permanent
  · exact (log_le_iff_le_exp hp).mp (h hp)
  · exact (le_of_not_gt hp).trans (exp_pos _).le

theorem factorial_conversion {k g : ℕ} (hk : 0 < k) :
    exp (((g*k : ℕ) : ℝ) * ((1 - log k + log (Nat.factorial k) / k) - 1)) =
      ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g := by
  have hf : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp : 0 < ((Nat.factorial k : ℝ) / (k : ℝ)^k)^g := by positivity
  rw [← exp_log hp, exp_eq_exp, log_pow, log_div hf.ne' (by positivity),
    log_pow, Nat.cast_mul]
  field_simp
  ring

end Barvinok

namespace Barvinok
variable {n g k : ℕ}

private def label {L : Type} [Fintype L] [DecidableEq L] (f : Fin n → L)
    (e : L ≃ Fin g) (h : ∀ l, Fintype.card {i // f i = l} = k) :
    Fin n ≃ Fin g × Fin k :=
  (sigmaFiberEquiv f).symm.trans
    ((sigmaCongrRight (β₂ := fun _ => Fin k) fun l => Fintype.equivFinOfCardEq (h l)).trans
      ((sigmaEquivProd L (Fin k)).trans (prodCongr e (Equiv.refl _))))

private theorem fiber_count {L : Type} [DecidableEq L] (f : Fin n → L) (l : L)
    (hk : 0 < k) (h : (∑ i, if f i = l then (k : ℝ)⁻¹ else 0) = 1) :
    Fintype.card {i // f i = l} = k := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_eq_iff hn, one_mul] at h
  rw [Fintype.card_subtype]
  exact_mod_cast h

/-- Equal positive entries, unit column and row sums, and equality of intersecting
rows suffice to construct the two permutations in the extremizer statement. -/
theorem decompose (A : Matrix (Fin n) (Fin n) ℝ) (hk : 0 < k) (hn : n = g*k)
    (row : ∀ i, ∑ j, A i j = 1) (col : ∀ j, ∑ i, A i j = 1)
    (entry : ∀ i j, A i j = 0 ∨ A i j = (k : ℝ)⁻¹)
    (overlap : ∀ i i' j, A i j ≠ 0 → A i' j ≠ 0 → A i = A i') :
    ∃ r c : Fin n ≃ Fin g × Fin k, A = blocks r c := by
  classical
  have someRow (j : Fin n) : ∃ i, A i j ≠ 0 := by
    by_contra! hz
    have e := col j
    simp [hz] at e
  choose t ht using someRow
  let L := Set.range A
  let : Fintype L := Set.fintypeRange A
  let R : Fin n → L := fun i => ⟨A i, i, rfl⟩
  let C : Fin n → L := fun j => R (t j)
  have valA (i j : Fin n) : A i j = if R i = C j then (k : ℝ)⁻¹ else 0 := by
    split
    · next h =>
      have he : A i = A (t j) := congrArg Subtype.val h
      rw [he]
      exact (entry _ _).resolve_left (ht j)
    · next h =>
      by_contra hz
      exact h (Subtype.ext (overlap i (t j) j hz (ht j)))
  have right (l : L) : Fintype.card {j // C j = l} = k := by
    obtain ⟨a,i,hi⟩ := l
    subst a
    apply fiber_count C _ hk
    rw [← row i]
    apply sum_congr rfl
    intro j _
    change (if C j = R i then (k : ℝ)⁻¹ else 0) = _
    simp only [valA, eq_comm (a := R i)]
  have left (l : L) : Fintype.card {i // R i = l} = k := by
    have pos : 0 < Fintype.card {j // C j = l} := by rw [right]; exact hk
    obtain ⟨⟨j,hj⟩⟩ := Fintype.card_pos_iff.mp pos
    subst l
    apply fiber_count R _ hk
    simpa only [valA] using col j
  have count : Fintype.card L = g := by
    apply Nat.eq_of_mul_eq_mul_right hk
    have he := Fintype.card_congr (sigmaFiberEquiv R)
    simpa [Fintype.card_sigma, left, hn] using he
  let e := Fintype.equivFinOfCardEq count
  refine ⟨label R e left, label C e right, ?_⟩
  ext i j
  change A i j = if e (R i) = e (C j) then _ else _
  simpa only [e.injective.eq_iff] using valA i j
end Barvinok

namespace Barvinok

variable {n g k : ℕ}

/-- At equality in conditional cross-entropy for the order starting with i,i',
averaging the conditional law of i' gives this identity for every column y. -/
def PairLaw (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i i' : Fin n, i ≠ i' → ∀ y,
    (∑ x, if x = y then 0 else A i x * A i' y / (1 - A i' x)) = A i' y

private theorem forced_support (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j = 1)
    (law : PairLaw A) (i i' j : Fin n) (h : A i j ≠ 0) (h' : A i' j ≠ 0)
    (y : Fin n) (hy : A i' y ≠ 0) : A i y ≠ 0 := by
  intro hz
  have hi : i ≠ i' := by rintro rfl; exact hy hz
  have hj : j ≠ y := by rintro rfl; exact h hz
  have hp := lt_of_le_of_ne (ha i' y) (Ne.symm hy)
  have hd (x : Fin n) (hx : x ≠ y) : 0 < 1 - A i' x := by
    have e : A i' x + A i' y ≤ 1 := by
      rw [← row i', ← sum_pair hx]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => ha _ a)
    linarith
  have hs : (∑ x, A i x * A i' y) <
      ∑ x, if x = y then 0 else A i x * A i' y / (1 - A i' x) := by
    apply sum_lt_sum
    · intro x _
      split
      · next hx => simp [hx, hz]
      · next hx =>
        apply (le_div_iff₀ (hd x hx)).mpr
        exact mul_le_of_le_one_right (mul_nonneg (ha _ _) hp.le)
          (sub_le_self _ (ha _ _))
    · refine ⟨j, mem_univ _, ?_⟩
      rw [ite_eq_right hj, lt_div_iff₀ (hd j hj)]
      exact mul_lt_of_lt_one_right (mul_pos (lt_of_le_of_ne (ha _ _) (Ne.symm h)) hp)
        (sub_lt_self _ (lt_of_le_of_ne (ha _ _) (Ne.symm h')))
  rw [← sum_mul, row, one_mul, law i i' hi y] at hs
  exact (lt_irrefl _ hs)

theorem rigidity (A : Matrix (Fin n) (Fin n) ℝ) (hk : 0 < k) (hn : n = g*k)
    (row : ∀ i, ∑ j, A i j = 1) (col : ∀ j, ∑ i, A i j = 1)
    (entry : ∀ i j, A i j = 0 ∨ A i j = (k : ℝ)⁻¹) (law : PairLaw A) :
    ∃ r c : Fin n ≃ Fin g × Fin k, A = blocks r c := by
  have ha (i j) : 0 ≤ A i j := by
    rcases entry i j with e | e
    · rw [e]
    · rw [e]; positivity
  apply decompose A hk hn row col entry
  intro i i' j h h'
  funext y
  by_cases hy : A i' y = 0
  · rw [hy]
    exact by_contra fun hiy => forced_support A ha row law i' i j h' h y hiy hy
  · rw [(entry i y).resolve_left (forced_support A ha row law i i' j h h' y hy),
      (entry i' y).resolve_left hy]
end Barvinok

namespace Barvinok
open Real
variable {n : ℕ}

def weight (A : Matrix (Fin n) (Fin n) ℝ) (σ : Perm (Fin n)) : ℝ :=
  ∏ i, A i (σ i)

def gibbs (A : Matrix (Fin n) (Fin n) ℝ) (σ : Perm (Fin n)) : ℝ :=
  weight A σ / A.permanent

def marginal (p : Perm (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ σ, if σ i = j then p σ else 0

def entropy (p : Perm (Fin n) → ℝ) := -∑ σ, p σ * log (p σ)

theorem sum_weight (A : Matrix (Fin n) (Fin n) ℝ) : ∑ σ, weight A σ = A.permanent :=
  A.permanent_transpose

theorem normalized (A : Matrix (Fin n) (Fin n) ℝ) (hp : 0 < A.permanent) :
    ∑ σ, gibbs A σ = 1 := by
  simp only [gibbs, div_eq_mul_inv, ← sum_mul, sum_weight, mul_inv_cancel₀ hp.ne']

theorem marginal_rows (p : Perm (Fin n) → ℝ) (h : ∑ σ, p σ = 1) (i : Fin n) :
    ∑ j, marginal p i j = 1 := by
  simp only [marginal, Matrix.of_apply]
  rw [sum_comm]
  simpa using h

theorem marginal_cols (p : Perm (Fin n) → ℝ) (h : ∑ σ, p σ = 1) (j : Fin n) :
    ∑ i, marginal p i j = 1 := by
  simp only [marginal, Matrix.of_apply]
  rw [sum_comm]
  simpa only [← Equiv.eq_symm_apply, sum_ite_eq', mem_univ, ↓reduceIte] using h

theorem marginal_support (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (ha : A i j = 0) :
    marginal (gibbs A) i j = 0 := by
  apply sum_eq_zero
  intro σ _
  split
  · next e =>
    have hw : weight A σ = 0 := prod_eq_zero (mem_univ i) (by rw [e, ha])
    simp [gibbs, hw]
  · rfl

theorem marginal_pairing (p : Perm (Fin n) → ℝ) (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, marginal p i j * f i j = ∑ σ, p σ * ∑ i, f i (σ i) := by
  simp only [marginal, Matrix.of_apply, sum_mul, ite_mul, zero_mul, mul_sum]
  rw [sum_comm (f := fun σ i => p σ * f i (σ i))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp

theorem gibbs_identity (A : Matrix (Fin n) (Fin n) ℝ) (hp : 0 < A.permanent) :
    log A.permanent = entropy (gibbs A) +
      ∑ i, ∑ j, marginal (gibbs A) i j * log (A i j) := by
  rw [marginal_pairing (gibbs A) (fun i j => log (A i j))]
  unfold entropy
  rw [← sum_neg_distrib, ← sum_add_distrib]
  calc
    _ = ∑ σ, gibbs A σ * log A.permanent := by rw [← sum_mul, normalized A hp, one_mul]
    _ = _ := by
      apply sum_congr rfl
      intro σ _
      by_cases hw : weight A σ = 0
      · simp [gibbs, hw]
      have hn (i : Fin n) (_ : i ∈ univ) : A i (σ i) ≠ 0 := by
        intro he
        exact hw (prod_eq_zero (mem_univ i) he)
      have hl : log (gibbs A σ) = ∑ i, log (A i (σ i)) - log A.permanent := by
        rw [gibbs, log_div hw hp.ne', weight, log_prod hn]
      rw [hl]
      ring

private theorem contribution_identity (A : Matrix (Fin n) (Fin n) ℝ) (B : ℝ → ℝ)
    (hp : 0 < A.permanent) (ha : ∀ i, ∑ j, A i j = 1) :
    (∑ i, ∑ j, marginal (gibbs A) i j *
      (B (marginal (gibbs A) i j) - 1 - log (marginal (gibbs A) i j))) +
      (∑ i, ∑ j, marginal (gibbs A) i j * log (A i j)) =
    ∑ i, ∑ j, contribution B (marginal (gibbs A) i j) (A i j) := by
  let Q := marginal (gibbs A)
  have hq := marginal_rows (gibbs A) (normalized A hp)
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  have h (j) : Q i j * (B (Q i j) - 1 - log (Q i j)) + Q i j * log (A i j) =
      contribution B (Q i j) (A i j) - Q i j + A i j := by
    unfold contribution charge
    by_cases h0 : Q i j = 0
    · simp [h0]
    have h1 : A i j ≠ 0 := fun hz => h0 (marginal_support A i j hz)
    rw [log_div h0 h1]
    ring
  have e := sum_congr (s₁ := univ) rfl (fun j _ => h j)
  conv_rhs at e => rw [sum_add_distrib, sum_sub_distrib, ha, show ∑ j, Q i j = 1 from hq i, sub_add_cancel]
  exact e

theorem entropy_to_contribution (A : Matrix (Fin n) (Fin n) ℝ) (B : ℝ → ℝ)
    (hp : 0 < A.permanent) (ha : ∀ i, ∑ j, A i j = 1)
    : entropy (gibbs A) ≤ ∑ i, ∑ j, marginal (gibbs A) i j *
      (B (marginal (gibbs A) i j) - 1 - log (marginal (gibbs A) i j)) ↔
    log A.permanent ≤ ∑ i, ∑ j, contribution B (marginal (gibbs A) i j) (A i j) := by
  let Q := marginal (gibbs A)
  rw [gibbs_identity A hp]
  apply Iff.trans (add_le_add_iff_right (∑ i, ∑ j, Q i j * log (A i j))).symm
  apply iff_of_eq
  congr 1
  exact contribution_identity A B hp ha

theorem entropy_eq_contribution (A : Matrix (Fin n) (Fin n) ℝ) (B : ℝ → ℝ)
    (hp : 0 < A.permanent) (ha : ∀ i, ∑ j, A i j = 1)
    : entropy (gibbs A) = ∑ i, ∑ j, marginal (gibbs A) i j *
      (B (marginal (gibbs A) i j) - 1 - log (marginal (gibbs A) i j)) ↔
    log A.permanent = ∑ i, ∑ j, contribution B (marginal (gibbs A) i j) (A i j) := by
  let Q := marginal (gibbs A)
  rw [gibbs_identity A hp]
  apply Iff.trans (add_left_inj (∑ i, ∑ j, Q i j * log (A i j))).symm
  apply iff_of_eq
  congr 1
  exact contribution_identity A B hp ha
end Barvinok
