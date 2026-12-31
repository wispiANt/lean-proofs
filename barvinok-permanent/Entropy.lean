module

public import Barvinok

@[expose] public section

noncomputable section
namespace Barvinok
open Real Finset Equiv

section Divergence

theorem charge_nonneg_eq {q a : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hs : q ≠ 0 → a ≠ 0) :
    0 ≤ charge q a ∧ (charge q a = 0 ↔ q = a) := by
  rcases hq.eq_or_lt with h | hp
  · subst q
    simp [charge, ha, eq_comm]
  by_cases he : q = a
  · subst a
    simp [charge, hp.ne']
  have hap := lt_of_le_of_ne ha (Ne.symm (hs hp.ne'))
  have h := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos hap hp) (fun h => he ((div_eq_one_iff_eq hp.ne').mp h).symm)) hp
  rw [log_div hap.ne' hp.ne', mul_sub q (a/q), mul_div_cancel₀ _ hp.ne'] at h
  have hc : 0 < charge q a := by
    rw [charge, log_div hp.ne' hap.ne']
    linarith
  exact ⟨hc.le, iff_of_false hc.ne' he⟩

variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def mass (p : Ω → ℝ) (f : Ω → X) (a : X) : ℝ :=
  ∑ w, if f w = a then p w else 0

theorem mass_sum (p : Ω → ℝ) (f : Ω → X) (g : X → ℝ) :
    ∑ x, mass p f x * g x = ∑ w, p w * g (f w) := by
  simp only [mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem mass_total (p : Ω → ℝ) (f : Ω → X) : ∑ x, mass p f x = ∑ w, p w := by
  simpa using mass_sum p f (fun _ => 1)

omit [Fintype X] in
theorem mass_le (p : Ω → ℝ) (f : Ω → X) (hp : ∀ w, 0 ≤ p w) (w : Ω) :
    p w ≤ mass p f (f w) := by
  have h : ∀ v ∈ univ, 0 ≤ if f v = f w then p v else 0 := by
    intro v _
    split
    · exact hp v
    · exact le_rfl
  simpa [mass] using single_le_sum h (mem_univ w)

omit [Fintype X] in
theorem mass_nonneg (p : Ω → ℝ) (f : Ω → X) (hp : ∀ w, 0 ≤ p w) (x : X) :
    0 ≤ mass p f x := by
  apply sum_nonneg
  intro w _
  split
  · exact hp w
  · exact le_rfl

omit [Fintype X] in
theorem mass_witness (p : Ω → ℝ) (f : Ω → X) (x : X) (ne : mass p f x ≠ 0) :
    ∃ w, f w = x ∧ p w ≠ 0 := by
  by_contra! h
  apply ne
  exact sum_eq_zero fun w _ => by split <;> simp_all

omit [DecidableEq X] in
/-- Entropy comparison against a subprobability, with the equality case. -/
theorem cross_entropy (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hs : ∀ x, p x ≠ 0 → q x ≠ 0) (hm : ∑ x, q x ≤ ∑ x, p x) :
    (∑ x, p x * log (q x)) ≤ ∑ x, p x * log (p x) ∧
    ((∑ x, p x * log (q x)) = ∑ x, p x * log (p x) → p = q) := by
  have hd (x) := charge_nonneg_eq (hp x) (hq x) (hs x)
  have h := sum_nonneg (s := univ) (fun x _ => (hd x).1)
  have e : ∑ x, charge (p x) (q x) =
      (∑ x, p x * log (p x)) - (∑ x, p x * log (q x)) - ∑ x, p x + ∑ x, q x := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hz : p x = 0
    · simp [charge, hz]
    · rw [charge, log_div hz (hs x hz), mul_sub]
  refine ⟨by linarith, fun eq => ?_⟩
  have h0 : ∑ x, charge (p x) (q x) = 0 := by linarith
  funext x
  exact (hd x).2.mp ((sum_eq_zero_iff_of_nonneg (fun x _ => (hd x).1)).mp h0 x (mem_univ _))

end Divergence
end Barvinok

namespace Barvinok
open Real Finset Equiv
variable {Ω X Y : Type} [Fintype Ω] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def joint (f : Ω → X) (g : Ω → Y) (w : Ω) := (f w, g w)

def potential (p : Ω → ℝ) (f : Ω → X) := ∑ w, p w * log (mass p f (f w))

theorem step (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (f : Ω → X) (g : Ω → Y)
    (K : X → Y → ℝ) (hn : ∀ x y, 0 ≤ K x y) (ht : ∀ x, ∑ y, K x y ≤ 1)
    (hs : ∀ w, p w ≠ 0 → K (f w) (g w) ≠ 0) :
    potential p f - potential p (joint f g) ≤ -∑ w, p w * log (K (f w) (g w)) ∧
    (potential p f - potential p (joint f g) = -∑ w, p w * log (K (f w) (g w)) →
      ∀ x y, mass p (joint f g) (x,y) = mass p f x * K x y) := by
  let q (z : X × Y) := mass p f z.1 * K z.1 z.2
  have hq (z) : 0 ≤ q z := mul_nonneg (mass_nonneg p f hp _) (hn _ _)
  have hnz (w) (h : p w ≠ 0) : mass p f (f w) ≠ 0 :=
    ((lt_of_le_of_ne (hp w) (Ne.symm h)).trans_le (mass_le p f hp w)).ne'
  have hs' (z) (h : mass p (joint f g) z ≠ 0) : q z ≠ 0 := by
    obtain ⟨w, rfl, hw⟩ := mass_witness _ _ _ h
    exact mul_ne_zero (hnz w hw) (hs w hw)
  have hm : ∑ z, q z ≤ ∑ z, mass p (joint f g) z := by
    rw [Fintype.sum_prod_type, mass_total, ← mass_total p f]
    apply sum_le_sum
    intro x _
    change ∑ y, mass p f x * K x y ≤ mass p f x
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mass_nonneg p f hp _) (ht x)
  have h := cross_entropy _ q (mass_nonneg p (joint f g) hp) hq hs' hm
  have lhs : ∑ z, mass p (joint f g) z * log (q z) =
      potential p f + ∑ w, p w * log (K (f w) (g w)) := by
    rw [mass_sum p (joint f g) (fun z => log (q z)), potential, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    by_cases hw : p w = 0
    · simp [hw]
    change p w * log (mass p f (f w) * K (f w) (g w)) = _
    rw [log_mul (hnz w hw) (hs w hw), mul_add]
  have rhs : ∑ z, mass p (joint f g) z * log (mass p (joint f g) z) =
      potential p (joint f g) := mass_sum p (joint f g) (fun z => log (mass p (joint f g) z))
  rw [lhs, rhs] at h
  refine ⟨by linarith [h.1], fun e x y => ?_⟩
  exact congrFun (h.2 (by linarith)) (x,y)

omit [Fintype X] [Fintype Y] in
theorem potential_congr (p : Ω → ℝ) (f : Ω → X) (g : Ω → Y)
    (h : ∀ w v, f w = f v ↔ g w = g v) : potential p f = potential p g := by
  simp only [potential, mass, h]

end Barvinok

namespace Barvinok
open Real Finset Equiv
variable {n : ℕ}

abbrev History (n : ℕ) := Fin n → Option (Fin n)
def history (S : Finset (Fin n)) (σ : Perm (Fin n)) : History n :=
  fun a => if a ∈ S then some (σ a) else none

theorem history_eq (S : Finset (Fin n)) (σ τ : Perm (Fin n)) :
    history S σ = history S τ ↔ ∀ i ∈ S, σ i = τ i := by
  constructor
  · intro e i hi
    simpa [history, hi] using congrFun e i
  · intro h
    funext i
    by_cases hi : i ∈ S
    · simp [history, hi, h _ hi]
    · simp [history, hi]

def free (q : Fin n → ℝ) (x : History n) (j : Fin n) : ℝ :=
  if ∃ i, x i = some j then 0 else q j

def kernel (q : Fin n → ℝ) (x : History n) (j : Fin n) : ℝ :=
  free q x j / ∑ b, free q x b

theorem free_nonneg {q : Fin n → ℝ} (h : ∀ j, 0 ≤ q j) (x : History n) (j : Fin n) :
    0 ≤ free q x j := by
  unfold free
  split
  · exact le_rfl
  · exact h j

theorem kernel_total (q : Fin n → ℝ) (x : History n) : ∑ b, kernel q x b ≤ 1 := by
  simp only [kernel, div_eq_mul_inv, ← sum_mul]
  by_cases h : ∑ b, free q x b = 0
  · simp [h]
  · exact (mul_inv_cancel₀ h).le

theorem free_at {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (σ : Perm (Fin n))
    (q : Fin n → ℝ) : free q (history S σ) (σ i) = q (σ i) := by
  have h : ¬∃ j, history S σ j = some (σ i) := by
    rintro ⟨j,hj⟩
    by_cases he : j ∈ S
    · have hji : j = i := σ.injective (by simpa [history, he] using hj)
      exact hi (hji ▸ he)
    · simp [history, he] at hj
  simp [free, h]

def cost (p : Perm (Fin n) → ℝ) (S : Finset (Fin n)) (i : Fin n) :=
  -∑ σ, p σ * log (kernel (marginal p i) (history S σ) (σ i))

def tight (p : Perm (Fin n) → ℝ) (S : Finset (Fin n)) (i : Fin n) : Prop :=
  ∀ x y, mass p (joint (history S) (fun σ => σ i)) (x,y) =
    mass p (history S) x * kernel (marginal p i) x y

theorem reveal (p : Perm (Fin n) → ℝ) (hp : ∀ σ, 0 ≤ p σ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    potential p (history S) - potential p (history (insert i S)) ≤ cost p S i ∧
    (potential p (history S) - potential p (history (insert i S)) = cost p S i → tight p S i) := by
  have hq (j) : 0 ≤ marginal p i j := mass_nonneg p (fun σ => σ i) hp j
  have he : potential p (history (insert i S)) =
      potential p (joint (history S) (fun σ => σ i)) := by
    apply potential_congr
    intro σ τ
    simp only [joint, Prod.mk.injEq, history_eq, forall_mem_insert, and_comm]
  rw [he]
  refine step p hp (history S) (fun σ => σ i) (kernel (marginal p i)) ?_
    (kernel_total _) ?_
  · intro x y
    exact div_nonneg (free_nonneg hq x y) (sum_nonneg fun b _ => free_nonneg hq x b)
  · intro σ hσ
    have hpos : 0 < marginal p i (σ i) :=
      (lt_of_le_of_ne (hp σ) (Ne.symm hσ)).trans_le (mass_le p (fun τ => τ i) hp σ)
    have he' : 0 < free (marginal p i) (history S σ) (σ i) := by
      rwa [free_at hi]
    exact (div_pos he' (he'.trans_le (single_le_sum
      (fun b _ => free_nonneg hq (history S σ) b) (mem_univ (σ i))))).ne'
end Barvinok

namespace Barvinok
open Real Finset Equiv
variable {n : ℕ}

def priorRows (ρ : Perm (Fin n)) (i : Fin n) := univ.filter fun j => ρ j < ρ i

theorem telescope (ρ : Perm (Fin n)) (F : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ S, (F (S ∩ priorRows ρ i) - F (insert i (S ∩ priorRows ρ i))) =
      F ∅ - F S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp
    obtain ⟨a,ha,hmax⟩ := exists_max_image S ρ h
    have e : S ∩ priorRows ρ a = S.erase a := by
      ext x
      simp only [mem_inter, priorRows, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun ⟨hx,hl⟩ => ⟨fun hxa => hl.ne (congrArg ρ hxa), hx⟩,
        fun ⟨hne,hx⟩ => ⟨hx, lt_of_le_of_ne (hmax x hx) (ρ.injective.ne hne)⟩⟩
    rw [← sum_erase_add _ _ ha, e, insert_erase ha]
    have he (i) (hi : i ∈ S.erase a) : S ∩ priorRows ρ i = S.erase a ∩ priorRows ρ i := by
      ext j
      simp only [mem_inter, priorRows, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun ⟨hj,hl⟩ => ⟨⟨fun hja => (not_lt_of_ge (hmax i (mem_erase.mp hi).2))
        (hja ▸ hl), hj⟩, hl⟩, fun h => ⟨h.1.2,h.2⟩⟩
    have he' := ih (S.erase a) (erase_ssubset ha)
    rw [sum_congr rfl (fun i hi => by rw [← he i hi])] at he'
    rw [he']
    ring

def orderCost (p : Perm (Fin n) → ℝ) (ρ : Perm (Fin n)) :=
  ∑ i, cost p (priorRows ρ i) i

theorem order_entropy (p : Perm (Fin n) → ℝ) (hp : ∀ σ, 0 ≤ p σ) (ht : ∑ σ, p σ = 1)
    (ρ : Perm (Fin n)) : entropy p ≤ orderCost p ρ ∧
    (entropy p = orderCost p ρ → ∀ i, tight p (priorRows ρ i) i) := by
  let F (S) := potential p (history S)
  have h0 : F ∅ = 0 := by simp [F, potential, mass, history_eq, ht]
  have h1 : F univ = -entropy p := by
    have e (σ τ : Perm (Fin n)) : history univ σ = history univ τ ↔ σ = τ := by
      rw [history_eq]
      exact ⟨fun h => Equiv.ext fun i => h i (mem_univ _), by rintro rfl; simp⟩
    simp [F, potential, mass, e, entropy]
  have e := telescope ρ F univ
  rw [h0, h1, zero_sub, neg_neg] at e
  simp only [univ_inter] at e
  have hs (i) := reveal p hp (priorRows ρ i) i (by simp [priorRows])
  rw [← e]
  exact ⟨sum_le_sum fun i _ => (hs i).1, fun H i => (hs i).2
    ((sum_eq_sum_iff_of_le (s := univ) (fun a _ => (hs a).1)).mp H i (mem_univ i))⟩
end Barvinok

namespace Barvinok
open Real Finset Equiv
variable {n : ℕ}

theorem singleton_order (i j : Fin n) (hij : i ≠ j) : ∃ ρ : Perm (Fin n), priorRows ρ j = {i} := by
  have hn : 1 < n := by
    have h := i.isLt
    have h' := j.isLt
    have hne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    omega
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,hn⟩
  let τ := swap i a
  let ρ := τ.trans (swap (τ j) b)
  have ha : τ i = a := swap_apply_left i a
  have he : ρ i = a := by
    have ne : a ≠ τ j := by rw [← ha]; exact τ.injective.ne hij
    have ne' : a ≠ b := by simp [a,b]
    simp [ρ, ha, swap_apply_of_ne_of_ne ne ne']
  have he' : ρ j = b := by simp [ρ]
  refine ⟨ρ, ?_⟩
  ext x
  simp only [priorRows, mem_filter, mem_univ, true_and, mem_singleton, he']
  constructor
  · intro h
    apply ρ.injective
    rw [he]
    exact Fin.ext (show (ρ x).val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
  · rintro rfl
    rw [he]
    exact show (0 : ℕ) < 1 from Nat.zero_lt_one

def oneHistory (i x : Fin n) : History n := fun j => if j = i then some x else none

theorem history_one (i x : Fin n) (σ : Perm (Fin n)) :
    history {i} σ = oneHistory i x ↔ σ i = x := by
  constructor
  · intro h
    simpa [history, oneHistory] using congrFun h i
  · rintro rfl
    funext j
    by_cases e : j = i <;> simp [history, oneHistory,e]

theorem free_one (q : Fin n → ℝ) (i x y : Fin n) :
    free q (oneHistory i x) y = if x = y then 0 else q y := by
  have e : (∃ j, oneHistory i x j = some y) ↔ x = y := by
    constructor
    · rintro ⟨j,h⟩
      by_cases hj : j = i <;> simp_all [oneHistory]
    · rintro rfl
      exact ⟨i,by simp [oneHistory]⟩
  simp only [free, e]

theorem pair_tight (p : Perm (Fin n) → ℝ) (ht : ∑ σ, p σ = 1)
    (he : ∀ i j : Fin n, i ≠ j → tight p {i} j) : PairLaw (marginal p) := by
  intro i j hij y
  have e (x : Fin n) := he i j hij (oneHistory i x) y
  have eq (x : Fin n) : (if x = y then 0 else
      marginal p i x * marginal p j y / (1 - marginal p j x)) =
      mass p (joint (history {i}) (fun σ => σ j)) (oneHistory i x, y) := by
    rw [e]
    have m : mass p (history {i}) (oneHistory i x) = marginal p i x := by
      simp only [mass, history_one, marginal, Matrix.of_apply]
    have t : (∑ b, free (marginal p j) (oneHistory i x) b) = 1 - marginal p j x := by
      have he' (b) : free (marginal p j) (oneHistory i x) b =
          marginal p j b - (if x = b then marginal p j b else 0) := by
        rw [free_one]
        split <;> simp
      simp [he', sum_sub_distrib, marginal_rows p ht]
    rw [kernel, m, t, free_one]
    split <;> simp [mul_div_assoc]
  simp only [eq]
  simp only [mass, joint, Prod.mk.injEq, history_one, marginal, Matrix.of_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  by_cases h : σ j = y <;> simp [h]

theorem pair_of_orders (p : Perm (Fin n) → ℝ) (hp : ∀ σ, 0 ≤ p σ)
    (ht : ∑ σ, p σ = 1) (he : ∀ ρ, entropy p = orderCost p ρ) :
    PairLaw (marginal p) := by
  apply pair_tight p ht
  intro i j hij
  obtain ⟨ρ,hρ⟩ := singleton_order i j hij
  rw [← hρ]
  exact (order_entropy p hp ht ρ).2 (he ρ) j
end Barvinok

namespace Barvinok
open Real Finset Equiv
variable {n : ℕ}

def tailMass (q : Fin n → ℝ) (ρ : Perm (Fin n)) (j : Fin n) :=
  ∑ b, if ρ b < ρ j then 0 else q b

def rowLoss (q : Fin n → ℝ) (ρ : Perm (Fin n)) (j : Fin n) :=
  -log (q j / tailMass q ρ j)

theorem ordered_kernel (q : Fin n → ℝ) (ρ σ : Perm (Fin n)) (i : Fin n) :
    -log (kernel q (history (priorRows ρ i) σ) (σ i)) =
      rowLoss q (ρ * σ⁻¹) (σ i) := by
  have hi : i ∉ priorRows ρ i := by simp [priorRows]
  have he (b) : (∃ a, history (priorRows ρ i) σ a = some b) ↔ ρ (σ.symm b) < ρ i := by
    constructor
    · rintro ⟨a,ha⟩
      by_cases h : a ∈ priorRows ρ i
      · have hab : σ a = b := by simpa [history, h] using ha
        rw [← hab, symm_apply_apply]
        exact (mem_filter.mp h).2
      · simp [history, h] at ha
    · intro h
      refine ⟨σ.symm b, ?_⟩
      simp [history, priorRows, h]
  rw [kernel, free_at hi]
  have hi' : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  simp only [free, he, rowLoss, tailMass, Perm.mul_apply, hi']
  rfl

theorem loss_sum (p : Perm (Fin n) → ℝ) (i : Fin n) :
    ∑ ρ, cost p (priorRows ρ i) i =
      ∑ ρ, ∑ j, marginal p i j * rowLoss (marginal p i) ρ j := by
  let q := marginal p i
  have e (ρ : Perm (Fin n)) : cost p (priorRows ρ i) i =
      ∑ σ, p σ * rowLoss q (ρ * σ⁻¹) (σ i) := by
    rw [cost, ← sum_neg_distrib]
    apply sum_congr rfl
    intro σ _
    rw [← mul_neg, ordered_kernel]
  have e' (ρ : Perm (Fin n)) : ∑ j, marginal p i j * rowLoss q ρ j =
      ∑ σ, p σ * rowLoss q ρ (σ i) :=
    mass_sum p (fun σ => σ i) (rowLoss q ρ)
  change _ = ∑ ρ, ∑ j, marginal p i j * rowLoss q ρ j
  simp only [e, e']
  rw [sum_comm, sum_comm (f := fun ρ σ => p σ * rowLoss q ρ (σ i))]
  apply sum_congr rfl
  intro σ _
  exact Equiv.sum_comp (Equiv.mulRight σ⁻¹) (fun ρ => p σ * rowLoss q ρ (σ i))

def orders (n : ℕ) : ℝ := Fintype.card (Perm (Fin n))

theorem orders_pos (n : ℕ) : 0 < orders n := by
  unfold orders
  exact_mod_cast Fintype.card_pos

def rowBound (q : Fin n → ℝ) := (∑ ρ, ∑ j, q j * rowLoss q ρ j) / orders n

theorem random_order (p : Perm (Fin n) → ℝ) (hp : ∀ σ, 0 ≤ p σ) (ht : ∑ σ, p σ = 1) :
    entropy p ≤ ∑ i, rowBound (marginal p i) ∧
    (entropy p = ∑ i, rowBound (marginal p i) → PairLaw (marginal p)) := by
  have e : (∑ i, rowBound (marginal p i)) * orders n = ∑ ρ, orderCost p ρ := by
    rw [sum_mul]
    unfold orderCost
    rw [sum_comm (f := fun ρ i => cost p (priorRows ρ i) i)]
    apply sum_congr rfl
    intro i _
    rw [rowBound, loss_sum, div_mul_cancel₀ _ (orders_pos n).ne']
  have c : ∑ _ρ : Perm (Fin n), entropy p = entropy p * orders n := by
    simp [orders, mul_comm]
  have h (ρ) (_ : ρ ∈ univ) := (order_entropy p hp ht ρ).1
  constructor
  · apply le_of_mul_le_mul_right _ (orders_pos n)
    rw [e, ← c]
    exact sum_le_sum h
  · intro he
    apply pair_of_orders p hp ht
    intro ρ
    exact (sum_eq_sum_iff_of_le h).mp (by rw [c, he, e]) ρ (mem_univ _)
end Barvinok
