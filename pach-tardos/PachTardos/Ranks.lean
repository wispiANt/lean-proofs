module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The weighted deletion coupling of informal-proof.md, Section 2.
Ranks are indexed by the lower cardinality k. -/
noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α]

def wt (w : α → ℝ) (E : Finset α) := ∏ i ∈ E, w i
def total (w : α → ℝ) (I : Finset α) (k : ℕ) :=
  ∑ E ∈ I.powersetCard k, wt w E

abbrev Sample (α : Type*) := Σ _ : Finset α, Σ _ : Finset α, α
def samples (I : Finset α) (k : ℕ) : Finset (Sample α) :=
  (I.powersetCard (k+1)).sigma fun E => (I.powersetCard k).sigma fun T => E \ T

def swap (q : Sample α) : Sample α :=
  ⟨insert q.2.2 q.2.1, q.1.erase q.2.2, q.2.2⟩

def joint (w : α → ℝ) (q : Sample α) : ℝ :=
  wt w q.1 * wt w q.2.1 / ((q.1 \ q.2.1).card : ℝ)

variable {I E T : Finset α} {k : ℕ} {x : α}

lemma mem_samples :
    (⟨E,T,x⟩ : Sample α) ∈ samples I k ↔
    (E ⊆ I ∧ E.card = k+1) ∧ (T ⊆ I ∧ T.card = k) ∧ x ∈ E ∧ x ∉ T := by
  simp only [samples, mem_sigma, mem_powersetCard, mem_sdiff]

lemma swap_mem : ∀ q ∈ samples I k, swap q ∈ samples I k := by
  rintro ⟨E,T,x⟩ h
  obtain ⟨⟨hE,e⟩,⟨hT,t⟩,hx,ht⟩ := mem_samples.mp h
  exact mem_samples.mpr ⟨⟨insert_subset (hE hx) hT, by rw [card_insert_of_notMem ht,t]⟩,
    ⟨(erase_subset _ _).trans hE, by rw [card_erase_of_mem hx,e]; rfl⟩,
    mem_insert_self _ _, notMem_erase _ _⟩

lemma swap_inv : ∀ q ∈ samples I k, swap (swap q) = q := by
  rintro ⟨E,T,x⟩ h
  obtain ⟨_,_,hx,ht⟩ := mem_samples.mp h
  simp [swap, insert_erase hx, erase_insert ht]

lemma choices (hE : E.card = k+1) (hT : T.card = k) (hx : x ∈ E) :
    (insert x T \ E.erase x).card = (E \ T).card := by
  have hu : insert x T ∪ E.erase x = E ∪ T := by
    ext y
    by_cases hy : y = x
    · simp [hy,hx]
    · simp [hy, or_comm]
  have a := card_sdiff_add_card (insert x T) (E.erase x)
  rw [hu, card_erase_of_mem hx] at a
  have b := card_sdiff_add_card E T
  omega

lemma joint_swap (w : α → ℝ) : ∀ q ∈ samples I k, joint w q = joint w (swap q) := by
  rintro ⟨E,T,x⟩ h
  obtain ⟨⟨_,e⟩,⟨_,t⟩,hx,ht⟩ := mem_samples.mp h
  simp only [joint,swap,choices e t hx,wt,prod_insert ht]
  conv => lhs; lhs; lhs; rw [← mul_prod_erase _ w hx]
  ac_rfl

theorem exchange (w : α → ℝ) (f : Sample α → ℝ) :
    ∑ q ∈ samples I k, joint w q * f (swap q) =
    ∑ q ∈ samples I k, joint w q * f q := by
  refine sum_nbij' swap swap swap_mem swap_mem swap_inv swap_inv ?_
  intro q h
  exact congrArg (· * f (swap q)) (joint_swap w q h)

lemma options_pos (hE : E.card = k+1) (hT : T.card = k) :
    0 < ((E \ T).card : ℝ) := by
  have := card_le_card_sdiff_add_card (s := E) (t := T)
  exact_mod_cast (show 0 < (E \ T).card by omega)

theorem independent (w : α → ℝ) (f : Finset α → Finset α → ℝ) :
    ∑ q ∈ samples I k, joint w q * f q.1 q.2.1 =
    ∑ E ∈ I.powersetCard (k+1), ∑ T ∈ I.powersetCard k, wt w E * wt w T * f E T := by
  rw [samples, sum_sigma]
  refine sum_congr rfl ?_
  intro E hE
  rw [sum_sigma]
  refine sum_congr rfl ?_
  intro T hT
  have hp := options_pos (mem_powersetCard.mp hE).2 (mem_powersetCard.mp hT).2
  simp only [joint, sum_const, nsmul_eq_mul]
  field_simp

/-- Uniform deletion from E minus T has the lower weighted law.
The equality is unnormalized and holds even for signed weights. -/
theorem deletion (w : α → ℝ) (f : Finset α → ℝ) :
    ∑ q ∈ samples I k, joint w q * f (q.1.erase q.2.2) =
    total w I (k+1) * ∑ T ∈ I.powersetCard k, wt w T * f T := by
  refine (exchange w (I := I) (k := k) (fun q => f q.2.1)).trans ?_
  refine (independent w (fun _ T => f T)).trans ?_
  simp only [total, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end PT.Rank
