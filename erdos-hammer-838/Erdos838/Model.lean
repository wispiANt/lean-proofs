module

public import Erdos838.Grid

/-! Propagate a simultaneous rounding of all laws and weights through
partition sums, suffix charges, the two chain maxima, and the cutoff. -/

@[expose] public section
namespace Erdos838.Core

variable {ι κ : Type} [DecidableEq κ]

/-- The extra letter is represented by none. Shorter alphabets can use
zero masses. Labels for the partition blocks are drawn from the alphabet. -/
structure Design (ι κ : Type) where
  entries : List ι
  letters : List κ
  prior : ι → Nat → Option κ → Option κ
  chains : ι → Chains

structure Assignment (ι κ : Type) where
  w : ι → Rat
  law : ι → κ → Rat

def Assignment.round (p : Assignment ι κ) (J : Nat) : Assignment ι κ where
  w := down J ∘ p.w
  law i := down J ∘ p.law i

namespace Design

variable (d : Design ι κ)

omit [DecidableEq κ] in
def Admissible (p : Assignment ι κ) : Prop :=
  (∀ i ∈ d.entries, 0 ≤ p.w i) ∧ total d.entries p.w ≤ 1 ∧
    ∀ i ∈ d.entries, (∀ a ∈ d.letters, 0 ≤ p.law i a) ∧ total d.letters (p.law i) ≤ 1

omit [DecidableEq κ] in
theorem round_admissible (p : Assignment ι κ) (hp : d.Admissible p) (J : Nat)
    (hj : 0 < J) : d.Admissible (p.round J) := by
  refine ⟨fun i hi => (down_bounds J hj _ (hp.1 i hi)).1,
    Rat.le_trans (round_total d.entries p.w J hj hp.1).1 hp.2.1, ?_⟩
  intro i hi
  obtain ⟨a,b⟩ := hp.2.2 i hi
  exact ⟨fun j hj' => (down_bounds J hj _ (a j hj')).1,
    Rat.le_trans (round_total d.letters (p.law i) J hj a).1 b⟩

def finalH (h : Rat → Rat) (p : Assignment ι κ) (i : ι) :=
  partitionH d.letters (padded d.letters) id h (p.law i)

def priorH (h : Rat → Rat) (p : Assignment ι κ) (j : Nat) (i : ι) :=
  if j = 0 then 0 else
    partitionH d.letters (padded d.letters) (d.prior i j) h (p.law i)

def suffixH (h : Rat → Rat) (p : Assignment ι κ) (j : Nat) (i : ι) :=
  d.finalH h p i - d.priorH h p j i

def charge (h : Rat → Rat) (p : Assignment ι κ) (j : Nat) :=
  weighted d.entries p.w (d.suffixH h p j)

def sample (h : Rat → Rat) (p : Assignment ι κ) : Sample where
  S := d.charge h p 0
  N := numerator d.entries p.w d.chains (d.charge h p)

/-- Range only needed for the two assignments being compared.
No assumption is made here on the variation of their entropies. -/
def Range (h : Rat → Rat) (p : Assignment ι κ) (ℓ : Rat) :=
  ∀ j, ∀ i ∈ d.entries, 0 ≤ d.suffixH h p j i ∧ d.suffixH h p j i ≤ ℓ

structure Controls (h : Rat → Rat) (B ℓ c L slack δ : Rat) (J : Nat) : Prop where
  atoms : AtomBound h c L slack
  positive : 0 < J
  size : 1 ≤ B
  level : 0 ≤ L
  logBound : 0 ≤ ℓ
  step : 0 ≤ δ
  distinct : (padded d.letters).Nodup
  labels : ∀ i ∈ d.entries, ∀ j, ∀ a ∈ padded d.letters, d.prior i j a ∈ padded d.letters
  blockError : ((padded d.letters).length : Rat)*slack ≤ 2*δ
  lawError : (d.letters.length : Rat)*(1/J) ≤ δ
  weightError : (d.entries.length : Rat)*(1/J) ≤ δ
  length : ∀ i ∈ d.entries, (d.chains i).bounded B

variable {h : Rat → Rat} {B ℓ c L slack δ : Rat} {J : Nat}

theorem suffix_round (p : Assignment ι κ) (hp : d.Admissible p)
    (a : d.Controls h B ℓ c L slack δ J) (j : Nat) (i : ι) (hi : i ∈ d.entries) :
    let u := d.suffixH h p j i
    let v := d.suffixH h (p.round J) j i
    v ≤ u + 2*(δ*(L+2)) ∧ u ≤ v + 2*(δ*(L+2)) := by
  obtain ⟨hx,ht⟩ := hp.2.2 i hi
  have eq := partition_round d.letters (padded d.letters) id a.distinct (fun _ ha => ha)
    _ hx ht a.atoms a.level a.blockError J a.positive a.lawError
  have ep := partition_round d.letters (padded d.letters) (d.prior i j)
    a.distinct (a.labels i hi j) _ hx ht a.atoms a.level a.blockError J a.positive a.lawError
  have hd := Rat.mul_nonneg a.step (show 0 ≤ L+2 by have := a.level; grind)
  simp only [suffixH, finalH, priorH, Assignment.round]
  split <;> grind


omit [DecidableEq κ] in
private theorem weight_tv (p : Assignment ι κ) (hp : d.Admissible p)
    (a : d.Controls h B ℓ c L slack δ J) :
    TV d.entries p.w (p.round J).w ≤ 2*δ ∧ TV d.entries (p.round J).w p.w ≤ 2*δ := by
  have z : TV d.entries p.w (p.round J).w ≤ 0 := by
    apply Rat.le_trans (b:=total d.entries (fun _ => 0))
    · apply total_le
      intro i hi
      change pos (down J (p.w i) - p.w i) ≤ 0
      have e := (down_bounds J a.positive _ (hp.1 i hi)).2.1
      unfold pos
      split <;> grind
    · rw [total_const, Rat.mul_zero]; exact Rat.le_refl
  have t := tv_balance d.entries p.w (p.round J).w
  have u : total d.entries p.w ≤ total d.entries (p.round J).w +
      (d.entries.length : Rat) * (1/J) := (round_total _ _ _ a.positive hp.1).2
  have v := a.weightError
  have w := a.step
  grind

theorem charge_round (p : Assignment ι κ) (hp : d.Admissible p)
    (a : d.Controls h B ℓ c L slack δ J)
    (hx : d.Range h p ℓ) (hy : d.Range h (p.round J) ℓ) (j : Nat) :
    let u := d.charge h p j
    let v := d.charge h (p.round J) j
    v ≤ u + suffixError δ L ℓ ∧ u ≤ v + suffixError δ L ℓ := by
  have hv := d.round_admissible p hp J a.positive
  obtain ⟨hw,hv'⟩ := d.weight_tv p hp a
  have hd := Rat.mul_nonneg a.step (show 0 ≤ L+2 by have := a.level; grind)
  have ha : 0 ≤ 2*(δ*(L+2)) := by grind
  have e : suffixError δ L ℓ = 2*(δ*(L+2)) + ℓ*(2*δ) := by unfold suffixError; grind
  rw [e]
  exact ⟨weighted_change d.entries p.w (p.round J).w _ _ _ _ _ ha a.logBound hv.1 hv.2.1
      (hx j) (fun i hi => (d.suffix_round p hp a j i hi).1) hw,
    weighted_change d.entries (p.round J).w p.w _ _ _ _ _ ha a.logBound hp.1 hp.2.1
      (hy j) (fun i hi => (d.suffix_round p hp a j i hi).2) hv'⟩

end Design
end Erdos838.Core
