module

-- Adapted from erdos-frankl-cross EF.Peaks (Apache-2.0). Local dependencies and above-half scope.
public import Many.Signs

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable {f : ℕ → ℝ} {k a b : ℕ}

def peaks (k : ℕ) (f : ℕ → ℝ) := (range (k+1)).filter fun i => f i = best k f
theorem below (ha : a ≤ k) : f a ≤ best k f :=
  le_sup' f (mem_range.mpr (Nat.lt_succ_iff.mpr ha))

theorem peak_iff : a ∈ peaks k f ↔ a ≤ k ∧ best k f ≤ f a := by
  simp only [peaks,mem_filter,mem_range,Nat.lt_succ_iff]
  exact and_congr_right fun ha => ⟨fun h => h.ge,fun h => (below ha).antisymm h⟩

theorem exists_peak (k : ℕ) (f : ℕ → ℝ) : (peaks k f).Nonempty := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (s := range (k+1)) ⟨0,by simp⟩ f
  exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩

def Turns (k : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ a, a+1 < k → f (a+1) ≤ f a → f (a+2) < f (a+1)

theorem downhill (h : Turns k f) (ha : f (a+1) ≤ f a) (hab : a < b) (hb : b < k) :
    f (b+1) < f b := by
  induction b,hab using Nat.le_induction with
  | base => exact h _ hb ha
  | succ b he ih => exact h _ hb (ih (by omega)).le

theorem left_of_peak (h : Turns k f) (hb : b ∈ peaks k f) (ha : a < b) :
    f a ≤ f (a+1) ∧ (f (a+1) ≤ f a → a+1 = b) := by
  obtain ⟨le,mx⟩ := peak_iff.mp hb
  by_cases e : a+1 = b
  · rw [e]
    exact ⟨(below (by omega)).trans mx,fun _ => rfl⟩
  have hn : ¬ f (a+1) ≤ f a := by
    intro he
    have lt := downhill h he (show a < b-1 by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at lt
    exact lt.not_ge ((below (by omega)).trans mx)
  exact ⟨(lt_of_not_ge hn).le, fun he => (hn he).elim⟩

theorem profile (h : Turns k f) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ i+1 ∧ j ≤ k ∧ peaks k f = Icc i j ∧
      (∀ a < i, f a < f (a+1)) ∧ (∀ a, j ≤ a → a < k → f (a+1) < f a) := by
  have ne := exists_peak k f
  let i := (peaks k f).min' ne
  let j := (peaks k f).max' ne
  have hi : i ∈ peaks k f := min'_mem _ ne
  have hj : j ∈ peaks k f := max'_mem _ ne
  have hlo : ∀ a ∈ peaks k f, i ≤ a := fun a ha => min'_le _ a ha
  have hup : ∀ a ∈ peaks k f, a ≤ j := fun a ha => le_max' _ a ha
  obtain ⟨le,mx⟩ := peak_iff.mp hi
  obtain ⟨le',mx'⟩ := peak_iff.mp hj
  have adj : j ≤ i+1 := by
    by_contra! hf
    have he := (left_of_peak h hj (show i < j by omega)).2
      ((below (by omega)).trans mx)
    omega
  refine ⟨i,j,hlo _ hj,adj,le',?_,?_,?_⟩
  · ext a
    rw [mem_Icc]
    refine ⟨fun ha => ⟨hlo _ ha,hup _ ha⟩,fun ⟨ha,hb⟩ => ?_⟩
    rcases (show a = i ∨ a = j by omega) with rfl|rfl <;> assumption
  · intro a ha
    apply lt_of_not_ge
    intro he
    have e := (left_of_peak h hi ha).2 he
    rw [e] at he
    exact ha.not_ge (hlo a (peak_iff.mpr ⟨by omega,mx.trans he⟩))
  · intro a ha hb
    rcases ha.eq_or_lt with e|lt
    · subst a
      apply lt_of_not_ge
      intro he
      have := hup _ (peak_iff.mpr ⟨hb,mx'.trans he⟩)
      omega
    exact downhill h ((below (by omega)).trans mx') lt hb

variable {q : ℝ} {r n t : ℕ}

theorem single_turns (hr : 3 ≤ r) (hw : RangeOK q r) :
    Turns ((n-t)/r) (single q r n t) := by
  intro a ha h
  have hq : 0 < q := hw.1
  have he : r*(a+2) ≤ n-t := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp ha
  have hf := (Nat.mul_le_mul_left r (show a+1 ≤ a+2 by omega)).trans he
  exact (sign_iff hr hq he).2.mpr (diff_drop hr hw ((sign_iff hr hq hf).1.mp h))
end EF.Weighted
