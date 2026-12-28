module

public import Mathlib.Tactic
public import Joined.SliceAverages

@[expose] public section

open Finset

namespace WindowRanks

/-- Adding an independent uniform new label to a uniform a-subset
has the uniform (a+1)-subset law, expressed as a double average. -/
theorem sliceAvg_uniform_extension {α : Type*} [DecidableEq α] (U : Finset α) (a : ℕ)
    (h : a + 1 ≤ U.card) (f : Finset α → ℝ) :
    sliceAvg U a (fun X => ∑ y ∈ U \ X, f (insert y X)) =
      ((U.card : ℝ) - a) * sliceAvg U (a + 1) f := by
  have hp := avg_pair h (fun X y => f (insert y X))
  have he : sliceAvg U (a+1) (fun S => ∑ x ∈ S, f (insert x (S.erase x))) =
      ((a : ℝ) + 1) * sliceAvg U (a+1) f := by
    rw [← avg_mul_left]
    apply avg_congr
    intro S _ hS
    have hh : (∑ x ∈ S, f (insert x (S.erase x))) = ∑ _x ∈ S, f S := by
      apply sum_congr rfl
      intro x hx
      rw [insert_erase hx]
    rw [hh, sum_const, nsmul_eq_mul, hS, Nat.cast_add, Nat.cast_one]
  rw [he] at hp
  have hA : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have H : (sliceAvg U a (fun X => ∑ y ∈ U \ X, f (insert y X)) -
      ((U.card : ℝ) - a) * sliceAvg U (a + 1) f) * ((a : ℝ) + 1) = 0 := by
    linear_combination -hp
  have HH := (mul_eq_zero.mp H).resolve_right hA.ne'
  exact sub_eq_zero.mp HH

/-- Removing the least label from a uniform slice increases the
mean of a function monotone under right shifts. The same statement
can be used for links by adjoining an untouched label to the test. -/
theorem remove_least_increases_average {α : Type*} [DecidableEq α] [LinearOrder α]
    (V : Finset α) (x : α) (hx : x ∈ V)
    (hmin : ∀ y ∈ V.erase x, x < y) (k : ℕ) (hk : k ≤ (V.erase x).card)
    (f : Finset α → ℝ)
    (hshift : ∀ X ⊆ V, ∀ y ∈ X, ∀ z ∈ V, z ∉ X → y < z → f X ≤ f (insert z (X.erase y))) :
    sliceAvg V k f ≤ sliceAvg (V.erase x) k f := by
  rcases k with _ | a
  · simp [avg_zero]
  let U := V.erase x
  have hU : a + 1 ≤ U.card := hk
  have hV : a + 1 ≤ V.card := hk.trans (card_le_card (erase_subset _ _))
  have hpoint (X : Finset α) (hX : X ⊆ U) (ha : X.card = a) :
      ((U.card : ℝ) - a) * f (insert x X) ≤ ∑ y ∈ U \ X, f (insert y X) := by
    have hXₓ : x ∉ X := fun h => (mem_erase.mp (hX h)).1 rfl
    have hstep (y : α) (hy : y ∈ U \ X) :
        f (insert x X) ≤ f (insert y X) := by
      obtain ⟨hyU, hyX⟩ := mem_sdiff.mp hy
      have hxy := hmin y hyU
      have hy' : y ∉ insert x X := by
        simp [hyX, ne_of_gt hxy]
      have hh := hshift (insert x X)
        (insert_subset hx (hX.trans (erase_subset _ _))) x (mem_insert_self _ _)
        y (mem_erase.mp hyU).2 hy' hxy
      simpa only [erase_insert hXₓ] using hh
    have hcard : ((U \ X).card : ℝ) = (U.card : ℝ) - a := by
      rw [card_sdiff_of_subset hX, Nat.cast_sub (card_le_card hX), ha]
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hstep
  have hh := avg_mono hpoint
  rw [avg_mul_left, sliceAvg_uniform_extension U a hU f] at hh
  have hdiff : (0 : ℝ) < (U.card : ℝ) - a :=
    sub_pos.mpr (by exact_mod_cast (show a < U.card by omega))
  have hh' := le_of_mul_le_mul_left hh hdiff
  have hsplit := avg_split hx hV f
  rw [hsplit]
  let θ : ℝ := ((a : ℝ) + 1) / V.card
  have hθ : 0 ≤ θ := by unfold θ; positivity
  change θ * sliceAvg U a (fun A => f (insert x A)) +
      (1 - θ) * sliceAvg U (a+1) f ≤ _
  calc
    _ ≤ θ * sliceAvg U (a+1) f + (1 - θ) * sliceAvg U (a+1) f :=
      add_le_add_left (mul_le_mul_of_nonneg_left hh' hθ) _
    _ = _ := by ring


/-- Repeating least-label replacement deletes an entire initial
segment while preserving or improving the mean of the test. -/
theorem remove_initial_segment_increases_average
    {α : Type*} [DecidableEq α] [LinearOrder α]
    (V U : Finset α) (hU : U ⊆ V)
    (hsep : ∀ x ∈ V \ U, ∀ y ∈ U, x < y) (k : ℕ) (hk : k ≤ U.card)
    (f : Finset α → ℝ)
    (hshift : ∀ X ⊆ V, ∀ y ∈ X, ∀ z ∈ V, z ∉ X → y < z → f X ≤ f (insert z (X.erase y))) :
    sliceAvg V k f ≤ sliceAvg U k f := by
  classical
  suffices h : ∀ n (V : Finset α), V.card = n → U ⊆ V →
      (∀ x ∈ V \ U, ∀ y ∈ U, x < y) →
      (∀ X ⊆ V, ∀ y ∈ X, ∀ z ∈ V, z ∉ X → y < z → f X ≤ f (insert z (X.erase y))) →
      sliceAvg V k f ≤ sliceAvg U k f by
    exact h V.card V rfl hU hsep hshift
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hcard hU hsep hshift
    by_cases He : V = U
    · subst V
      exact le_rfl
    obtain ⟨z, hz⟩ := sdiff_nonempty.mpr (fun hh => He (subset_antisymm hh hU))
    have HV : V.Nonempty := ⟨z, (mem_sdiff.mp hz).1⟩
    let x := V.min' HV
    have hx : x ∈ V := min'_mem _ _
    have hxU : x ∉ U := by
      intro hh
      exact (not_lt_of_ge (min'_le V z (mem_sdiff.mp hz).1)) (hsep z hz x hh)
    have hU' : U ⊆ V.erase x := fun y hy => mem_erase.mpr
      ⟨fun hh => hxU (hh ▸ hy), hU hy⟩
    have hMin : ∀ y ∈ V.erase x, x < y := by
      intro y hy
      exact lt_of_le_of_ne (min'_le V y (mem_erase.mp hy).2) (Ne.symm (mem_erase.mp hy).1)
    have hsmall : (V.erase x).card < n := by rw [← hcard]; exact card_erase_lt_of_mem hx
    refine (remove_least_increases_average V x hx hMin k (hk.trans (card_le_card hU')) f hshift).trans ?_
    exact ih (V.erase x).card hsmall (V.erase x) rfl hU'
      (fun y hy z hz => hsep y (mem_sdiff.mpr
        ⟨(mem_erase.mp (mem_sdiff.mp hy).1).2, (mem_sdiff.mp hy).2⟩) z hz)
      (fun X HX y hy z hz hzX hyz => hshift X (HX.trans (erase_subset _ _))
        y hy z (mem_erase.mp hz).2 hzX hyz)

/-- Conditional on any surviving real label, deleting an initial
segment still improves the link mean. -/
theorem remove_initial_segment_increases_link
    {α : Type*} [DecidableEq α] [LinearOrder α]
    (V U : Finset α) (hU : U ⊆ V)
    (hsep : ∀ x ∈ V \ U, ∀ y ∈ U, x < y) (k : ℕ) (hk : k + 1 ≤ U.card)
    (f : Finset α → ℝ)
    (hshift : ∀ X ⊆ V, ∀ y ∈ X, ∀ z ∈ V, z ∉ X → y < z → f X ≤ f (insert z (X.erase y)))
    (y : α) (hy : y ∈ U) :
    sliceAvg (V.erase y) k (fun X => f (insert y X)) ≤
      sliceAvg (U.erase y) k (fun X => f (insert y X)) := by
  apply remove_initial_segment_increases_average (V.erase y) (U.erase y)
    (erase_subset_erase y hU)
  · intro x hx z hz
    obtain ⟨hxV, hxU⟩ := mem_sdiff.mp hx
    have hxx := (mem_erase.mp hxV).1
    have hxU' : x ∉ U := fun H => hxU (mem_erase.mpr ⟨hxx, H⟩)
    exact hsep x (mem_sdiff.mpr ⟨(mem_erase.mp hxV).2, hxU'⟩) z (mem_erase.mp hz).2
  · have hh := card_erase_add_one hy
    omega
  · intro X HX a ha z hz hzX haz
    have ha' : a ≠ y := (mem_erase.mp (HX ha)).1
    have hz' : z ≠ y := (mem_erase.mp hz).1
    have hX : insert y X ⊆ V := insert_subset (hU hy) (HX.trans (erase_subset _ _))
    have hh := hshift (insert y X) hX a (mem_insert_of_mem ha) z (mem_erase.mp hz).2
      (by simp [hz', hzX]) haz
    rwa [erase_insert_of_ne (Ne.symm ha'), insert_comm z y] at hh

end WindowRanks
