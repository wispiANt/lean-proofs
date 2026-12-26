module
public import PLimit
public import PInterpret
@[expose] public section

/-!
# Parity of the giant component of the Karp–Sipser core

For fixed c > e, the core contains with high probability a unique largest
component of linear order. The two residues of its order have limiting
probability one half. The switch tests this component directly, irrespective
of the parity of the vertices elsewhere in the core.
-/
namespace KarpSipser
open KS KSRandom Finset Filter Topology Par
noncomputable section
variable {n b : ℕ} {c d ε : ℝ}

open scoped Classical
/-- The giant has at least d n vertices, and at most ε n live vertices
lie outside it. All completed ordinary peeling runs have the same giant.
The bound includes the vertices in all other cycle components. -/
def Giant (d ε : ℝ) (n : ℕ) (E : Fin n → Fin n → Prop) :=
  ∃ i, (part E i).card = big E ∧ d*n ≤ big E ∧
    (∀ j, (part E j).card = big E → part E j = part E i) ∧
    ((otherCycles E i).card:ℝ) ≤ ε*n ∧
    ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
      part E i = (live H).filter (Relation.ReflTransGen H i) ∧
      (((live H \ part E i).card):ℝ) ≤ ε*n

theorem giant_typical (hc : Real.exp 1 < c) :
    ∃ d > (0:ℝ), ∀ ε > (0:ℝ), U.Typical c (Giant d ε) := by
  have hp := (Real.exp_pos _).trans hc
  obtain ⟨δ,hd,l⟩ := PSize.large hc
  refine ⟨δ/2,half_pos hd,?_⟩
  intro ε he z hz
  have u := U.Typical.both hp.le l (Par.giant hp (lt_min he (show 0 < δ/4 by positivity)))
  refine URect.Usually.imp hp.le (u z hz) ?_
  rintro n hn s ⟨lo,hi⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by exact_mod_cast hn)
  obtain ⟨i,_,bi⟩ := univ.exists_mem_eq_sup univ_nonempty (fun i => (part (U.net s) i).card)
  change big (U.net s) = _ at bi
  have a := mul_le_mul_of_nonneg_right (min_le_right ε (δ/4)) hn.le
  have t := mul_le_mul_of_nonneg_right (min_le_left ε (δ/4)) hn.le
  have pos := mul_pos hd hn
  have maj : (live (core (U.net s))).card < 2 * big (U.net s) := by
    exact_mod_cast (show ((live (core (U.net s))).card:ℝ) < 2 * big (U.net s) by linarith)
  have rem : (((live (core (U.net s))).card - big (U.net s) : ℕ):ℝ) ≤ ε*n := by
    rw [Nat.cast_sub (big_le _)]
    linarith
  refine ⟨i,bi.symm,by linarith,fun j h => big_unique (U.sym s) h.ge bi.le maj,
    (Nat.cast_le.mpr (cycle_waste (U.sym s) bi.le)).trans rem,?_⟩
  intro H k p tr
  constructor
  · ext j
    exact (part_path (U.sym s) (U.irr s) p tr).trans mem_filter.symm
  · have eq := (canonical (KSDouble.peels_double (U.sym s) (U.irr s) p)
      ((KSDouble.terminal_iff (KSDouble.peels_sym (U.sym s) p)).mp tr)).1
    rw [eq,card_sdiff_of_subset (part_sub_live _ _),← bi]
    exact rem

/-- The order of the largest live component, taking zero for an empty
core. The theorem below also includes the giant event in the probability. -/
theorem largest_parity (hc : Real.exp 1 < c) (hb : b < 2) :
    Tendsto (fun n : ℕ => U.probability n (c/n) (fun E => big E % 2 = b)) atTop (𝓝 (1/2)) :=
  fair hc hb

/-- Both parity probabilities tend to one half even when requiring the
unique giant and controlling all other components simultaneously. -/
theorem giant_parity (c : ℝ) (hc : Real.exp 1 < c) :
    ∃ d > (0:ℝ), ∀ ε > (0:ℝ), ∀ b : ℕ, b < 2 →
      Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
        Giant d ε n E ∧ big E % 2 = b)) atTop (𝓝 (1/2)) := by
  obtain ⟨d,hd,g⟩ := giant_typical hc
  refine ⟨d,hd,?_⟩
  intro ε he b hb
  rw [Metric.tendsto_nhds]
  intro z hz
  filter_upwards [valid ((Real.exp_pos _).trans hc).le,g ε he _ (half_pos hz),
    Metric.tendsto_nhds.mp (fair hc hb) _ (half_pos hz)] with n hn a v
  let A (s : Board n) := Giant d ε n (U.net s)
  let B (s : Board n) := big (U.net s) % 2 = b
  have gap : |KSAttachment.mass (c/n) (fun s => A s ∧ B s) -
      KSAttachment.mass (c/n) B| ≤ KSAttachment.mass (c/n) (fun s => ¬ A s) := by
    rw [← avg_ind,← avg_ind,← avg_ind,← avg_sub]
    apply (abs_avg hn.2.1 hn.2.2.le _).trans
    apply avg_mono hn.2.1 hn.2.2.le
    intro s
    by_cases h : A s <;> by_cases j : B s <;> simp [ind,h,j]
  rw [Real.dist_eq,U.probability_eq] at v ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt (gap.trans a) v).trans_eq
    (add_halves z))

#print axioms largest_parity
#print axioms giant_typical
#print axioms giant_parity
end
end KarpSipser
