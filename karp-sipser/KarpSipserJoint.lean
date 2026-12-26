module
public import JLimit
@[expose] public section

/-!
# Joint independence of giant parity and cycle counts

Glasgow, Kwan, Sah and Sawhney, arXiv:2303.05435v1, §13.1.
The pair consists of the number of isolated odd cycles of the core and
the special-cycle count (Definition 1.5). We include both possible
readings of the latter statistic, on the core and on the input graph.
No limiting law for the pair is required.
-/
namespace KarpSipser
open KS KSRandom Finset Filter Topology Par Joint
noncomputable section
variable {n b : ℕ} {c ε : ℝ}

/-- The pair of counts, using the core for the special count when
`onCore` is true. An isolated special cycle contributes both markings. -/
def cyclePair (onCore : Bool) (E : Fin n → Fin n → Prop) : ℕ × ℕ :=
  (oddCount (core E),specialCount (if onCore then core E else E))

theorem uniform_pair (hc : Real.exp 1 < c) (hb : b < 2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : Bool, ∀ A : ℕ × ℕ → Prop,
      |U.probability n (c/n) (fun E => A (cyclePair t E) ∧ big E % 2 = b) -
        U.probability n (c/n) (fun E => A (cyclePair t E)) / 2| ≤ ε := by
  filter_upwards [Joint.bias hc hb he] with n h
  intro t A
  rw [U.probability_eq,U.probability_eq]
  let f (r : Data n × Data n) := ((r.1.filter fun q => q.1.card % 2 = 1).card,
    ((if t then r.1 else r.2).filter fun q => 4 ∣ q.1.card).card)
  have eq : @cyclePair n t = fun E => f (observe E) := by
    funext E
    cases t <;> simp only [cyclePair,oddCount,specialCount,f,observe,Bool.false_eq_true,
      ↓reduceIte]
  rw [eq]
  exact h (fun r => A (f r))

/-- The parity of the largest live component is asymptotically fair
jointly with any sequence of events concerning the two counts. -/
theorem joint_independence (hc : Real.exp 1 < c) (hb : b < 2)
    (t : Bool) (A : ℕ → ℕ × ℕ → Prop) :
    Tendsto (fun n : ℕ =>
      U.probability n (c/n) (fun E => A n (cyclePair t E) ∧ big E % 2 = b) -
        U.probability n (c/n) (fun E => A n (cyclePair t E)) / 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro z hz
  filter_upwards [uniform_pair hc hb (half_pos hz)] with n h
  rw [Real.dist_eq,sub_zero]
  exact (h t (A n)).trans_lt (half_lt_self hz)

private theorem split_event (p : ℝ) (t : Bool) (B : ℕ → ℕ × ℕ → Prop) :
    U.probability n p (fun E => B (big E % 2) (cyclePair t E)) =
      U.probability n p (fun E => B 0 (cyclePair t E) ∧ big E % 2 = 0) +
      U.probability n p (fun E => B 1 (cyclePair t E) ∧ big E % 2 = 1) := by
  simp only [U.probability_eq,← avg_ind,← avg_add]
  apply avg_congr
  intro s
  rcases (show big (U.net s) % 2 = 0 ∨ big (U.net s) % 2 = 1 by omega) with h|h <;>
    simp only [h, Nat.zero_ne_one,Nat.one_ne_zero,and_true,and_false,ind_no (not_false),add_zero,zero_add]

/-- Total variation in its uniform-event formulation. The comparison
law draws a fair bit independently of the actual pair at size n. -/
theorem joint_total_variation (hc : Real.exp 1 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : Bool, ∀ B : ℕ → ℕ × ℕ → Prop,
      |U.probability n (c/n) (fun E => B (big E % 2) (cyclePair t E)) -
       (U.probability n (c/n) (fun E => B 0 (cyclePair t E)) +
        U.probability n (c/n) (fun E => B 1 (cyclePair t E))) / 2| ≤ ε := by
  filter_upwards [uniform_pair hc (by decide : 0 < 2) (half_pos he),
    uniform_pair hc (by decide : 1 < 2) (half_pos he)] with n h k
  intro t B
  rw [split_event,abs_le]
  constructor <;> linarith only [abs_le.mp (h t (B 0)),abs_le.mp (k t (B 1))]

/-- Including the unique giant event and the bound on all other
components, for every terminal peeling run. -/
theorem giant_joint_independence (c : ℝ) (hc : Real.exp 1 < c) :
    ∃ d > (0:ℝ), ∀ ε > (0:ℝ), ∀ b : ℕ, b < 2 →
      ∀ t : Bool, ∀ A : ℕ → ℕ × ℕ → Prop,
      Tendsto (fun n : ℕ =>
        U.probability n (c/n) (fun E =>
          Giant d ε n E ∧ A n (cyclePair t E) ∧ big E % 2 = b) -
        U.probability n (c/n) (fun E => A n (cyclePair t E)) / 2) atTop (𝓝 0) := by
  obtain ⟨d,hd,g⟩ := giant_typical hc
  refine ⟨d,hd,?_⟩
  intro ε he b hb t A
  rw [Metric.tendsto_nhds]
  intro z hz
  filter_upwards [valid ((Real.exp_pos _).trans hc).le,g ε he _ (half_pos hz),
    uniform_pair hc hb (show 0 < z/4 by positivity)] with n hn a v
  let G (s : Board n) := Giant d ε n (U.net s)
  let B (s : Board n) := A n (cyclePair t (U.net s)) ∧ big (U.net s) % 2 = b
  have gap : |KSAttachment.mass (c/n) (fun s => G s ∧ B s) -
      KSAttachment.mass (c/n) B| ≤ KSAttachment.mass (c/n) (fun s => ¬ G s) := by
    rw [← avg_ind,← avg_ind,← avg_ind,← avg_sub]
    apply (abs_avg hn.2.1 hn.2.2.le _).trans
    apply avg_mono hn.2.1 hn.2.2.le
    intro s
    by_cases h : G s <;> by_cases j : B s <;> simp [ind,h,j]
  have u := v t (A n)
  rw [U.probability_eq,U.probability_eq] at u
  rw [Real.dist_eq,sub_zero,U.probability_eq,U.probability_eq]
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add (gap.trans a) u).trans_lt (by linarith))

#print axioms joint_independence
#print axioms joint_total_variation
#print axioms giant_joint_independence
end
end KarpSipser
