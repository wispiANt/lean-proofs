module
public import KarpSipser
public import KarpSipserJoint
public import CoreOrder
@[expose] public section

namespace KarpSipser
open Finset Filter Topology
noncomputable section
open scoped Classical

/-- Largest order of a component after dropping isolates. Two vertices
belong together when a finite walk in the terminal graph connects them. -/
def componentOrder {n : ℕ} (H : Fin n → Fin n → Prop) :=
  univ.sup fun i => ((KS.live H).filter (Relation.ReflTransGen H i)).card

/-- In the bipartite model, the maximum matching leaves exactly the
larger terminal isolate count unmatched on each side, with high probability. -/
theorem bipartite_matching (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => probability n (min 1 (c/n)) Attains) atTop (𝓝 1) := by
  exact exact_matching c hc hne

/-- In the ordinary model, the maximum number covered by disjoint
edges and cycles equals n minus the terminal isolate count with high
probability. A two-element orbit represents one edge. -/
theorem ordinary_coverage (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => U.probability n (min 1 (c/n)) KSDouble.Attains) atTop (𝓝 1) := by
  exact exact_coverage c hc hne

private theorem componentOrder_eq {n k : ℕ} {s : KSRandom.Board n}
    {H : Fin n → Fin n → Prop} (p : KSDouble.Peels (U.net s) H k)
    (t : KSDouble.Terminal H) : componentOrder H = Par.big (U.net s) := by
  unfold componentOrder Par.big
  apply sup_congr rfl
  intro i _
  congr 1
  ext j
  rw [mem_filter,Par.part_path (U.sym s) (U.irr s) p t]

/-- For either residue, a giant of that parity has limiting probability
one half. It contains a strict majority of the live core, has linear order,
and leaves at most ε n live vertices in all other components combined. -/
theorem giant_order_parity (c : ℝ) (hc : Real.exp 1 < c) :
    ∃ d > (0:ℝ), ∀ ε > (0:ℝ), ∀ b : ℕ, b < 2 →
      Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          d*n ≤ componentOrder H ∧
          (KS.live H).card < 2 * componentOrder H ∧
          ((KS.live H).card:ℝ) ≤ componentOrder H + ε*n ∧
          componentOrder H % 2 = b)) atTop (𝓝 (1/2)) := by
  obtain ⟨d,hd,g⟩ := giant_parity c hc
  refine ⟨d,hd,?_⟩
  intro ε he b hb
  let η := min ε (d/2)
  have v := KSRandom.valid ((Real.exp_pos _).trans hc).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g η (lt_min he (half_pos hd)) b hb) (largest_parity hc hb) ?_ ?_
  · filter_upwards [v] with n hn
    rw [U.probability_eq,U.probability_eq]
    apply KSAttachment.mass_mono hn.2.1 hn.2.2.le
    rintro s ⟨⟨i,hi,lo,_,_,rest⟩,bit⟩ H k p t
    rw [componentOrder_eq p t]
    have ⟨eq,small⟩ := rest H k p t
    have sub : Par.part (U.net s) i ⊆ KS.live H := by rw [eq]; exact filter_subset _ _
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),hi] at small
    have lim := mul_le_mul_of_nonneg_right (show η ≤ d/2 from min_le_right _ _) hn.1.le
    have out := mul_le_mul_of_nonneg_right (show η ≤ ε from min_le_left _ _) hn.1.le
    refine ⟨lo,?_,by linarith,bit⟩
    exact_mod_cast (show ((KS.live H).card:ℝ) < 2 * Par.big (U.net s) by
      linarith [mul_pos hd hn.1])
  · filter_upwards [v] with n hn
    rw [U.probability_eq,U.probability_eq]
    apply KSAttachment.mass_mono hn.2.1 hn.2.2.le
    intro s h
    obtain ⟨H,k,p,t⟩ := KSDouble.terminal_exists (U.sym s) (U.irr s)
    rw [← componentOrder_eq p t]
    exact (h H k p t).2.2.2


/-- Evaluate an event on every terminal run. With no override, use
the observed largest order modulo two. A fixed override supplies the
independent comparison bit. The second count uses H when t is true. -/
def cycleEvent {n : ℕ} (t : Bool) (B : ℕ → ℕ × ℕ → Prop) (bit : Option ℕ)
    (E : Fin n → Fin n → Prop) : Prop :=
  ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
    B (bit.getD (componentOrder H % 2))
      (Joint.oddCount H,Joint.specialCount (if t then H else E))

/-- Positive limiting density of the live core for all terminal runs. -/
theorem positive_core_density (c : ℝ) (hc : Real.exp 1 < c) :
    ∃ ρ > (0:ℝ), ∀ η > (0:ℝ),
      Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          |((KS.live H).card:ℝ)/n - ρ| < η)) atTop (𝓝 1) := by
  exact ⟨_,core_order_limit c hc⟩

private theorem cycleEvent_probability (n : ℕ) (p : ℝ) (t : Bool)
    (B : ℕ → ℕ × ℕ → Prop) (bit : Option ℕ) :
    U.probability n p (cycleEvent t B bit) =
      U.probability n p (fun E => B (bit.getD (Par.big E % 2)) (cyclePair t E)) := by
  rw [U.probability_eq,U.probability_eq]
  apply congrArg (KSAttachment.mass p)
  funext s
  apply propext
  have eq {H k} (r : KSDouble.Peels (U.net s) H k) (u : KSDouble.Terminal H) :
      H = KS.core (U.net s) :=
    (KS.canonical (KSDouble.peels_double (U.sym s) (U.irr s) r)
      ((KSDouble.terminal_iff (KSDouble.peels_sym (U.sym s) r)).mp u)).1
  constructor
  · intro h
    obtain ⟨H,k,r,u⟩ := KSDouble.terminal_exists (U.sym s) (U.irr s)
    have g := h H k r u
    rw [componentOrder_eq r u,eq r u] at g
    exact g
  · intro h H k r u
    rw [componentOrder_eq r u,eq r u]
    exact h

/-- Uniform over all events in parity and both counts. The comparison
law replaces parity by an independent fair bit at the same graph size. -/
theorem parity_cycle_independence (c : ℝ) (hc : Real.exp 1 < c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : Bool, ∀ B : ℕ → ℕ × ℕ → Prop,
      |U.probability n (c/n) (cycleEvent t B none) -
       (U.probability n (c/n) (cycleEvent t B (some 0)) +
        U.probability n (c/n) (cycleEvent t B (some 1))) / 2| ≤ ε := by
  filter_upwards [joint_total_variation hc he] with n h
  intro t B
  rw [cycleEvent_probability,cycleEvent_probability,cycleEvent_probability]
  exact h t B

end
end KarpSipser
