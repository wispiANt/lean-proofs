module

public import Green24.Zones
public import Green24.Fifteen
public import Green24.Window

@[expose] public section

namespace Green24

theorem finite_range {c d : Nat} (pos : 0 < d) (ord : d ≤ c) (small : ¬Large c d) :
    d ≤ 26 ∧ c+d ≤ 250 := by
  unfold Large at small
  have h : d ≤ 26 := by
    by_cases a : 27 ≤ d
    · have := Nat.mul_le_mul (show 27 ≤ c by omega) a
      omega
    omega
  refine ⟨h,?_⟩
  rcases (show d=1 ∨ d=2 ∨ 3 ≤ d by omega) with rfl|rfl|a
  · omega
  · omega
  · have := Nat.mul_le_mul_right (c-3) a
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm d c] at this
    have := Nat.mul_le_mul_left d (show 3 ≤ c by omega)
    rw [Nat.mul_comm d c] at this
    omega

/-- Only bounded numerical checks remain in the finite regime. -/
def FiniteSteps : Prop := ∀ m, 15 ≤ m → m ≤ 250 → FiniteCase m

theorem finite_of_certificates
    (cert : ∀ m, 15 ≤ m → m ≤ 250 → certificate m = true) : FiniteSteps :=
  fun m lo hi => certificate_sound (cert m lo hi)

theorem split_remaining (finite : FiniteSteps) (large : LargeEstimates)
    {m : Nat} (hm : 15 ≤ m) : SplitStep m := by
  intro st B U V P D len split pos crit
  obtain ⟨p,ne,le⟩ := choose_parity split
  have dp : 0 < (minor p B).length := Nat.pos_of_ne_zero ne
  have ord : (minor p B).length ≤ (major p B).length := by rw [← cell_c]; exact le
  by_cases h : Large (major p B).length (minor p B).length
  · rw [← len]
    exact D.large (by rw [len]; exact st) p dp ord h large
  · obtain ⟨d,s⟩ := finite_range dp ord h
    have sum : (major p B).length + (minor p B).length = B.length := cut_length _ _
    have check := finite m hm (by omega)
    rw [← len] at crit check ⊢
    exact D.finite_case (by rw [len]; exact st) p dp d ord h pos
      (crit.resolve_left (by omega)) check

/-- The geometric certificate only needs the six parity-by-residue counts
and the majority width. No second digit parameters occur in the prices. -/
def Intermediate : Prop :=
  ∀ (h : Profile) (e : Int) (u : Nat), (e=1 ∨ e=2) →
    let m := h.sum.mass
    let c := h.sum.c
    let d := h.sum.d
    0 < d → 3*d ≤ 2*c → c < 100*d → 720 ≤ c*d → 0 < u → 2*u+d ≤ 2*c →
    (u+d ≤ c ∨ (d ≤ 3 ∧ u+d ≤ c+1)) →
    3*(h.cycle e fun i j => min i.c j.mass) + u ≥ 2*m →
    3*(h.cycle e fun i j => G4 i.c j.mass u)+9+4*((m-u)*(m-u)) ≥ 4*(m*m) →
    ∀ both, ¬ h.marginsOK e u both → Priced h e u both

theorem intermediate_of_cover : Intermediate := by
  intro h e u he
  dsimp only
  intro dp ratio small reg up le width sl cr both bad
  have mass : h.sum.mass=h.sum.c+h.sum.d := rfl
  have hc : h.sum.c=h.a.c+h.b.c+h.c.c := by simp only [Cell.c,Profile.sum]; omega
  have hd : h.sum.d=h.a.d+h.b.d+h.c.d := rfl
  rw [mass] at sl cr
  rcases he with rfl|rfl
  · have d : Cone.Domain both h.a h.b h.c u := by
      unfold Cone.Domain
      rw [← hc,← hd]
      exact ⟨dp,ratio,small,reg,up,le,width,sl,bad⟩
    have q := Cone.Pair.resolve_zones h.a h.b h.c u both d (by
      unfold Cone.Admissible
      rw [← hc,← hd]
      exact cr)
    simp only [Cone.resolved,← hc,← hd] at q
    simp only [Priced,priceSum,Profile.shift,Profile.cycle,Profile.dot,Int.reduceSub,
      Int.reduceEq,if_true,if_false,mass,Int.natCast_add]
    exact q
  · have c' : h.sum.c=h.a.c+h.c.c+h.b.c := by omega
    have d' : h.sum.d=h.a.d+h.c.d+h.b.d := by omega
    simp only [Profile.cycle,Int.reduceEq,if_false] at sl cr
    have d : Cone.Domain both h.a h.c h.b u := by
      unfold Cone.Domain
      rw [← c',← d']
      exact ⟨dp,ratio,small,reg,up,le,width,by omega,bad⟩
    have q := Cone.Pair.resolve_zones h.a h.c h.b u both d (by
      unfold Cone.Admissible
      rw [← c',← d']
      dsimp only
      omega)
    simp only [Cone.resolved,← c',← d'] at q
    simp only [Priced,priceSum,Profile.shift,Profile.cycle,Profile.dot,Int.reduceSub,
      Int.reduceEq,if_true,if_false,mass,Int.natCast_add]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      Int.add_assoc,Int.add_comm,Int.add_left_comm] using q

theorem large_of_intermediate (est : Intermediate) : LargeEstimates := by
  apply core_to_large realGap
  intro h e w he
  dsimp only
  intro dp ord reg up le slope cap both
  by_cases size : 100*h.sum.d ≤ h.sum.c
  · exact minority_charge h e w he dp size up (by omega) slope both
  · unfold Large at reg
    obtain ⟨ratio,width⟩ := profile_range h e w.c ord (by omega) le slope cap
    apply priced_charge h e w both (by omega) (by omega)
    by_cases ok : h.marginsOK e w.c both
    · exact simple_priced h e w.c both he ok
    exact est h e w.c he dp ratio (by omega) (by omega) up le width slope cap both ok

theorem strengthened_of_estimates (finite : FiniteSteps)
    (allocation : Intermediate) (n : Nat) : StrengthenedBelow n := by
  induction n with
  | zero => exact shorter (by decide) base_fifteen
  | succ n ih =>
    by_cases h : 15 ≤ n
    · exact next_size (by omega) ih (split_remaining finite (large_of_intermediate allocation) h)
    · exact shorter (by omega) base_fifteen

/-- Conditional reduction. Both remaining estimates are hypotheses. -/
theorem maximum_of_estimates (finite : FiniteSteps)
    (allocation : Intermediate) (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) :=
  maximum_of_strengthened n (strengthened_of_estimates finite allocation n) hn

theorem maximum_of_finite (finite : FiniteSteps)
    (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) :=
  maximum_of_estimates finite intermediate_of_cover n hn

theorem maximum_of_certificates
    (finite : ∀ m, 15 ≤ m → m ≤ 250 → certificate m = true)
    (n : Nat) (hn : 1 ≤ n) : Maximum n (target n) :=
  maximum_of_estimates (finite_of_certificates finite) intermediate_of_cover n hn

end Green24
