module
public import PSize
public import KSDoubleConditional
public import KSUstatement

@[expose] public section
namespace PSize
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology Filter ULocal URect
noncomputable section
variable {c z δ : ℝ}

/-- An upper certificate at every finite depth. A surviving vertex and both
of its surviving neighbours belong to the stable witness. -/
theorem live_mixed {n : ℕ} (s : Board n) (t : ℕ) :
    live (core (U.net s)) ⊆ active (mixed (2*t+1)) (U.net s) := by
  classical
  obtain ⟨p,h⟩ := run (U.net s)
  obtain ⟨S,stable,cover⟩ := stable_witness p h
  have rootS (i) (hi : S i) : root (2*t+1+1) (U.net s) i := by
    apply stable_active (U.rev_net s) (T:=univ.filter S) _ (by simpa using hi)
    simpa using stable
  have sym := KSDouble.core_sym (U.sym s)
  intro i a
  obtain ⟨x,hx⟩ := mem_live.mp a
  obtain ⟨y,hy,ne⟩ := (KSDouble.terminal_iff sym).mpr h i x hx
  have send (j) (e : core (U.net s) i j) :
      signal (2*t+1+1) (KS.rev (U.net s)) j i := by
    rw [U.rev_net]
    exact fun k _ g => rootS j (cover _ _ e) k g
  exact mem_active.mpr ⟨rootS i (cover _ _ (sym _ _ hx)),
    y,x,ne,terminal_sub p _ _ hy,terminal_sub p _ _ hx,send y hy,send x hx⟩

theorem core_fraction (he : Real.exp 1 < c) {η : ℝ} (hη : 0 < η) :
    U.Typical c (fun n E => |((live (core E)).card:ℝ)/n - limit c| < η) := by
  have hc := (Real.exp_pos _).trans he
  let δ := η / 8
  have hd : 0 < δ := by unfold δ; positivity
  intro z hz
  have hz' : 0 < z/4 := by positivity
  obtain ⟨K,hK⟩ := (clean_law hc.le hz' hd 1).exists
  let L := (volume K 1 : ℝ)
  have hL : 0 < L := by simp [L,volume]; positivity
  let r := δ/L
  have hr : 0 < r := div_pos hd hL
  obtain ⟨t,v,_,b⟩ := ((Metric.tendsto_nhds.mp (vol_limit hc) δ hd).and (rate_choice hc hr)).exists
  rw [Real.dist_eq,abs_lt] at v
  obtain ⟨ε,hε,hh⟩ := U.robust_all hc he.ne' r hr (z/4) hz'
  have hh' : Usually c (z/4) (fun n s => robust c r ε n (U.net s)) := hh
  have f := Usually.and hc.le (Usually.and hc.le hK hh')
    (Usually.and hc.le (mixed_law hc hz' hd t) (root_law hc.le hz' hr (2*t+1+1)))
  rw [show z/4+z/4+(z/4+z/4)=z by ring] at f
  refine Usually.imp hc.le f ?_
  rintro n hn s ⟨⟨dirty,rob⟩,mixed_count,root_count⟩
  obtain ⟨T,low,_,st⟩ := rob ∅ (by simp; positivity)
  rw [show outside (U.net s) ∅ ∅ = U.net s by funext i j; simp [outside]] at st
  have tr := trim (U.rev_net s) st t K
  have sub : T ⊆ active (root (2*t+1+1)) (U.net s) :=
    fun i h => mem_active.mpr (stable_active (U.rev_net s) st h t)
  have tt := Nat.cast_le (α := ℝ) |>.mpr tr
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (card_le_card sub)] at tt
  have gap : ((active (root (2*t+1+1)) (U.net s)).card:ℝ) - T.card ≤ 3*r*n := by
    linarith [(abs_le.mp root_count).2,mul_le_mul_of_nonneg_right (abs_le.mp b).2 hn.le]
  have cost := mul_le_mul_of_nonneg_right gap hL.le
  rw [show 3*r*n*L = 3*δ*n by unfold r; field_simp] at cost
  change _ * L ≤ _ at cost
  dsimp only [L] at cost

  have up := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (live_mixed s t))
  have lo := mul_lt_mul_of_pos_right v.1 hn
  have hi := mul_lt_mul_of_pos_right v.2 hn
  have eq : η = 8 * δ := by unfold δ; ring
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hn,div_lt_iff₀ hn]
  constructor <;> linarith [(abs_le.mp mixed_count).1,(abs_le.mp mixed_count).2,
    congrArg (· * (n:ℝ)) eq,mul_pos hd hn]

theorem limit_formula (hc : 0 < c) :
    limit c = (beta c - alpha c) * (1 - c * alpha c) := by
  have eq : beta c * g c (beta c - alpha c) = alpha c := by
    change Real.exp (-c*alpha c) * Real.exp (-c*(beta c-alpha c)) = alpha c
    rw [← Real.exp_add, show -c*alpha c + -c*(beta c-alpha c) = -c*beta c by ring]
    exact g_beta hc
  change beta c * (1 - (1 + c * (beta c - alpha c)) * g c (beta c - alpha c)) = _
  rw [mul_sub, mul_one, mul_left_comm (beta c), eq]
  ring
end
end PSize

namespace KarpSipser
open KS KSRandom KSAttachment KSScalar KSAssembly Filter Topology
/-- For every fixed c > e the order of the live Karp–Sipser core,
divided by n, converges in probability to the same positive constant
simultaneously for every completed ordinary peeling order. -/
theorem core_order_limit (c : ℝ) (he : Real.exp 1 < c) :
    let ρ := (beta c - alpha c) * (1 - c * alpha c)
    0 < ρ ∧ ∀ η > (0:ℝ),
      Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          |((live H).card:ℝ)/n - ρ| < η)) atTop (𝓝 1) := by
  have hc := (Real.exp_pos _).trans he
  dsimp only
  rw [← PSize.limit_formula hc]
  refine ⟨PSize.limit_pos he,?_⟩
  intro η hη
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [valid hc.le,PSize.core_fraction he hη _ (half_pos hε)] with n hn hl
  let A (s : Board n) := |((live (core (U.net s))).card:ℝ)/n - PSize.limit c| < η
  have iff (s : Board n) : (∀ H k, KSDouble.Peels (U.net s) H k → KSDouble.Terminal H →
        |((live H).card:ℝ)/n - PSize.limit c| < η) ↔ A s := by
    have eq (H k) (p : KSDouble.Peels (U.net s) H k) (t : KSDouble.Terminal H) :
        H = core (U.net s) := (canonical (KSDouble.peels_double (U.sym s) (U.irr s) p)
          ((KSDouble.terminal_iff (KSDouble.peels_sym (U.sym s) p)).mp t)).1
    constructor
    · intro a
      obtain ⟨H,k,p,t⟩ := KSDouble.terminal_exists (U.sym s) (U.irr s)
      simpa only [eq H k p t] using a H k p t
    · intro a H k p t
      rw [eq H k p t]
      exact a
  rw [U.probability_eq]
  simp_rw [iff]
  change mass (c/n) (fun s => ¬ A s) ≤ ε/2 at hl
  rw [mass_compl] at hl
  have up : mass (c/n) A ≤ 1 := by
    rw [← avg_ind]
    exact (avg_mono hn.2.1 hn.2.2.le (g := fun _ => 1)
      (fun s => (ind_bounds _).2)).trans (avg_const _ _).le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms core_order_limit
end KarpSipser
