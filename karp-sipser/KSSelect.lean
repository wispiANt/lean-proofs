module

public import KSScalar

@[expose] public section

/-! Deterministic passage from finite-depth message and resampling
estimates to the orientation required for the small Hall obstruction. -/
namespace KSScalar
open Filter Topology Set
noncomputable section
variable {c ε η x y u v d a b κ : ℝ}

/-- Choose the two minimum frequencies before choosing neighbourhood
bounds. Strict subcriticality leaves room for both losses. -/
theorem thresholds (hc : 0 < c) (hne : c ≠ Real.exp 1) :
    ∃ a b : ℝ, 0 < a ∧ a < alpha c ∧ 0 < b ∧ b < beta c ∧
      c^2 * Real.exp (-c*(a+b)) < 1 := by
  let F (z : ℝ) := c^2 * Real.exp (-c*((alpha c-z)+(beta c-z)))
  have h0 : F 0 < 1 := by
    have two : Real.exp (-c*beta c) = alpha c := g_beta hc
    simp only [F,sub_zero,mul_add,Real.exp_add,two]
    change c^2*(beta c * alpha c) < 1
    linarith [stable hc hne]
  have cont : Continuous F := by unfold F; fun_prop
  have h1 : ∀ᶠ z : ℝ in 𝓝[>] 0, F z < 1 :=
    (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h0)
  have h2 : ∀ᶠ z : ℝ in 𝓝[>] 0, z < alpha c :=
    (eventually_lt_nhds (alpha_pos hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,ha,hb⟩ := (eventually_mem_nhdsWithin.and (h2.and h1)).exists
  change 0 < z at hz
  exact ⟨alpha c-z,beta c-z,sub_pos.mpr ha,sub_lt_self _ hz,
    sub_pos.mpr (ha.trans_le (alpha_le_beta hc)),sub_lt_self _ hz,hb⟩

def lower (c : ℝ) (t : ℕ) : ℝ :=
  seq c (t+1) - (1 - (1+c*seq c (t+1))*g c (seq c (t+1)))

/-- A branch whose first coordinate is near alpha has few rows outside
the senders, while the second coordinate is large. No convergence rate of
the scalar iteration is required. -/
theorem good_selection (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (ha : a < alpha c) (hb : b < beta c) (hk : 0 < κ) :
    ∃ η > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      ∀ u v d : ℝ, |x-g c y| ≤ η → |y-g c x| ≤ η → |d-score c x y| ≤ η →
      lower c t - η ≤ d → seq c (t+1) - η ≤ u → seq c (t+1) - η ≤ v →
      a ≤ u ∧ a ≤ v ∧ ((b ≤ y ∧ x ≤ u+κ) ∨ (b ≤ x ∧ y ≤ v+κ)) := by
  let ε := min (min (alpha c-a) (beta c-b)) (κ/3)
  have he : 0 < ε := lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by positivity)
  obtain ⟨δ,hd,sel⟩ := selection hc hne he
  let η := min (δ/3) (ε/2)
  have hp : 0 < η := lt_min (by positivity) (by positivity)
  have hδ : η ≤ δ/3 := min_le_left _ _
  have hε : η ≤ ε/2 := min_le_right _ _
  have ea : ε ≤ alpha c-a := (min_le_left _ _).trans (min_le_left _ _)
  have eb : ε ≤ beta c-b := (min_le_left _ _).trans (min_le_right _ _)
  have ek : ε ≤ κ/3 := min_le_right _ _
  have seqEv : ∀ᶠ t : ℕ in atTop, alpha c - η ≤ seq c (t+1) :=
    ((tendsto_seq hc).comp (tendsto_add_atTop_nat 1)).eventually
      (le_mem_nhds (sub_lt_self _ hp))
  have lowEv : ∀ᶠ t : ℕ in atTop, score c (alpha c) (beta c) - η ≤ lower c t :=
    (tendsto_lower hc).eventually (le_mem_nhds (sub_lt_self _ hp))
  obtain ⟨t₀,ht⟩ := eventually_atTop.1 (seqEv.and lowEv)
  refine ⟨η,hp,t₀,?_⟩
  intro t tt x hx y hy u v d ex ey ed low hu hv
  obtain ⟨hs,hl⟩ := ht t tt
  have bound : score c (alpha c) (beta c) - δ ≤ score c x y := by
    linarith only [hδ,hl,low,(abs_le.mp ed).2]
  have le : η ≤ δ := by linarith only [hδ,hd]
  refine ⟨by linarith only [hs,hε,ea,hu],by linarith only [hs,hε,ea,hv],?_⟩
  rcases sel x hx y hy (ex.trans le) (ey.trans le) bound with ⟨r,s⟩ | ⟨r,s⟩
  · exact .inl ⟨by linarith only [(abs_lt.mp s).1,eb],
      by linarith only [(abs_lt.mp r).2,hε,ek,he,hs,hu]⟩
  · exact .inr ⟨by linarith only [(abs_lt.mp r).1,eb],
      by linarith only [(abs_lt.mp s).2,hε,ek,he,hs,hv]⟩

/-- Convert the finite Hall identity d=x-w into the limiting score
estimate. Here w is the fraction of touched columns. -/
theorem deficiency_bound (hc : 0 ≤ c) (hx : x ∈ Icc (0:ℝ) 1)
    {w : ℝ} (hd : d = x-w) (hy : |y-g c x| ≤ ε)
    (hw : |w - (1-(1+c*x)*g c x)| ≤ ε) :
    |d-score c x y| ≤ (2+c)*ε := by
  have hp : 0 ≤ 1+c*x := by have := hx.1; positivity
  have le : 1+c*x ≤ 1+c := by linarith [mul_le_mul_of_nonneg_left hx.2 hc]
  have eq : d-score c x y = -(w - (1-(1+c*x)*g c x)) - (1+c*x)*(y-g c x) := by
    rw [hd]; unfold score; ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg hp]
  exact (add_le_add hw (mul_le_mul le hy (abs_nonneg _) (by positivity))).trans
    (le_of_eq (by ring))

/-- The version used directly with the touched fraction and the
double-hit count. It does not require either to converge individually. -/
theorem touched_selection (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (ha : a < alpha c) (hb : b < beta c) (hk : 0 < κ) :
    ∃ θ > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      ∀ u v w hits : ℝ,
      |x-g c y| ≤ θ → |y-g c x| ≤ θ → |w - (1-(1+c*x)*g c x)| ≤ θ →
      u - hits ≤ x - w →
      hits ≤ 1-(1+c*seq c (t+1))*g c (seq c (t+1)) + θ →
      seq c (t+1) - θ ≤ u → seq c (t+1) - θ ≤ v →
      a ≤ u ∧ a ≤ v ∧ ((b ≤ y ∧ x ≤ u+κ) ∨ (b ≤ x ∧ y ≤ v+κ)) := by
  obtain ⟨η,hη,t₀,h⟩ := good_selection hc hne ha hb hk
  let θ := η/(2+c)
  have hθ : 0 < θ := by unfold θ; positivity
  have eq : (2+c)*θ = η := mul_div_cancel₀ _ (by positivity)
  have small : 2*θ ≤ η := by linarith [mul_pos hc hθ]
  have le : θ ≤ η := by linarith
  refine ⟨θ,hθ,t₀,?_⟩
  intro t ht x hx y hy u v w hits ex ey ew hlow hhigh hu hv
  have ed := (deficiency_bound hc.le hx (d := x-w) rfl ey ew).trans eq.le
  exact h t ht x hx y hy u v (x-w) (ex.trans le) (ey.trans le) ed
    (by unfold lower; linarith only [small,hu,hlow,hhigh])
    (by linarith only [le,hu]) (by linarith only [le,hv])

/-- Two separate depths. Choose a fixed certificate depth once, then
choose the larger depth for the small Hall set after its tolerance is known. -/
theorem coarse_senders (hc : 0 < c) (ha : a < alpha c) :
    ∃ θ > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀, a ≤ seq c (t+1) - θ := by
  have h : a < (a + alpha c)/2 := by linarith
  have ev : ∀ᶠ t : ℕ in atTop, (a + alpha c)/2 ≤ seq c (t+1) :=
    ((tendsto_seq hc).comp (tendsto_add_atTop_nat 1)).eventually
      (le_mem_nhds (by linarith : (a + alpha c)/2 < alpha c))
  obtain ⟨t₀,ht⟩ := eventually_atTop.1 ev
  exact ⟨_,sub_pos.mpr h,t₀,fun t tt => by linarith [ht t tt]⟩

#print axioms thresholds
#print axioms good_selection
#print axioms touched_selection
#print axioms coarse_senders
end
end KSScalar
