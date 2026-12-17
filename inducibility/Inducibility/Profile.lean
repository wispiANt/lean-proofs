module

public import Inducibility.Bridge
public import Inducibility.Exchange

@[expose] public section
noncomputable section
namespace Inducibility
open Finset Filter Topology
open scoped Classical
variable {n t : ℕ} {x y : ℝ}

theorem two_density (G : SimpleGraph (Fin n)) : density 2 G = 1 - edges G := by
  have h : ((univ.powersetCard 2).filter fun s => (missing G s).card = 1) =
      missing G univ := by
    unfold missing
    apply filter_congr
    intro s hs
    have he : s.powersetCard 2 = {s} := (mem_powersetCard.mp hs).2 ▸ powersetCard_self s
    rw [he,filter_singleton]
    split <;> simp_all
  rw [density,h,edges,sub_sub_cancel]

def rate (t : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  if h : 0 < n then (host G h).S t else 0

theorem rate_iff {N : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => rate t (G i)) atTop (𝓝 y) ↔
    Tendsto (fun i => density t (G i)) atTop (𝓝 y) := by
  have hd : Tendsto (fun i => distinctMass t (N i)) atTop (𝓝 1) :=
    (distinct_limit t).comp hN
  have hz := (tendsto_const_nhds (x := (1:ℝ))).sub hd
  rw [sub_self] at hz
  have he : ∀ᶠ i in atTop, density t (G i) * distinctMass t (N i) ≤ rate t (G i) ∧
      rate t (G i) ≤ density t (G i) * distinctMass t (N i) + (1 - distinctMass t (N i)) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
    rw [rate,dite_eq_left hi]
    exact host_bounds _ _ _
  constructor
  · intro hy
    have hl := hy.sub hz
    rw [sub_zero] at hl
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hy
      (he.mono fun i hi => sub_le_iff_le_add.mpr hi.2) (he.mono fun i hi => hi.1)
    have hh := h.div hd one_ne_zero
    rw [div_one] at hh
    exact hh.congr' ((hd.eventually_ne one_ne_zero).mono fun i hi =>
      mul_div_cancel_right₀ _ hi)
  · intro hy
    have hl := hy.mul hd
    rw [mul_one] at hl
    have hu := hl.add hz
    rw [add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (he.mono fun i hi => hi.1)
      (he.mono fun i hi => hi.2)

theorem rate_two (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    rate 2 G = (host G hn).p := by
  rw [rate,dite_eq_left hn,Model.S,Model.H_two]

def Slope (t : ℕ) (q : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] (M : Model α), 0 < M.p → |1/M.p-q| < 1/4 →
    M.S t ≤ F t (1/q) - |M.p-1/q|

theorem upper {q : ℝ} (hs : Slope t q) (hx : 0 < 1-x) (hn : |1/(1-x)-q| < 1/4)
    (hf : 0 ≤ F t (1/q) - |1-x-1/q|) :
    profile t x ≤ F t (1/q) - |1-x-1/q| := by
  refine Real.sSup_le ?_ hf
  rintro y ⟨N,G,hN,hx',hy⟩
  have hp : Tendsto (fun i => rate 2 (G i)) atTop (𝓝 (1-x)) := by
    apply (rate_iff G hN).mpr
    simp_rw [two_density]
    exact tendsto_const_nhds.sub hx'
  have hn' := (((tendsto_const_nhds (x := (1:ℝ))).div hp hx.ne').sub_const q).abs
  apply le_of_tendsto_of_tendsto ((rate_iff G hN).mpr hy)
    (tendsto_const_nhds.sub (hp.sub_const (1/q)).abs)
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hp.eventually (lt_mem_nhds hx),
    hn'.eventually (gt_mem_nhds hn)] with i hi h1 h2
  change 0 < rate 2 (G i) at h1
  change |1 / rate 2 (G i) - q| < 1/4 at h2
  simp only [rate_two (G i) hi] at h1 h2 ⊢
  simpa only [rate,dite_eq_left hi] using hs (host (G i) hi) h1 h2

theorem profile_ge (h : feasible t x y) : y ≤ profile t x := by
  refine le_csSup ⟨1,?_⟩ h
  rintro z ⟨N,G,hN,_,hz⟩
  apply le_of_tendsto hz
  filter_upwards [hN.eventually (eventually_ge_atTop t)] with i hi
  rw [density, div_le_iff₀ (by exact_mod_cast Nat.choose_pos hi), one_mul]
  exact_mod_cast (show _ ≤ (N i).choose t from by
    simpa using card_filter_le ((univ : Finset (Fin (N i))).powersetCard t)
      (fun s => (missing (G i) s).card = 1))

end Inducibility
