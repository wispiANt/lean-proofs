module

public import Joined.CompleteShortTargets
public import Joined.ShiftedTailAssembly
public import Joined.ShiftedTransition

@[expose] public section

open Finset Filter Window WindowRanks
open scoped Topology

namespace WindowCases

private theorem moved_short_capacity {c₁ : ℝ} {a : Parameters} (K moved : ℕ)
    (hc₁ : 0 < c₁) (hK : K ≤ a.d) (hg₀ : 0 < a.d-K)
    (hg : c₁ * (K : ℝ) ≤ (a.d-K : ℕ))
    (ha : a.Valid) (hu : 0 ≤ a.u)
    (hθ : a.θ ≤ 1/(8*(1+1/c₁))) (hmoved : 2000*moved ≤ a.r) (s : ℕ) :
    (4 : ℤ)*((a.t : ℤ)+a.u+moved) ≤ (a.r : ℤ)*((a.d-K : ℕ)+s) := by
  let g := a.d-K
  let A : ℝ := 1+1/c₁
  have hA : 0 < A := by unfold A; positivity
  have haN₀ : 0 < a.N₀ := by
    unfold Parameters.N₀
    have H := ha.2.2
    omega
  have haN : (0 : ℝ) < a.N₀ := by exact_mod_cast haN₀
  have haP : (a.n : ℝ) ≤ (a.r : ℝ)*a.d := by
    have hUI : (a.n : ℤ) ≤ (a.r : ℤ)*a.d := by unfold Parameters.u at hu; omega
    exact_mod_cast hUI
  have hN₁ : (a.N₀ : ℝ) ≤ (a.r : ℝ)*a.d := by
    have hh : a.N₀ ≤ a.n := Nat.sub_le ..
    exact (Nat.cast_le.mpr hh).trans haP
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg₀
  have hKg : (K : ℝ) ≤ (g : ℝ)/c₁ := (le_div_iff₀ hc₁).mpr (by simpa [g,mul_comm] using hg)
  have hsum : (K : ℝ) + (g : ℝ) = a.d := by
    exact_mod_cast (show K + g = a.d from Nat.add_sub_of_le hK)
  have hD : (a.d : ℝ) ≤ A*g := by
    unfold A
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith only [hKg,hsum]
  have hθ' : ((a.t : ℝ) + a.u) ≤ (1/(8*A)) * a.N₀ := by
    change ((a.t : ℝ) + a.u) / a.N₀ ≤ 1/(8*A) at hθ
    exact (div_le_iff₀ haN).mp hθ
  have hdim : (a.N₀ : ℝ) ≤ A*((a.r : ℝ)*g) := by
    have h := (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) a.r))
    exact hN₁.trans (h.trans_eq (by ring))
  have hsmall : ((a.t : ℝ) + a.u) ≤ (a.r : ℝ)*g / 8 := by
    have hh := hθ'.trans (mul_le_mul_of_nonneg_left hdim (by positivity))
    have he : (1/(8*A))*(A*((a.r : ℝ)*g)) = (a.r : ℝ)*g/8 := by field_simp <;> ring
    rwa [he] at hh
  have hm : (2000 : ℝ)*moved ≤ a.r := by exact_mod_cast hmoved
  have hg₁ : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g from hg₀)
  have hrg : (a.r : ℝ) ≤ (a.r : ℝ)*g := by
    simpa using mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg (α := ℝ) a.r)
  have hgs : (a.r : ℝ)*g ≤ (a.r : ℝ)*((g : ℝ)+s) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact_mod_cast (show (4 : ℝ)*((a.t : ℝ)+(a.u : ℝ)+moved) ≤ (a.r : ℝ)*((g : ℝ)+s) by
    nlinarith only [hsmall,hm,hrg,hgs,Nat.cast_nonneg (α := ℝ) a.r])

/-- The pointwise short-target upper tail of §22.3(1), with the pure
transition width even after moving the cut. -/
def Stmt_22_3a_at (c₁ δ₀ : ℝ) : Prop :=
  ∃ C c : ℝ, Nat.cast (R := ℝ) 4000 ≤ C ∧ 0 < c ∧
    ∀ (s : Sequence) (K b : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
      let v i := shiftedSplit (s.params i) (K i) (b i)
      let w := ShortWidth s δ₀ K
      ∀ᶠ i in atTop, ∀ j : ℕ, b i < j → C * w i ≤ j →
        (v i).p (s.family i) j ≤
          Real.exp (-(c * min ((j : ℝ) / w i) (s.params i).r))

/-- §22.3(1) at every small threshold. -/
theorem rank_tail_pointwise_below (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₁ : ℝ, δ₁ ∈ Set.Ioo 0 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → Stmt_22_3a_at c₁ δ := by
  obtain ⟨τ,hτ,hτ₁,hfinish⟩ := complete_short_targets
  obtain ⟨R₀,C,hR₀,hC,hdraw⟩ := short_rank_target_experiment
  obtain ⟨R,hR⟩ := exists_nat_gt (max (R₀ : ℝ) (10000*C))
  let C₀ := max 4000 (16*R)
  let c := min (Real.log R / (60000*C)) (τ^2 / 48000)
  have hR₀' : R₀ ≤ R := by exact_mod_cast (le_max_left _ _).trans hR.le
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hBudget : C*((1:ℝ)/(4*R) + 3*c / Real.log R) ≤ 1/10000 := by
    have h₁ : C*((1:ℝ)/(4*R)) ≤ 1/20000 := by
      rw [mul_one_div]
      apply (div_le_iff₀ (by positivity)).mpr
      have hh := (le_max_right (R₀ : ℝ) (10000*C)).trans hR.le
      linarith only [hh,hC]
    have h₂ : C*(3*c / Real.log R) ≤ 1/20000 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hRlog).mpr
      have h := (le_div_iff₀ (by positivity : (0:ℝ) < 60000*C)).mp
        (show c ≤ Real.log R/(60000*C) from min_le_left _ _)
      linarith only [h]
    linarith only [h₁,h₂,mul_add C ((1:ℝ)/(4*R)) (3*c / Real.log R)]
  have hroot : 2*Real.sqrt (120*c) ≤ τ/10 := by
    have he : 120*c ≤ (τ/20)^2 := by
      have hh : c ≤ τ^2/48000 := min_le_right _ _
      linarith only [hh]
    have he' := Real.sqrt_le_sqrt he
    rw [Real.sqrt_sq (by positivity : (0:ℝ) ≤ τ/20)] at he'
    linarith only [he']
  refine ⟨τ/20,⟨by positivity,by linarith only [hτ₁]⟩,fun δ hδ₀ hδτ => ?_⟩
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨hδ₀,by linarith only [hτ₁,hδτ]⟩
  refine ⟨(C₀ : ℝ),c,by exact_mod_cast (show 4000 ≤ C₀ from le_max_left _ _),hc,?_⟩
  intro s K B h hB
  have hBound := boundary_of_tail_setting s K h
  have hA := h.2.2.2.2.1
  have hshort := short_width_scale_small h.1 h.2.2.1 hc₁ hδ.1 hA rank_ratios h.2.2.2.1
  have hscale := (short_width_scales h.1 h.2.2.1 hc₁ hA rank_ratios).2
  have hgLow := hA.2.1
  have hr := hBound.2.1
  have hθ := hBound.2.2.1
  let η : ℝ := 1/(8*(1+1/c₁))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max ((4*(R : ℝ))^2) ((1/c₁)^2))
  filter_upwards [hBound.1, shifted_rank_populations c₁ hc₁ s K B hBound hB,
    (tendsto_atTop.mp hr) (max 4000 (8*R)),
    (tendsto_atTop.mp hA.1) Q, (tendsto_order.mp hshort).2 1 (by norm_num), hscale,
    hB (1/2000) (by norm_num), (tendsto_order.mp hθ).2 η hη, hgLow,
    shifted_transition_rejection c₁ δ (τ/20) hc₁ hδ (by positivity) s K B h hB] with
      i H Pop HR HQ HS HH HB Hθ HG HRej
  let a := s.params i
  let p := Split.pure a (K i)
  let v := shiftedSplit a (K i) (B i)
  let w := p.transition (s.family i) δ
  have hP2 : p.P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hP₀ : 0 ≤ p.P := Real.sqrt_nonneg _
  have hQr : (Q : ℝ) ≤ K i := by exact_mod_cast HQ
  have hP₁ : 4*(R : ℝ) ≤ p.P := by
    have hb := (le_max_left ((4*(R : ℝ))^2) ((1/c₁)^2)).trans (hQ.le.trans hQr)
    exact (sq_le_sq₀ (by positivity) hP₀).mp (hP2 ▸ hb)
  have hP₂ : 1/c₁ ≤ p.P := by
    have hb := (le_max_right ((4*(R : ℝ))^2) ((1/c₁)^2)).trans (hQ.le.trans hQr)
    exact (sq_le_sq₀ (by positivity) hP₀).mp (hP2 ▸ hb)
  have hP : 0 < p.P := (by positivity : (0:ℝ) < 4*R).trans_le hP₁
  have hPH : 1 / p.P ≤ p.H := by unfold Split.H; linarith only [HH.2.2.le]
  have hwP : (w : ℝ) ≤ p.P := by
    apply (div_le_one hP).mp
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hPH (Nat.cast_nonneg _)).trans HS.le
  have hwK : 4*R*w ≤ K i := by
    have h := mul_le_mul hP₁ hwP (Nat.cast_nonneg (α := ℝ) w) hP₀
    have he : (4:ℝ)*R*w ≤ K i := by nlinarith only [h,hP2]
    exact_mod_cast he
  have hwg : w ≤ v.g := by
    have h := mul_le_mul_of_nonneg_left hP₂ hP₀
    have hv : p.P ≤ c₁*K i := by
      have hh := mul_le_mul_of_nonneg_left h hc₁.le
      have he : c₁*(p.P*(1/c₁)) = p.P := by field_simp
      rw [he] at hh
      nlinarith only [hh, congrArg (fun t : ℝ => c₁*t) hP2]
    exact_mod_cast hwP.trans (hv.trans HG)
  have hw₁ : 1 ≤ w := (transition_spec p (s.family i) hδ.1.le).1
  have hKpos : 0 < K i := by exact_mod_cast (Real.sqrt_pos.1 hP)
  have hwK₂ : 2*w ≤ K i := by
    have hh := Nat.mul_le_mul_right w (show 2 ≤ 4*R by omega)
    exact hh.trans hwK
  have hwKlt : w < K i := by omega
  have hRoom : a.d + v.m ≤ a.n := Pop.2.1
  have hm : v.m ≤ a.n := (Nat.le_add_left _ _).trans hRoom
  have hLower : a.r * K i ≤ v.m := by change a.r*K i ≤ width a (K i)+B i; unfold width; omega
  have hUpper : v.m ≤ 2*a.r*K i := by exact_mod_cast Pop.2.2.2.2.1
  have hOutside : a.r*v.g ≤ 2*v.N := by exact_mod_cast Pop.2.2.2.2.2
  have hMove : 2000*B i ≤ a.r := by
    have hh : (B i : ℝ) ≤ (1/2000)*(a.r : ℝ) := by
      simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HB
    exact_mod_cast (show (2000:ℝ)*B i ≤ a.r by linarith only [hh])
  have hCap := moved_short_capacity (K := K i) (moved := B i) hc₁ Pop.2.2.1
    (show 0 < a.d-K i from Nat.zero_lt_of_lt (hw₁.trans hwg)) HG H.1 H.2.2.1 Hθ.le hMove w
  intro j hBJ hj
  by_contra! hbad
  have HJ : C₀*w ≤ j := by
    change (C₀ : ℝ)*(w : ℝ) ≤ j at hj
    exact_mod_cast hj
  have hMissing : v.reject (s.family i) w + 2*Real.sqrt (120*c) ≤ τ/5 := by
    linarith only [HRej,hroot,hδτ]
  obtain ⟨X,Y,hXY,hdis,hlost,hmiss⟩ :=
    hdraw a v (s.family i) w j C₀ R c (τ/5) ((le_max_left _ _).trans HR)
      ((le_max_right _ _).trans HR) (le_max_left _ _) (le_max_right _ _) HJ hR₀'
      hw₁ hwK hwg Pop.2.1 Pop.2.2.1 hLower hOutside H.2.2.2.2.1 H.2.2.2.2.2.1
      hc (by positivity) hBudget hMissing hbad
  let h := shortTargetCount a.r w j
  let j' := shortTargetOffset a.r w h
  have hJ₀ : 4000*w ≤ j := (Nat.mul_le_mul_right w (le_max_left _ _)).trans HJ
  obtain ⟨_,hCount,hJ',hz₁,hz₂,_⟩ := upper_tail_target_numbers a.r w j
    ((le_max_left _ _).trans HR) hw₁ hJ₀
  have hpos : 0 < v.p (s.family i) j := (Real.exp_pos _).trans hbad
  have hn : (v.rank (j : ℤ)).Nonempty := by
    by_contra H
    rw [Split.p,not_nonempty_iff_eq_empty.mp H] at hpos
    simp at hpos
  have hR := rank_bounds hm Pop.2.2.1 hn
  have hjg : j ≤ v.g := by omega
  exact hfinish a (K i) (B i) h j' w (s.family i) hm
    ((le_max_left _ _).trans HR) H.2.1 H.2.2.1 Pop.2.2.1 hCount hMove hCap hw₁ hwKlt hwK₂
    (hJ'.trans hjg) hUpper hz₁ hz₂ H.2.2.2.2.1 H.2.2.2.2.2.1 X Y hXY hdis hlost
    (hmiss.trans (by linarith only []))

/-- Lemma 22.4 at every small threshold. -/
theorem rank_polynomial_tail_below (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₁ : ℝ, δ₁ ∈ Set.Ioo 0 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → Stmt_22_4 c₁ δ := by
  obtain ⟨δ₁,hδ₁,h⟩ := rank_tail_pointwise_below c₁ hc₁
  refine ⟨δ₁,hδ₁,fun δ hδ₀ hδ => ?_⟩
  obtain ⟨C,c,hC,hc,h⟩ := h δ hδ₀ hδ
  have hC₀ : 0 < C := (by norm_num : (0 : ℝ) < 4000).trans_le hC
  refine polynomial_tail_of_pointwise c₁ δ C c hc₁ hδ₀ hC₀ hc ?_
  intro s K H
  have hz : LittleO (fun _i => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro u hu
    exact Eventually.of_forall (fun i => by simp [mul_nonneg hu.le])
  filter_upwards [h s K (fun _ => 0) H hz] with i HI
  intro j hj
  have hw := shortWidth_pos s hδ₀.le K i
  have hj' : 0 < j := by
    have h := (mul_pos hC₀ (zero_lt_one.trans_le hw)).trans_le hj
    exact_mod_cast h
  exact HI j hj' hj

end WindowCases
