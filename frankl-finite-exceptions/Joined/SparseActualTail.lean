module

public import Joined.SparseRelativeCutoff
public import Joined.SparseTailAllowances
public import Joined.SparseTailGeometry
public import Joined.SparseTailScaling

@[expose] public section

/-! The moderate-deviation comparison for the two tails of the actual
hypergeometric count law. -/

open Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

set_option maxHeartbeats 600000 in
/-- In the moderate-deviation range, either tail of the split law
differs from the normal tail by an exponential relative error of
order `(1+a^3)/√h`. The event includes the starting lattice point. -/
theorem split_count_normal_tail :
    ∃ C H η : ℝ, 0 < C ∧ 0 < H ∧ 0 < η ∧ ∀ (l s h k : ℕ) (right : Bool),
      H ≤ Real.sqrt (h : ℝ) → 2*h ≤ l → l ≤ 3*s → 2*s ≤ l → k ≤ h →
      let μ := (h : ℝ)*s/l
      let σ := Real.sqrt (splitMatchedVariance l s h)
      let a := (if right then (k : ℝ)-μ else μ-(k : ℝ))/σ
      let Q := (splitCountLaw l h s).real (if right then Set.Ici k else Set.Iic k)
      let P := (gaussianReal 0 1).real (Set.Ioi a)
      let e := C*(1+a^3)/Real.sqrt (h : ℝ)
      (if right then μ ≤ k else (k : ℝ) ≤ μ) → a ≤ η*Real.sqrt (h : ℝ) →
      Real.exp (-e)*P ≤ Q ∧ Q ≤ Real.exp e*P := by
  obtain ⟨C₀,H₀,hC₀,hH₀,hamp⟩ := split_atom_amplitude
  let c : ℝ := 1/1000000
  let η := c/100
  let Z := Real.sqrt (2*Real.pi)
  let B : ℝ := 1536*4000
  let D := 32/c^2
  let W := 64*Z/c^2
  let H := max H₀ (max (2*C₀) (max 4000 (8*(B+D))))
  let C := 4000+4*B+2*D+W+2*C₀+10*Real.exp (3/2)
  have hc : 0 < c ∧ c ≤ 1/3 := by dsimp [c]; norm_num
  have hη : 0 < η := by dsimp [η]; positivity
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,H,η,hC,hH₀.trans_le (le_max_left _ _),hη,?_⟩
  intro l s h k right hH hhl hs hsl hk μ σ a Q P e hk' ha'
  let u := Real.sqrt (h : ℝ)
  let δ := 1/σ
  let p := splitAtom l s h ⌈μ⌉₊
  let T := c*h/σ
  let ε := 4000/u
  let N := if right then h+1-k else k+1
  let f (j : ℕ) := if right then k+j else k-j
  let S := (range N).filter (fun j : ℕ => |(f j : ℝ)-μ| < c*h)
  have hu₄ : 4000 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  have hu₁ : 1 ≤ u := by linarith
  have hu : 0 < u := by linarith
  have hu₂ : u^2 = h := Real.sq_sqrt (by positivity)
  have hh : 20 ≤ h := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4000) hu₄ 2
    rw [hu₂] at hp
    exact_mod_cast (show (20 : ℝ) ≤ h by linarith)
  obtain ⟨hμ₀,hμ₁,hσ₁,hσ₀,hσ₂⟩ := sparse_cutoff_geometry hh hhl hs hsl
  change 1 ≤ σ at hσ₁
  change u/5 ≤ σ at hσ₀
  change σ ≤ u at hσ₂
  have hσ : 0 < σ := by linarith
  have hδ : 0 < δ := by positivity
  have hδu : δ ≤ 5/u := (div_le_div_iff₀ hσ hu).mpr (by linarith)
  have hT : 0 ≤ T := by positivity
  have hTlo : c*u ≤ T := by
    apply (le_div_iff₀ hσ).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hσ₂ (show 0 ≤ c*u by positivity),
      congrArg (fun t => c*t) hu₂]
  have hTup : T ≤ 5*c*u := by
    apply (div_le_iff₀ hσ).mpr
    calc
      c*(h : ℝ) = (5*c*u)*(u/5) := by rw [← hu₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hσ₀ (by positivity)
  have hε : 0 ≤ ε := by positivity
  have hσq : |p*σ*Z-1| ≤ C₀/u := hamp l s h ((le_max_left _ _).trans hH) hhl hs hsl
  have hup : 2*C₀ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hb : 0 ≤ C₀/u ∧ C₀/u ≤ 1/2 :=
    ⟨by positivity,(div_le_iff₀ hu).mpr (by linarith)⟩
  have hp : 1/2 ≤ p*Z*σ := by nlinarith only [(abs_le.mp hσq).1,hb.2]
  obtain ⟨ha,hcoord,houtside⟩ := split_tail_geometry μ σ c h k hσ hk
    ⟨hμ₀,hμ₁⟩ ⟨hc.1.le,hc.2⟩ right hk'
  change 0 ≤ a at ha
  have haU : a ≤ c*u/4 := by
    change a ≤ (c/100)*u at ha'
    nlinarith [mul_nonneg hc.1.le hu.le]
  obtain ⟨R,hR,hR',hQ⟩ := split_count_tail_decomposition (l := l) (s := s) (h := h) (k := k) (by omega) (by omega) hk c hc.1.le right
  change Q = (∑ j ∈ S, splitAtom l s h (f j))+R at hQ
  rw [← hu₂] at hR'
  let V := p*Real.exp (-(a^2/2))
  obtain ⟨hV,hRest⟩ := split_actual_omission_allowance p Z σ c a u R hu₁ ⟨hσ,hσ₂⟩ hZ hc.1
    ⟨ha,haU⟩ hp ⟨hR,hR'⟩
  change 0 < V at hV
  change R/V ≤ W/u at hRest
  have hm : |(⌈μ⌉₊ : ℕ)-μ| ≤ 1 := by
    have hl := Nat.le_ceil μ
    have hh := Nat.ceil_lt_add_one (show 0 ≤ μ by linarith [hμ₀, Nat.cast_nonneg (α := ℝ) h])
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hchoose (j : ℕ) :
      ∃ E : ℝ, j ∈ S →
        |E| ≤ ε*(1+(a+δ*j)^3) ∧
          splitAtom l s h (f j) = p*Real.exp (-((a+δ*j)^2/2)+E) := by
    by_cases hj : j ∈ S
    · have hcut := (mem_filter.mp hj).2
      have hce : c*(h : ℝ) = h/1000000 := by dsimp [c]; ring
      rw [hce] at hcut
      obtain ⟨E,h₁,_,h₂⟩ := split_profile_cutoff hh hhl hs hsl hm hcut
      change |E| ≤ ε*(1+|((f j : ℝ)-μ)/σ|^3) at h₁
      change splitAtom l s h (f j) = p*Real.exp (-((((f j : ℝ)-μ)/σ)^2/2)+E) at h₂
      rw [abs_div,abs_of_pos hσ,hcoord j (mem_filter.mp hj).1] at h₁
      have hsq : (((f j : ℝ)-μ)/σ)^2 = (a+δ*j)^2 := by
        rw [← sq_abs (((f j : ℝ)-μ)/σ),abs_div,abs_of_pos hσ,hcoord j (mem_filter.mp hj).1]
      rw [hsq] at h₂
      exact ⟨E,fun _ => ⟨h₁,h₂⟩⟩
    · exact ⟨0,fun h => absurd h hj⟩
  choose E hE using hchoose
  have hwidth (j : ℕ) (hj : j ∈ S) : 3*ε*(a+δ*j) ≤ 1/4 := by
    have h₁ := (div_lt_div_iff_of_pos_right hσ).mpr ((mem_filter.mp hj).2)
    rw [hcoord j (mem_filter.mp hj).1] at h₁
    change a+δ*j < T at h₁
    have h₂ := mul_le_mul_of_nonneg_left (h₁.le.trans hTup) (show 0 ≤ 3*ε by positivity)
    refine h₂.trans ?_
    dsimp [ε,c]
    field_simp [hu.ne']
    nlinarith
  let b := 4*Real.exp (-((T^2-a^2)/4))
  have hb' : b ≤ D/u := split_gaussian_omission_allowance u c a T hu₁ hc.1
    ⟨ha,by nlinarith [haU,mul_nonneg hc.1.le hu.le]⟩ hTlo
  have hBterm : 1536*ε*(1+a) = B*(1+a)/u := by dsimp [ε,B]; ring
  have hsmall : 1536*ε*(1+a)+b ≤ 1/2 := by
    have huB : 8*(B+D) ≤ u :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
    have h₁ : (B+D)/u ≤ 1/8 := by
      apply (div_le_iff₀ hu).mpr
      simpa only [show (1/8 : ℝ)*(8*(B+D)) = B+D by ring] using
        mul_le_mul_of_nonneg_left huB (by norm_num : (0:ℝ) ≤ 1/8)
    have h₂ : B*a/u ≤ 1/8 := by
      have h : B*a ≤ B*(η*u) := mul_le_mul_of_nonneg_left ha' hB.le
      have hBη : B*η ≤ 1/8 := by norm_num [B,η,c]
      apply (div_le_iff₀ hu).mpr
      rw [← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right hBη hu.le)
    rw [hBterm]
    have hjoin : B*(1+a)/u + D/u = (B+D)/u + B*a/u := by ring
    exact (add_le_add le_rfl hb').trans (by rw [hjoin]; linarith)
  let G := ∑' j : ℕ, Real.exp (-(((a+δ*j)^2-a^2)/2))
  let J := ∑ j ∈ S, Real.exp (-(((a+δ*j)^2-a^2)/2)+E j)
  have hpJ : Q = V*(J+R/V) := by
    rw [hQ,mul_add,mul_div_cancel₀ _ hV.ne']
    congr 1
    rw [show V*J = ∑ j ∈ S, V * Real.exp (-(((a+δ*j)^2-a^2)/2)+E j) by rw [mul_sum]]
    refine sum_congr rfl fun j hj => (hE j hj).2.trans ?_
    dsimp [V]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  obtain ⟨hlo,hhi⟩ := split_relative_core_and_remainder S a δ T ε (R/V) (W/u) ha hδ hT hε
    houtside E (fun j hj => (hE j hj).1) hwidth (div_nonneg hR hV.le) hRest hsmall
  let g := (1+a^3)/u
  let U := (4000+4*B+2*D+W)*g
  have hmono : 1+a ≤ 2*(1+a^3) := by
    rcases le_total a 1 with hh|hh
    · nlinarith [pow_nonneg ha 3]
    · nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg a),
        mul_le_mul_of_nonneg_right hh ha]
  have hg : 0 ≤ g := by positivity
  have hεg : ε*(1+a^3) = 4000*g := by dsimp [ε,g]; ring
  have hBg : 1536*ε*(1+a) ≤ 2*B*g := by
    rw [hBterm,show 2*B*g = (B*(2*(1+a^3)))/u by dsimp [g]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hB.le) hu.le
  have hbase : 1/u ≤ g := by
    apply div_le_div_of_nonneg_right
    · exact le_add_of_nonneg_right (pow_nonneg ha 3)
    · exact hu.le
  have hDg : b ≤ D*g := hb'.trans (by
    simpa only [mul_one, ← mul_div_assoc] using mul_le_mul_of_nonneg_left hbase hD.le)
  have hWg : W/u ≤ W*g := by
    simpa only [mul_one,← mul_div_assoc] using mul_le_mul_of_nonneg_left hbase hW.le
  have hUlo : ε*(1+a^3)+2*(1536*ε*(1+a)+b) ≤ U := by
    rw [hεg]
    have h := add_le_add (show 4000*g ≤ 4000*g from le_rfl) (mul_le_mul_of_nonneg_left (add_le_add hBg hDg) (by norm_num : (0:ℝ) ≤ 2))
    refine h.trans ?_
    change 4000*g+2*(2*B*g+D*g) ≤ (4000+4*B+2*D+W)*g
    nlinarith only [mul_nonneg hW.le hg]
  have hUhi : ε*(1+a^3)+1536*ε*(1+a)+W/u ≤ U := by
    rw [hεg]
    refine (add_le_add (add_le_add le_rfl hBg) hWg).trans ?_
    change 4000*g+2*B*g+W*g ≤ (4000+4*B+2*D+W)*g
    nlinarith only [mul_nonneg hB.le hg,mul_nonneg hD.le hg]
  have hG : 0 ≤ G := tsum_nonneg fun _ => Real.exp_nonneg _
  have hp₀ : 0 ≤ p := by
    have hz := measureReal_nonneg (μ := splitCountLaw l h s) (s := {⌈μ⌉₊})
    rw [split_count_law_atom (by omega)] at hz
    exact hz
  have hnorm : |p*Z/δ-1| ≤ C₀/u := by
    dsimp [δ]
    rw [div_div_eq_mul_div, div_one, mul_right_comm]
    exact hσq
  have hlo' : V*Real.exp (-U)*G ≤ Q := by
    rw [hpJ,mul_assoc V]
    apply mul_le_mul_of_nonneg_left _ hV.le
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hUlo)) hG).trans hlo
  have hhi' : Q ≤ V*Real.exp U*G := by
    rw [hpJ,mul_assoc V]
    apply mul_le_mul_of_nonneg_left _ hV.le
    exact hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hUhi) hG)
  have hscale := split_relative_tail_scaling a δ p Q (C₀/u) U ha hδ hp₀ hb hnorm ⟨hlo',hhi'⟩
  have hex : U+2*(C₀/u)+Real.exp (3/2)*δ*(1+a) ≤ e := by
    have hδe : Real.exp (3/2)*δ*(1+a) ≤ 10*Real.exp (3/2)*g := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδu (Real.exp_nonneg _))
        (show 0 ≤ 1+a by positivity)).trans ?_
      rw [show Real.exp (3/2)*(5/u)*(1+a) = (5*Real.exp (3/2)*(1+a))/u by ring,
        show 10*Real.exp (3/2)*g = (5*Real.exp (3/2)*(2*(1+a^3)))/u by dsimp [g]; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity)) hu.le
    have hCg : C₀/u ≤ C₀*g := by
      simpa only [mul_one,← mul_div_assoc] using mul_le_mul_of_nonneg_left hbase hC₀.le
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCg (by norm_num))) hδe).trans_eq ?_
    dsimp only [U, e, C, g]
    change _ = _ / u
    ring
  have hP : 0 ≤ P := measureReal_nonneg
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hex)) hP).trans hscale.1,
    hscale.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex) hP)⟩

end Diffuse
