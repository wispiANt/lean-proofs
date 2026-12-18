module

public import TokThreshold.Section
public import TokThreshold.Models
public import TokThreshold.Power

@[expose] public section

/-! Exact endpoint values, upper bound, attainment and the strict consequence. -/
open Finset EF
namespace TokThreshold
variable {n t : ℕ} {p : ℝ} {A : Family n}

theorem endpoint (t L : ℕ) (hp : 0 < p) :
    p^(t+1)*(1-(1-p)^L+((t:ℝ)+1)*odds p*p^L) =
    p^(t+1)*(1-(1-p)^L)+((t:ℝ)+1)*(1-p)*p^(t+L) := by
  rw [odds,pow_succ,pow_add]
  field_simp

theorem endpoint_two (t : ℕ) (hp : 0 < p) :
    p^(t+1)*(1-(1-p)^2+((t:ℝ)+1)*odds p*p^2) = fMass t p := by
  rw [odds,fMass,pow_succ p (t+1),pow_succ]
  field_simp
  ring

theorem tight_bound (ht : 1 ≤ t) (hp : 0 < p) (hu : p ≤ 1/2)
    (h : Eligible t A) (up : Increasing A) (hs : Shifted A)
    (ex : ∃ X ∈ A, ∃ Y ∈ A, (X ∩ Y).card = t+1) :
    μ p A ≤ max (rMass n t p) (fMass t p) := by
  obtain ⟨B,inc,pair,lo,le⟩ := raw ht h up hs ex hp hu
  let x := μ p B
  have pp := pow_pos hp (t+1)
  have hm := (div_le_iff₀ pp).mp le
  rw [mul_comm _ (p^(t+1))] at hm
  have hw := odds_ge_one hp hu
  rcases le_total (p^2) x with large|small
  · have hf := reflection n 2 B inc pair p hp hu
    change p^2 ≤ μ p B at large
    rw [min_eq_right large] at hm
    refine hm.trans (le_max_of_le_right ?_)
    rw [← endpoint_two t hp]
    apply mul_le_mul_of_nonneg_left _ pp.le
    have hl := mul_nonneg (show 0 ≤ odds p ^ 2 - odds p by nlinarith)
      (sub_nonneg.mpr large)
    have ho : odds p * p = 1-p := div_mul_cancel₀ _ hp.ne'
    change odds p ^ 2 * μ p B ≤ μ (1-p) B at hf
    linarith only [hf,hl,congrArg (fun z : ℝ => z^2) ho]
  · let a := Real.log (1-p) / Real.log p
    have hq : 0 < 1-p := by linarith
    have lp := Real.log_neg hp (by linarith)
    have ha : 0 < a := div_pos_of_neg_of_neg (Real.log_neg hq (by linarith)) lp
    have ha' : a ≤ 1 := (div_le_iff_of_neg lp).mpr (by
      rw [one_mul]; exact (Real.log_le_log_iff hp hq).mpr (by linarith))
    have he : p^a = 1-p := by
      unfold a
      rw [Real.rpow_def_of_pos hp,mul_div_cancel₀ _ lp.ne,Real.exp_log hq]
    have hn (k : ℕ) : (p^k)^a = (1-p)^k := by
      rw [← Real.rpow_natCast_mul hp.le,mul_comm,Real.rpow_mul_natCast hp.le,he]
    have hc := power_comparison hp hu ha ha' he inc
    change μ p B ≤ p^2 at small
    rw [min_eq_left small] at hm
    have secant' := secant ha ha' (pow_nonneg hp.le _) lo small (((t:ℝ)+1)*odds p)
    rw [hn,hn] at secant'
    have he' := mul_le_mul_of_nonneg_left secant' pp.le
    rw [mul_max_of_nonneg _ _ pp.le,endpoint t _ hp,endpoint_two t hp] at he'
    refine hm.trans (le_trans ?_ he')
    apply mul_le_mul_of_nonneg_left _ pp.le
    linarith

theorem upper (ht : 4 ≤ t) (hn : t+3 ≤ n) (hp : 0 < p) (hb : p ≤ critical t)
    (h : Eligible t A) : μ p A ≤ max (rMass n t p) (fMass t p) := by
  have hu := hb.trans (critical_range ht).2
  obtain ⟨B,tri,ns,up,hs,hm⟩ := reduce (r := 3) (by decide) (by omega) h.1 h.2
  have he : Eligible t B := ⟨tri,ns⟩
  refine (hm p hp (by linarith)).trans ?_
  by_cases ex : ∃ X ∈ B, ∃ Y ∈ B, (X ∩ Y).card = t+1
  · exact tight_bound (by omega) hp hu he up hs ex
  apply le_max_of_le_right
  apply strongPair ht hp hb tri up
  intro X hx Y hy
  have := he.pair X hx Y hy
  have hn' : (X ∩ Y).card ≠ t+1 := fun hh => ex ⟨X,hx,Y,hy,hh⟩
  omega

theorem models : Models := by
  intro n t ht hn p hp _
  exact ⟨eligible_R (by omega) hn,eligible_F (by omega) (by decide) hn,
    weight_R hn p,weight_F hn hp,fun hh => eligible_F (by omega) (by decide) hh⟩

theorem maximum : Maximum := by
  intro n t ht hn p hp hb
  obtain ⟨hr,hf,wr,wf,_⟩ := models n t ht hn p hp hb
  constructor
  · rcases le_total (rMass n t p) (fMass t p) with h|h
    · exact ⟨_,hf,wf.trans (max_eq_right h).symm⟩
    exact ⟨_,hr,wr.trans (max_eq_left h).symm⟩
  · rintro w ⟨A,ha,rfl⟩
    exact upper ht hn hp hb ha

theorem conjectureTwo : ConjectureTwo := by
  intro n t ht hn p hp hb A ha h
  by_contra ns
  have hl := upper ht (by omega : t+3 ≤ n) hp hb (show Eligible t A from ⟨ha,ns⟩)
  rw [weight_R (by omega),weight_F (by omega) hp] at h
  exact h.not_ge (hl.trans (max_le_max le_rfl (le_max_left _ _)))
end TokThreshold
