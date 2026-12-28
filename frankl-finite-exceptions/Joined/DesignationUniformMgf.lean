module

public import Joined.DesignationCompletion
public import Joined.DesignationRateBound
public import Joined.DesignationUnmarked

@[expose] public section

open LastTools
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem designation_uniform_mgf {α : Type*} [DecidableEq α]
    (M : Finset α) (n k : ℕ) (hm : 0 < M.card) (hd : 2*(n+k) ≤ M.card)
    (w z : α → ℝ) (b R L B : ℝ) (hb : 0 < b) (hR : 0 ≤ R) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hw : ∀ x ∈ M, b ≤ w x) (hz : ∑ x ∈ M, z x = 0)
    (hbound : ∀ x ∈ M, |z x| ≤ L) (s : ℝ) (hs : |s| ≤ R)
    (hv : ((n:ℝ)+k)/M.card*(∑ x ∈ M, z x^2) ≤ B)
    (hy : (n:ℝ)/M.card*Real.sqrt (∑ x ∈ M, z x^2)*Real.sqrt (∑ x ∈ M, (w x-1)^2) ≤ B) :
    let E := Real.exp (R*L)
    let C := 8*E^2/b*(1+R)*R + 2*R^2*E^2
    wmean M w n (fun A => Real.exp (s * ∑ x ∈ A, z x) *
      smean (M \ A) k (fun D => Real.exp (s * ∑ x ∈ D, z x))) ≤ Real.exp (C*B) := by
  intro E C
  have he : 0 < E := Real.exp_pos _
  have he' : Real.exp (|s| *(2*L)) ≤ E^2 := by
    rw [show E^2 = Real.exp (R*(2*L)) by unfold E; rw [sq,← Real.exp_add]; ring_nf]
    gcongr
  have hs' : s^2 ≤ R^2 := by rw [← sq_abs]; gcongr
  have hcost : s^2 * B * Real.exp (|s| *L) ≤ 2*R^2*E^2*B := by
    have hl : Real.exp (|s| *L) ≤ E^2 :=
      le_trans (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (abs_nonneg s) hL])) he'
    calc
      _ ≤ R^2 * B * E^2 := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ R^2*B*E^2 by positivity]
  cases n with
  | zero =>
    refine (designation_unmarked_mgf M k (by omega) w z L s hz hbound).trans
      (Real.exp_le_exp.mpr ?_)
    simp only [Nat.cast_zero,zero_add] at hv
    refine le_trans (b := s^2 * B * Real.exp (|s| *L)) (by gcongr) (hcost.trans ?_)
    unfold C
    rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)
  | succ n =>
    let Z := Real.sqrt (∑ x ∈ M, z x^2)
    let W := Real.sqrt (∑ x ∈ M, (w x-1)^2)
    have hz' : Z^2 = ∑ x ∈ M, z x^2 := Real.sq_sqrt (by positivity)
    obtain ⟨ha,hk,hp⟩ := designation_rate_bound M.card (n+1:ℕ) k Z W b E R B
      (by exact_mod_cast hm) (by positivity) (by positivity) (by exact_mod_cast hd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hb he hR (by rwa [hz']) hy
    let p := (k:ℝ)/((M.card-(n+1):ℕ):ℝ)
    have ep : (M.card:ℝ)-((n+1:ℕ):ℝ) = ((M.card-(n+1):ℕ):ℝ) :=
      (Nat.cast_sub (by omega : n+1 ≤ M.card)).symm
    rw [ep,hz'] at hk
    rw [ep] at hp
    have ht : |(1-p)*s| ≤ R := by
      change p ∈ Set.Icc (0:ℝ) 1 at hp
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hp.2)]
      exact (mul_le_of_le_one_left (abs_nonneg s) (by linarith [hp.1])).trans hs
    rw [Nat.cast_add,Nat.cast_one,show (M.card:ℝ)-(n+1)+1 = M.card-n by ring] at ha
    refine (designation_completed_mgf M n k (by omega) (by omega) w z b R L hb hR hL
      hw hz hbound s hs).trans (Real.exp_le_exp.mpr ?_)
    unfold C
    rw [add_mul]
    apply add_le_add
    · exact (mul_le_mul ha ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [mul_assoc (s^2) p]
      refine le_trans (b := R^2*(2*B)*E^2) ?_ (by exact le_of_eq (by ring))
      exact mul_le_mul (mul_le_mul hs' hk (by unfold p; positivity) (by positivity))
        he' (Real.exp_pos _).le (by positivity)

end Window.Pairs
