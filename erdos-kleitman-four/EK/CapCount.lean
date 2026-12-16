module

public import EK.CapScalar
public import EK.CapTriple
public import EK.CountingMoments
public import EK.Size

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.Cap
open Counting EK.Finite

variable {k : ℕ} {F : Family k}

/-- The size inequality after bounding the density at rank k-2 by h b. -/
def Budget (F : Family k) (h : ℚ) : Prop :=
  (A k : ℝ) + (alpha k : ℝ) * (Cstar k : ℝ) +
    (beta k h : ℝ) * density (univ \ F) (k+1) +
    (xi k : ℝ) * density (univ \ F) (k+2) ≤
  density F k + (alpha k : ℝ) * density F (k-1)

theorem budget (hk : 4 ≤ k) (hu : Up F) (big : target k ≤ F.card)
    {h : ℚ} (hh : 0 ≤ h) (hd : density F (k-2) ≤ (h:ℝ) * density (univ \ F) (k+1)) :
    Budget F h := by
  have l : (∑ j ∈ range (k-1), ((F.filter (fun A => A.card = j)).card : ℝ)) ≤
      (h:ℝ) * density (univ \ F) (k+1) * (((k:ℝ)-1)/(2*k+4) * Size.w k (k-1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Size.tail (by omega : 3 ≤ k))
      (mul_nonneg (by exact_mod_cast hh) (density_nonneg _ _)))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← density_mul F (by omega : i ≤ 4*k+1)]
    exact mul_le_mul_of_nonneg_right ((density_mono hu (by omega : i ≤ k-2) (by omega)).trans
      hd) (Size.pos (by omega)).le
  have s := Size.budget (by omega : 3 ≤ k) big
  rw [Size.prev (by omega), Size.next₂, Size.next] at s
  rw [Size.prev (by omega)] at l
  unfold Budget A Cstar beta xi alpha n
  push_cast
  apply (mul_le_mul_iff_left₀ (Size.pos (show k ≤ 4*k+1 by omega))).mp
  linear_combination s + l

theorem count (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F) :
    let a := density F k
    let b := density (univ \ F) (k+1)
    let c := density F (k-1)
    let D := density (univ \ F) (k+2)
    let t := three (tri F)
    0 ≤ t ∧ t ≤ b ∧ a ≤ 1/2+t ∧ a+c ≤ 1/2+2*b-t+6*D := by
  simp only [density_avg]
  obtain ⟨p,hp,q,r,s⟩ := moments (by omega) hf hu
  obtain ⟨ht,hb,he⟩ := errors (by omega) hf hu
  exact ⟨ht,hb,by linarith,by linarith⟩

/-- Either charge the third successes to the missing (k+2)-sets, or
count them directly. The better of the two bounds absorbs the triple term. -/
theorem count_five (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F) :
    density F k + density F (k-1) ≤
      1/2 + 2*density (univ \ F) (k+1) + 5*density (univ \ F) (k+2) := by
  simp only [density_avg]
  obtain ⟨p,hp,q,r,s⟩ := moments (by omega) hf hu
  obtain ⟨ht,hb,he⟩ := errors (by omega) hf hu
  have hc := charge_bound (by omega) hf
  have ht' := pair_bound_tri (by omega) hf hu
  linarith

private theorem scalar {a b c D t A C α β ξ : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ D) (hfive : a+c ≤ 1/2+2*b+5*D) (htb : t ≤ b)
    (ha : a ≤ 1/2+t) (hc : a+c ≤ 1/2+2*b-t+6*D)
    (hi : A+α*C+β*b+ξ*D ≤ a+α*c)
    (hα : 0 ≤ α) (hα' : 2*α ≤ 1) (hβ : 2 < β) (hξ : 6*α < ξ) (h5 : 5 ≤ ξ) :
    b ≤ (1/2-A-α*C)/(β-1) ∧ c ≤ (1/2-A-α*C)/(1-α) := by
  have d := mul_le_mul_of_nonneg_right hξ.le hd
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith only [hi,d,mul_le_mul_of_nonneg_left hc hα,
      mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-α),
      mul_le_mul_of_nonneg_left htb (by linarith : 0 ≤ 1-2*α)]
  · rw [le_div_iff₀ (by linarith)]
    linarith only [hi,hfive,mul_le_mul_of_nonneg_right hβ.le hb,
      mul_le_mul_of_nonneg_right h5 hd]

private theorem five (x : ℚ) (hx : 4 ≤ x) : 5 ≤ xi x := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  unfold xi
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem exact_bounds (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F)
    {h : ℚ} (hβ : 2 < beta k h) (hi : Budget F h) :
    density (univ \ F) (k+1) ≤ (cap k h : ℝ) ∧
    density F (k-1) ≤ ((gap k/(1-alpha k) : ℚ) : ℝ) := by
  obtain ⟨ht,htb,ha,hc⟩ := count hk hf hu
  have hα : 0 ≤ (alpha k : ℝ) := by unfold alpha; push_cast; positivity
  have hα' : 2*(alpha k : ℝ) ≤ 1 := by unfold alpha; push_cast; field_simp; linarith
  have h5 := five k (by exact_mod_cast hk)
  obtain ⟨b,c⟩ := scalar (density_nonneg _ _) (density_nonneg _ _) (count_five hk hf hu) htb ha hc hi hα hα'
    (by exact_mod_cast hβ) (by exact_mod_cast (cap_checks hk).2.1) (by exact_mod_cast h5)
  constructor
  · unfold cap gap
    push_cast
    exact b
  · unfold gap
    push_cast
    exact c

theorem bounds (hk : 4 ≤ k) (hf : NoFour F) (hu : Up F)
    {h : ℚ} (hβ : 2 < beta k h) (hi : Budget F h) :
    density (univ \ F) (k+1) ≤ (cap k h : ℝ) ∧
    density F (k-1) < ((k:ℝ)-1)/(4*k+1) := by
  obtain ⟨b,c⟩ := exact_bounds hk hf hu hβ hi
  have y := Rat.cast_lt (K:=ℝ) |>.mpr (cap_checks hk).2.2.1
  refine ⟨b,c.trans_lt ?_⟩
  unfold n at y
  simpa using y

end EK.Cap
