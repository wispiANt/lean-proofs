module
public import EvenHulls.TriangleApprox

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle.Approx
open Real Finset

def wave (m k : ℕ) := sin (k*alpha m)
def foldWave (m k : ℕ) := wave m (min k (2*m-k))

lemma wave_symm {m k : ℕ} (hm : 0 < m) (hk : k ≤ 2*m) :
    foldWave m k = sin (k*alpha m) := by
  unfold foldWave wave
  rcases min_choice k (2*m-k) with h | h
  · rw [h]
  rw [h,Nat.cast_sub hk,Nat.cast_mul,Nat.cast_ofNat,sub_mul,
    show 2*(m:ℝ)*alpha m = π by unfold alpha;field_simp, sin_pi_sub]

lemma wave_zero (m : ℕ) : wave m 0 = 0 := by simp [wave]
lemma wave_self {m : ℕ} (hm : 0 < m) : wave m m = 1 := by
  unfold wave
  rw [show (m:ℝ)*alpha m = π/2 by unfold alpha;field_simp, sin_pi_div_two]

lemma wave_cos {m : ℕ} (hm : 0 < m) : wave m (m-1) = cos (alpha m) := by
  unfold wave
  rw [Nat.cast_sub hm,Nat.cast_one,sub_mul,one_mul,
    show (m:ℝ)*alpha m = π/2 by unfold alpha;field_simp, sin_pi_div_two_sub]

lemma wave_gap {m : ℕ} (i j : Fin m) :
    |sin (angle j-angle i)| = foldWave m (2*(j.val-i.val+(i.val-j.val))) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hh : 2*(j.val-i.val+(i.val-j.val)) ≤ 2*m := by omega
  rw [wave_symm hm hh]
  have h : 0 ≤ sin ((↑(2*(j.val-i.val+(i.val-j.val))):ℝ)*alpha m) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by unfold alpha;positivity)
    have hk : (↑(2*(j.val-i.val+(i.val-j.val))):ℝ) ≤ 2*m := by exact_mod_cast hh
    unfold alpha
    field_simp
    linarith
  rw [← abs_of_nonneg h]
  unfold angle
  rcases le_total i.val j.val with h₁ | h₁
  · rw [Nat.sub_eq_zero_of_le h₁,add_zero,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_ofNat]
    congr 2
    ring
  rw [Nat.sub_eq_zero_of_le h₁,zero_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_ofNat,
    ← neg_sub ((2*(i.val:ℝ)+1)*alpha m), sin_neg, abs_neg]
  congr 2
  ring

lemma interval_radius {m : ℕ} {l u L U : ℝ} (hm : 0 < m)
    (hi : l ≤ wave m (m-1) ∧ wave m (m-1) ≤ u)
    (hl : 0 < l) (hL : 0 ≤ L) (hU : 0 ≤ U) (ha : L*(2*u) ≤ 1) (hb : 1 ≤ U*(2*l)) :
    L ≤ radius m ∧ radius m ≤ U := by
  rw [wave_cos hm] at hi
  unfold radius
  have hp : 0 < 2*cos (alpha m) := by linarith
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left hi.2 hL]
  linarith only [hb,mul_le_mul_of_nonneg_left hi.1 hU]

lemma finite_compare {m s : ℕ} (hm : 4 ≤ m) {L U B : ℝ} (p : Fin s → Fin m)
    (hR : L ≤ radius m ∧ radius m ≤ U) (hB : B ≤ if m%2=1 then L else 1/2)
    (h : 1.73206*((s:ℝ)^2/12 + U*s) ≤ B*s +
      ((∑ i, ∑ j, foldWave m (2*((p j).val-(p i).val+((p i).val-(p j).val))))/4 +
      ∑ i, L*foldWave m (2*(p i).val+1))) : Comparison m s := by
  let c := transport p (fun _ => 1)
  have hs : (∑ i, c i) = s := by simp [c,transport_sum]
  refine ⟨score m c, ⟨c,hs,rfl⟩, ?_⟩
  have hb : B ≤ base m := by
    unfold base
    split <;> rename_i hi <;> simp [hi] at hB
    · exact hB.trans hR.1
    simpa using hB
  have h₁ := mul_le_mul_of_nonneg_right Six.root_bounds.2.le (sq_nonneg (s:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul Six.root_bounds.2.le hR.2 (radius_bounds hm).1 (by norm_num))
    (Nat.cast_nonneg (α := ℝ) s)
  apply le_trans (b := 1.73206*((s:ℝ)^2/12 + U*s)) (by linarith only [h₁,h₂])
  apply h.trans
  change _ ≤ _ + (pairScore c c + projection c)
  refine add_le_add (mul_le_mul_of_nonneg_right hb (by positivity)) (add_le_add ?_ ?_)
  · unfold c
    rw [pair_form,weighted]
    simp_rw [weighted]
    simp only [wave_gap,Nat.cast_one,one_mul,le_refl]
  have he : projection c = ∑ j, (c j:ℝ)*(radius m * sin (angle j)) := by
    simp only [projection, angle, mul_assoc]
  rw [he]
  unfold c
  rw [weighted]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_one,one_mul,wave_symm (by omega) (by omega),Nat.cast_add,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right hR.1 (angle_nonneg _)

end EvenHulls.Triangle.Approx
