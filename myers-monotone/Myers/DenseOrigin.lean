module

public import Myers.DenseFactor

@[expose] public section

namespace Myers.K7.Central
open Finset Rect
variable {s h m : ℕ} (H : Central s h m) (o : Bool)

def eta (o : Bool) (s h i : ℕ) : ℚ :=
  if o then (h:ℚ)+1-2*i + 2*i/(s+1:ℚ) else 1

theorem diag_upper {i : ℕ} {x : ℚ} (hx : 0 ≤ x) (hi : Step s h x i) (hm : 2*i ≤ h) :
    Z o s h x x ≤ eta o s h i * (B s i)^2 := by
  have hr : x ≤ B s i := (hi.2.2 i le_rfl (by omega)).le
  have he := mul_self_le_mul_self hx hr
  rw [Z_step o s h hi hi (by omega),eta]
  cases o
  · simpa [sq] using he
  simp only [↓reduceIte]
  calc
    _ ≤ B s i*C s i + ((h+1-i-i : ℕ):ℚ)*B s i*B s i + B s i*C s i := by
      have := Bpos s i
      gcongr
    _ = _ := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,C_eq]
      ring

include H
theorem zcenter : Zc o s h m = eta o s h m * (W s m)^2 := by
  have h₁ := H.lo
  have h₂ := H.hi
  unfold Zc W
  rw [show Z o s h (B s m) (B s m) = _ from central_Z o s h m h₁ h₂]
  cases o
  · simp [eta,B]
  change B s m * (2 * B (s+1) m - (if h=2*m then B s m else 0)) = _
  rw [B_succ_s,eta]
  simp only [↓reduceIte]
  rcases show h=2*m ∨ h=2*m+1 by omega with rfl|rfl
  · rw [ite_eq_left rfl]
    push_cast;field_simp;ring
  · rw [ite_eq_right (by omega)]
    push_cast;field_simp;ring

theorem eta_le {i : ℕ} (him : i ≤ m) :
    eta o s h i * (W s m)^2 ≤ Zc o s h m + 2*z s m i*V o s m := by
  rw [H.zcenter]
  cases o
  · have hz := (z_spec him s).1
    have hv : 0 ≤ V false s m := mul_nonneg (Bpos _ _).le (Bpos _ _).le
    simp only [eta,Bool.false_eq_true,↓reduceIte]
    linarith [mul_nonneg hz hv]
  apply le_of_eq
  change _ = _ + 2*z s m i*(W s m*B (s+1) m)
  rw [B_succ_s]
  simp only [W,eta,z,q,↓reduceIte]
  field_simp
  ring

theorem m_intercept : 19/6*V o s m + Zc o s h m/2 ≤ I o s h m := by
  have hl := H.lo
  have mp := H.mp
  have he := U_step o s h (step_R s h m H.pos (by omega))
  have hm : h-m=h-(m+1)+1 := by omega
  have hd : R (s+o.toNat) (h-m) =
      R (s+o.toNat) (h-(m+1)) + w (s+o.toNat) (h-m) := by
    rw [hm,R_sub]
  have hq : Q o s h (m+1) = R (s+o.toNat) (h-(m+1)) := ite_eq_left (by omega)
  have hi : I o s h (m+1) = I o s h m + R s m*w (s+o.toNat) (h-m) := sum_range_succ _ _
  rw [hi,hq,Nat.cast_add,Nat.cast_mul] at he
  have hp := (peak_le_mu o s h m m (h-m) H.pos H.lo H.hi (by omega)).trans
    (mul_le_mul_of_nonneg_right (mu_le s m H.pos H.mp H.dense) (Bpos _ _).le)
  have hc := H.center o
  have hv := H.mass o
  unfold D at hc hv
  unfold V at hv
  unfold W at hc hv
  unfold B at hc hv hp
  rw [hd,Nat.cast_add] at hp
  unfold V W B
  linarith

theorem origin {a b : ℚ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (ha' : 2*a ≤ W s m) : Good o s h a b := by
  obtain ⟨i,hi⟩ := step_exists s h a
  have hl := H.lo
  have him : i ≤ m := le_of_not_gt fun ht => by
    have he : W s m ≤ a := hi.2.1 m ht
    linarith
  have hip : 1 ≤ i := by
    by_contra! ht
    have he := hi.2.2 0 (by omega) (by omega)
    simp [R,w_choose] at he
    linarith
  have h2 : 2*a ≤ R s (h-i+1) := ha'.trans
    (Nat.cast_le.mpr (R_mono s (by omega)))
  have hri := (hi.2.2 i le_rfl (by omega)).le
  apply small_test o s h hip (by omega) h2 hb hba hba hri (by linarith)
  rw [U_step o s h hi,slope_step o s h hi]
  have hdi := diag_upper o (by linarith : 0 ≤ a) hi (by omega)
  obtain ⟨hz,hz'⟩ := z_spec him s
  obtain ⟨hc,hc'⟩ := H.bounds o
  have he := factor_bound (q_le s m) hz hz' hc hc' (H.m_intercept o)
  have hk : 2*eta o s h i*(W s m)^2 ≤ factor (q s m) (z s m i) * I o s h m := by
    linarith only [H.eta_le o him,he]
  have hu : 2*Z o s h a a ≤ I o s h i := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0 < W s m from Bpos _ _))
    linarith only [mul_le_mul_of_nonneg_right hdi (sq_nonneg (W s m)),
      mul_le_mul_of_nonneg_right hk (sq_nonneg (B s i)),H.intercept_dense o hip him]
  linarith
end Myers.K7.Central
