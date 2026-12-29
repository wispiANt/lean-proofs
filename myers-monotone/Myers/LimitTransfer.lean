module

public import Myers.ContinuumBase
public import Myers.ScalarTail

@[expose] public section

noncomputable section
namespace Myers.K7.Limit

def nMin (o : Bool) (s : ℕ) : ℝ := (N o s (cutoff o s - s) : ℝ)

theorem ell_antitone (o : Bool) (s : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    ellPlus o s b x ≤ ellPlus o s a x := by
  unfold ellPlus
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
    (add_le_add_right (one_div_le_one_div_of_le ha hab) _)) _

theorem delta_antitone (o : Bool) (s : ℕ) (hs : 2 ≤ s) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    delta o s b ≤ delta o s a := by
  have hb := ha.trans_le hab
  have hu : (2:ℝ) ≤ s := by exact_mod_cast hs
  have ht : 0 ≤ 4*(s:ℝ)^2-1 := by nlinarith
  have hd : 0 ≤ D0 o s := by unfold D0 total;positivity
  unfold delta delta1
  apply add_le_add
  · split <;> gcongr
  split
  · exact le_rfl
  gcongr

theorem nMin_pos (o : Bool) (s : ℕ) : 0 < nMin o s := by
  unfold nMin N
  positivity

theorem nMin_le (o : Bool) (s h : ℕ) (hh : cutoff o s - s ≤ h) :
    nMin o s ≤ (N o s h : ℝ) := by
  unfold nMin N
  exact_mod_cast (by gcongr : ((cutoff o s-s:ℕ):ℚ)+s+(1+(o.toNat:ℚ))/2 ≤ h+s+(1+(o.toNat:ℚ))/2)

def normX (o : Bool) (s h : ℕ) (a : ℚ) : ℝ := a / (X o s h : ℝ)
def areaScale (o : Bool) (s h : ℕ) : ℝ := X o s h * (Y o s h : ℝ)

structure Bounds (o : Bool) (s h : ℕ) : Prop where
  lower : ∀ x : ℚ, 0 ≤ x → U0 o s (normX o s h x) - delta o s (nMin o s) ≤
    (U o s h x : ℝ) / areaScale o s h
  upper : ∀ x : ℚ, 0 ≤ x → (U o s h x : ℝ) / areaScale o s h ≤ U0 o s (normX o s h x)
  mixed : ∀ x y : ℚ, 0 ≤ x → 0 ≤ y →
    A0 o s (normX o s h x) (normX o s h y) - delta o s (nMin o s) ≤
      (A o s h x y : ℝ) / areaScale o s h
  grad : ∀ x : ℚ, 0 ≤ x →
    (slope o s h x : ℝ) / (Y o s h : ℝ) ≤ ellPlus o s (nMin o s) (normX o s h x)

namespace Bounds
variable {o : Bool} {s h : ℕ} (H : Bounds o s h)
include H
theorem chord {u b q : ℚ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : let z := normX o s h u
          let y := normX o s h b
          U0 o s (z+2*y) + 3*delta o s (nMin o s) ≤
            U0 o s ((1-q)*y) + A0 o s (z+q*y) y + A0 o s (q*y) (z+y)) :
    Good o s h (u+b) b := by
  let t := (1-q)*b
  have ht0 : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hq') hb
  have htb : t ≤ b := by unfold t;nlinarith
  refine ⟨t,ht0,htb,by linarith,?_⟩
  have h₁ := H.lower t ht0
  have h₂ := H.mixed (u+b-t) b (by linarith) hb
  have h₃ := H.mixed (b-t) (u+b) (by linarith) (by linarith)
  have h₄ := H.upper (u+b+b) (by linarith)
  rw [show normX o s h t = (1-(q:ℝ))*normX o s h b by
    unfold t normX;push_cast;ring] at h₁
  rw [show normX o s h (u+b-t) = normX o s h u + q*normX o s h b by
    unfold t normX;push_cast;ring] at h₂
  rw [show normX o s h (b-t) = q*normX o s h b by unfold t normX;push_cast;ring,
    show normX o s h (u+b) = normX o s h u + normX o s h b by unfold normX;push_cast;ring] at h₃
  rw [show normX o s h (u+b+b) = normX o s h u + 2*normX o s h b by
    unfold normX;push_cast;ring] at h₄
  have hd : 0 < areaScale o s h := by unfold areaScale X Y N;positivity
  suffices 0 ≤ (F o s h t (u+b) b : ℝ) / areaScale o s h by
    rw [le_div_iff₀ hd,zero_mul] at this
    exact_mod_cast this
  dsimp only at ht
  rw [F]
  push_cast
  rw [sub_div,add_div,add_div]
  linarith only [h₁,h₂,h₃,h₄,ht]

theorem short {u b n : ℚ} (hu : 0 ≤ u) (hb : 0 < b)
    (hn : normX o s h b ≤ n)
    (ht : delta o s (nMin o s) + 2*n*ellPlus o s (nMin o s) (normX o s h u) ≤
      A0 o s n (normX o s h u)) : Good o s h (u+b) b := by
  have hx : 0 < X o s h := by unfold X N;positivity
  have hy : 0 < Y o s h := by unfold Y N;positivity
  have hx' : (0:ℝ) < X o s h := by exact_mod_cast hx
  have hy' : (0:ℝ) < Y o s h := by exact_mod_cast hy
  have he : b ≤ n*X o s h := by
    rw [normX,div_le_iff₀ hx'] at hn
    exact_mod_cast hn
  have hn' := hb.trans_le he
  have hnp : 0 < n := pos_of_mul_pos_left hn' hx.le
  have ha := H.mixed _ _ hn'.le hu
  rw [show normX o s h (n*X o s h) = (n:ℝ) by
    unfold normX;push_cast;exact mul_div_cancel_right₀ _ hx'.ne'] at ha
  have hg := H.grad _ hu
  have hq : 2*(n*X o s h)*slope o s h u ≤ A o s h (n*X o s h) u := by
    have h₁ : 2*(n:ℝ)*((slope o s h u:ℝ)/(Y o s h : ℝ)) ≤
        (A o s h (n*X o s h) u:ℝ)/areaScale o s h := by
      linarith only [ht,ha,mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*(n:ℝ) by positivity)]
    unfold areaScale at h₁
    field_simp at h₁
    have h₂ : 2*((n:ℝ)*X o s h)*slope o s h u ≤ A o s h (n*X o s h) u := by linarith
    exact_mod_cast h₂
  have hp := props o s h
  have hc := hp.A_chord u hu 0 (n*X o s h) (b/(n*X o s h)) le_rfl hn'.le
    (div_nonneg hb.le hn'.le) ((div_le_one hn').mpr he)
  have h0 : A o s h 0 u = 0 := by rw [A,hp.U_zero,hp.Z_zero u hu,sub_zero]
  simp only [Myers.Rect.mix,h0,mul_zero,zero_add,div_mul_cancel₀ _ hn'.ne'] at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ hn'] at hc
  apply win_b o s h hu hb.le
  have hq' : 2*b*slope o s h u ≤ A o s h b u := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [hc,mul_le_mul_of_nonneg_left hq hb.le]
  linarith [hp.U_tan u (u+b+b) hu (by linarith)]
end Bounds
end Myers.K7.Limit
