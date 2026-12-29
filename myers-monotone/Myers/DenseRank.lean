module

public import Myers.DenseShort

@[expose] public section

namespace Myers.K7
open Finset Rect

theorem shifted_weight {p m : ℕ} (hp : p ≤ m) (s n : ℕ) :
    (m+1 + n*s) * w (s+1) p ≤ (m+1) * w (s+1) (p+n) := by
  rw [show m+1+n*s=m-p+(p+1+n*s) by omega,add_mul,
    show m+1=m-p+(p+1) by omega,add_mul (m-p) (p+1)]
  have h₁ := Nat.mul_le_mul_left (m-p) (w_mono s (Nat.le_add_right p n))
  have h₂ : (p+1+n*s) * w (s+1) p ≤ (p+1) * w (s+1) (p+n) := by
    clear h₁
    induction s with
    | zero => simp [w_choose]
    | succ s ih =>
      have ha := B_succ_s s p
      have hb := B_succ_s s (p+n)
      have hi : ((p:ℚ)+1+n*s) * B s p ≤ (p+1) * B s (p+n) := by
        unfold B R; exact_mod_cast ih
      have he : ((p:ℚ)+1+n*((s:ℚ)+1)) * B (s+1) p ≤ (p+1) * B (s+1) (p+n) := by
        rw [ha,hb,Nat.cast_add,← mul_div_assoc,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hs := Bpos s p
        linarith only [mul_le_mul_of_nonneg_right hi
          (show 0 ≤ (p:ℚ)+n+s+1 by positivity),
          show 0 ≤ (n:ℚ)*s*(n-1)*B s p by
            have ht : 0 ≤ (n:ℚ)*(n-1) := by
              cases n with
              | zero => simp
              | succ k => push_cast; nlinarith [Nat.cast_nonneg (α:=ℚ) k]
            nlinarith [mul_nonneg (mul_nonneg ht (Nat.cast_nonneg (α:=ℚ) s)) hs.le]]
      unfold B R at he
      exact_mod_cast he
  exact Nat.add_le_add h₁ h₂

theorem reflected_growth {m i : ℕ} (hi : i ≤ m) (s : ℕ) :
    let n := m-i
    let L := R (s+1) m - R (s+1) i
    L ≤ n * w (s+1) m ∧
    (m+1+n*s)*L ≤ (m+1)*(R (s+1) (m+n) - R (s+1) m) := by
  let n := m-i
  have he (k l : ℕ) : R (s+1) (k+l) - R (s+1) k =
      ∑ j ∈ range l, w (s+1) (k+j+1) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [← add_assoc,R_sub,sum_range_succ,← ih]
      have := R_mono (s+1) (Nat.le_add_right k l)
      omega
  have he' : R (s+1) m - R (s+1) i = ∑ j ∈ range n, w (s+1) (i+j+1) := by
    simpa [show i+n=m by unfold n; omega] using he i n
  dsimp only
  rw [he',he m (m-i),mul_sum,mul_sum]
  constructor
  · exact (sum_le_sum (g:=fun _ => w (s+1) m) fun j hj => w_mono s
      (by have := mem_range.mp hj;unfold n at *;omega)).trans (by simp [n])
  apply sum_le_sum
  intro j hj
  have hj := mem_range.mp hj
  unfold n at *
  rw [show m+j+1=i+j+1+(m-i) by omega]
  exact shifted_weight (by omega) s _

theorem weight_id (s m : ℕ) : (s+m)*w s m = s * R s m := by
  cases s with
  | zero => cases m <;> simp [w]
  | succ s =>
    have he := B_succ_s s m
    rw [eq_div_iff (by positivity)] at he
    have he' : ((s:ℚ)+1+m)*B s m = (s+1:ℚ)*B (s+1) m := by linarith
    unfold B R at he'
    unfold R
    exact_mod_cast he'

namespace Central
variable {s h m : ℕ} (H : Central s h m)
include H

theorem mirror {i : ℕ} (hi : i ≤ m) (hx : 5 * R s i < R s m) :
    12 * R s m ≤ 5 * R s (m+(m-i)) := by
  have hs := H.s29
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  change 5 * R (k+1) i < R (k+1) m at hx
  change 12 * R (k+1) m ≤ 5 * R (k+1) (m+(m-i))
  let n := m-i
  let L := R (k+1) m - R (k+1) i
  obtain ⟨h₁,h₂⟩ := reflected_growth hi k
  change L ≤ n * _ at h₁
  change (m+1+n*k)*L ≤ (m+1)*(R (k+1) (m+n)-R (k+1) m) at h₂
  have hl : 4*R (k+1) m < 5*L := by unfold L;omega
  have hq : 4*(k+1+m) < 5*n*(k+1) := by
    suffices 4*(k+1+m)*R (k+1) m < 5*n*(k+1)*R (k+1) m from Nat.lt_of_mul_lt_mul_right this
    linarith only [Nat.mul_lt_mul_of_pos_left hl (by omega : 0 < k+1+m),
      Nat.mul_le_mul_left (5*(k+1+m)) h₁,congrArg (n * ·) (weight_id (k+1) m)]
  have hp : 3*(m+1) ≤ 4*n*k := by
    have hn : 28*n ≤ n*k := by nlinarith
    nlinarith
  have hu : 7*R (k+1) m ≤ 5*(R (k+1) (m+n) - R (k+1) m) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m+1 by omega)
    linarith only [h₂,Nat.mul_le_mul_right L hp,Nat.mul_le_mul_left (m+1) hl.le]
  unfold n at hu
  omega

theorem short {a b : ℚ} (o : Bool) (hb : 0 ≤ b) (hb' : b ≤ W s m/5)
    (ha : W s m/2 ≤ a) (ha' : a ≤ 6/5*W s m) : Good o s h a b := by
  have hex : ∃ i, R s m ≤ 5*R s i := ⟨m,by omega⟩
  let i := Nat.find hex
  have hi : i ≤ m := Nat.find_min' hex (by omega)
  have hn : R s m ≤ 5*R s i := Nat.find_spec hex
  have hi0 : 1 ≤ i := by
    by_contra! ht
    rw [show i=0 by omega] at hn
    simp [R,w_choose] at hn
    have hs := H.s29
    have hh := R_mono s H.mp
    simp [R,w_choose,add_comm] at hh
    rw [add_comm m s] at hn
    omega
  have hhr := H.lo
  have he := H.mirror (show i-1 ≤ m by omega)
    (lt_of_not_ge (Nat.find_min hex (show i-1 < i by omega)))
  have he' : 12*R s m ≤ 5*R s (h-i+1) :=
    he.trans (Nat.mul_le_mul_left _ (R_mono s (by omega)))
  apply H.short_test o hi0 (by omega) _ _ ha ha' hb hb'
  · unfold W B
    linarith [show (R s m:ℚ) ≤ 5*R s i by exact_mod_cast hn]
  · unfold W B at ha'
    linarith [show 12*(R s m:ℚ) ≤ 5*R s (h-i+1) by exact_mod_cast he']
end Central
end Myers.K7
