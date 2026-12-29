module

public import Myers.DenseBase

@[expose] public section

namespace Myers.K7.Central
variable {s h m : ℕ} (H : Central s h m) (o : Bool)
include H

theorem half_test {a b : ℚ} (hb : 0 < b) (ha : b ≤ a) (hb' : b ≤ W s m)
    (hx : a-b/2 ≤ W s m) (i j k l : ℕ) (hc : 2*i+j+k+l ≤ 316)
    (hi : W s m ≤ (51/50)^i*(b/2)) (hj : W s m ≤ (51/50)^j*(a-b/2))
    (hk : a+b ≤ (51/50)^k*W s m) (hl : a ≤ (51/50)^l*W s m) :
    Good o s h a b := by
  have hw := Bpos s m
  have hd : 0 < D o s h := Bpos _ _
  have h₁ := H.growth o (by linarith : 0 < b/2) hw.le i hi
  have h₂ := H.growth o (by linarith : 0 < a-b/2) hw.le j hj
  have h₃ := H.growth o hw (by linarith : 0 ≤ a+b) k hk
  have h₄ := H.cap o (by linarith : 0 ≤ a-b/2) hb.le hx hb'
  have hz : Z o s h (b/2) a ≤ Zc o s h m + l*(3/1250)*D o s h := by
    rcases le_total a (W s m) with he|he
    · exact (H.cap o (by linarith) (by linarith) (by linarith) he).trans (by
        have : 0 ≤ (l:ℚ)*(3/1250)*D o s h := by positivity
        linarith)
    linarith only [H.z_extra o (by linarith : 0 ≤ b/2) (by linarith) he,
      H.growth o hw (by linarith : 0 ≤ a) l hl]
  have hn : (2*(i:ℚ)+j+k+l) ≤ 316 := by exact_mod_cast hc
  refine ⟨b/2,by linarith,by linarith,by linarith,?_⟩
  rw [F,show b-b/2=b/2 by ring,A,A]
  linarith only [H.center o,H.mass o,(H.bounds o).2,h₁,h₂,h₃,h₄,hz,hd,
    mul_le_mul_of_nonneg_right hn hd.le]

theorem full_test {u b : ℚ} (hb : 0 < b) (hu : 0 < u) (hb' : b ≤ W s m)
    (hu' : u ≤ W s m) (i j : ℕ) (hc : i+j ≤ 158)
    (hi : W s m ≤ (51/50)^i*b) (hj : u+b+b ≤ (51/50)^j*u) :
    Good o s h (u+b) b := by
  apply win_b o s h hu.le hb.le
  have hd : 0 < D o s h := Bpos _ _
  have hn : ((i:ℚ)+j) ≤ 158 := by exact_mod_cast hc
  rw [A]
  linarith only [H.center o,H.mass o,(H.bounds o).2,H.cap o hb.le hu.le hb' hu',
    H.growth o hb (Bpos s m).le i hi,H.growth o hu (by linarith : 0 ≤ u+b+b) j hj,
    mul_le_mul_of_nonneg_right hn hd.le,hd]

set_option maxHeartbeats 1200000 in
theorem middle {u b : ℚ} (hu : 0 ≤ u) (hu' : u ≤ W s m) (hb : 0 < b)
    (hb' : b ≤ W s m) (ha : W s m ≤ 2*(u+b)) (hb₀ : W s m ≤ 5*b) :
    Good o s h (u+b) b := by
  rcases le_total (u+b) (W s m) with he|he
  · rcases le_total (3*b) (W s m) with hl|hl
    · refine H.half_test o hb (by linarith) hb' (by linarith) 117 56 15 0
        (by decide) ?_ ?_ ?_ ?_ <;> norm_num <;> linarith
    · refine H.half_test o hb (by linarith) hb' (by linarith) 91 91 36 0
        (by decide) ?_ ?_ ?_ ?_ <;> norm_num <;> linarith
  rcases le_total (2*u) (W s m) with hl|hl
  · refine H.half_test o hb (by linarith) hb' (by linarith) 71 71 47 21
      (by decide) ?_ ?_ ?_ ?_ <;> norm_num <;> linarith
  rcases le_total (2*b) (W s m) with hk|hk
  · refine H.full_test o hb (by linarith) hb' hu' 82 56 (by decide) ?_ ?_ <;> norm_num <;> linarith
  · refine H.full_test o hb (by linarith) hb' hu' 36 82 (by decide) ?_ ?_ <;> norm_num <;> linarith
end Myers.K7.Central
