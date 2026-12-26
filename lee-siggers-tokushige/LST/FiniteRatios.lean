module

public import LST.Main
public import LST.FiniteStatement

@[expose] public section

namespace LST
noncomputable section
variable {t i j m n : ℕ} {p z : ℝ}

theorem H_pos (hp : 0 < p) (hq : p < 1) (hi : i ≤ n) : 0 < H p n i :=
  (H_zero p n ▸ pow_pos hp n : 0 < H p n 0).trans_le (H_mono hp hq (Nat.zero_le i) hi)

def normH (p : ℝ) (n i : ℕ) := H p n i / atom p n i
def normT (t : ℕ) (p z : ℝ) (n i : ℕ) := total t p z n i / raised t p z n i
def backH (z : ℝ) (n i : ℕ) := z*((i:ℝ)+1)/(↑(n-i):ℝ)
def backT (t : ℕ) (z : ℝ) (n j : ℕ) := z*gamma t z j*(t+(j:ℝ))/(↑(n-j):ℝ)

namespace Law
variable (h : Law t p z)
include h
theorem total_pos (hi : i ≤ n) : 0 < total t p z n i :=
  (H_pos h.pos h.unit hi).trans_le (h.dominates hi)

theorem back_h (hi : i < n) : atom p n i / atom p n (i+1) = backH z n i := by
  have hd : 0 < (↑(n-i):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have hp := atom_pos h.pos h.unit hi
  rw [backH,div_eq_div_iff hp.ne' hd.ne']
  apply mul_left_cancel₀ (sub_pos.mpr h.unit).ne'
  linear_combination -atom_ratio hi p - atom p n (i+1)*((i:ℝ)+1)*h.odds

theorem back_t (hj : j < n) : raised t p z n j / raised t p z n (j+1) = backT t z n j := by
  rw [raised,raised,factor,mul_assoc,mul_div_mul_left _ _ (h.fp j).ne']
  have e := h.gp j
  have f := h.ep j
  rw [mul_comm (eta _ _ / _),div_mul_eq_div_div, h.back_h hj]
  unfold backH backT eta
  have ht : 0 < (t:ℝ) := zero_lt_one.trans h.tp
  have hd : 0 < (↑(n-j):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  field_simp

theorem norm_h (hi : i < n) : H p n i / atom p n (i+1) = backH z n i * normH p n i := by
  rw [← h.back_h hi,normH]
  have := atom_pos h.pos h.unit hi.le
  field_simp

theorem norm_t (hj : j < n) :
    total t p z n j / raised t p z n (j+1) = backT t z n j * normT t p z n j := by
  rw [← h.back_t hj,normT]
  have := h.rp hj.le
  field_simp

theorem back_compare (hij : i ≤ j) (hj : j < n) (hi : eta t i ≤ z) :
    backH z n i ≤ backT t z n j := by
  have ht : 0 < (t:ℝ) := zero_lt_one.trans h.tp
  have hz := h.zp
  have h1 : eta t i ≤ gamma t z j := by
    apply le_min hi
    rcases hij.eq_or_lt with e|e
    · rw [e]
    · exact (h.em e).le
  have e := (div_le_iff₀ (by positivity : 0 < t+(i:ℝ))).mp h1
  have h2 : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hd : 0 < (↑(n-j):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  unfold backT backH
  rw [mul_assoc z]
  exact div_le_div₀ (by have := h.gp j;positivity) (mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (h.gp j).le)) hz.le)
    hd (by exact_mod_cast Nat.sub_le_sub_left hij n)

theorem compare_norm (hij : i ≤ j) (hj : j ≤ n) (hi : ∀ k < i, eta t k ≤ z) :
    normH p n i ≤ normT t p z n j := by
  induction i generalizing j with
  | zero =>
    have e : normH p n 0 = 1 := by
      rw [normH,show H p n 0 = atom p n 0 by simp [H,atom],div_self (atom_pos h.pos h.unit (Nat.zero_le _)).ne']
    rw [e,normT,one_le_div (h.rp hj)]
    cases j with
    | zero => simp [total]
    | succ j => rw [total_step];exact le_add_of_nonneg_left (h.total_pos (by omega : j ≤ n)).le
  | succ i ih =>
    obtain _|j := j
    · omega
    have e := ih (by omega : i ≤ j) (by omega) (fun k hk => hi k (by omega))
    have h1 := h.back_compare (by omega : i ≤ j) hj (hi i (by omega))
    have h2 := atom_pos h.pos h.unit (by omega : i+1 ≤ n)
    have h3 := h.rp hj
    rw [normH,normT,H_step,total_step,add_div,add_div,div_self h2.ne',div_self h3.ne',
      h.norm_h (by omega),h.norm_t hj]
    exact add_le_add (mul_le_mul h1 e
      (div_nonneg (H_pos h.pos h.unit (by omega : i ≤ n)).le (atom_pos h.pos h.unit (by omega)).le)
      (by rw [← h.back_t hj]; exact div_nonneg (h.rp (by omega)).le h3.le)) le_rfl

theorem endpoints (hn : n = t+i+j+1) (hij : i < j) (hi : eta t i ≤ z) :
    H p n i * raised t p z n (j+1) < atom p n (i+1)*total t p z n j ∧
    param t z i j * H p n (i+1)*raised t p z n (j+1) ≤ atom p n (i+1)*total t p z n j := by
  have ht := h.size
  have im : i < n := by omega
  have jm : j < n := by omega
  have hp := atom_pos h.pos h.unit im
  have hq := h.rp jm
  have hz := h.zp
  have hg := h.gp j
  have hm : eta t i ≤ gamma t z j := le_min hi (h.em hij).le
  have hx : (0:ℝ) < t := zero_lt_one.trans h.tp
  have hy : (i:ℝ) < j := by exact_mod_cast hij
  have h1 : backH z n i < backT t z n j := by
    have e := (div_le_iff₀ (by positivity : 0 < t+(i:ℝ))).mp hm
    have f := e.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right hy (t:ℝ)) hg)
    have hd : 0 < (↑(n-i):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt im
    have hd' : 0 < (↑(n-j):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt jm
    unfold backH backT
    rw [mul_assoc z]
    exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left f hz) hd).trans_le
      (div_le_div₀ (by positivity) le_rfl hd' (by exact_mod_cast Nat.sub_le_sub_left hij.le n))
  have h2 : param t z i j ≤ backT t z n j := by
    rw [param,backT,show n-j = t+i+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      le_div_iff₀ (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hi hg.le)
      (by linarith only [show (i:ℝ)+1 ≤ j by exact_mod_cast hij]) (by positivity) (by positivity)
  have hs (k : ℕ) (hk : k < i+1) : eta t k ≤ z := by
    rcases lt_or_eq_of_le (by omega : k ≤ i) with h'|h'
    · exact (h.em h').le.trans hi
    · rwa [h']
  rw [mul_comm (atom _ _ _),← div_lt_div_iff₀ hp hq,← div_le_div_iff₀ hp hq,
    h.norm_h im,h.norm_t jm,mul_div_assoc]
  have h3 : 0 ≤ backT t z n j := h2.trans' (h.cp i j).le
  exact ⟨(mul_lt_mul_of_pos_right h1 (div_pos (H_pos h.pos h.unit im.le)
    (atom_pos h.pos h.unit im.le))).trans_le (mul_le_mul_of_nonneg_left
    (h.compare_norm hij.le jm.le (fun k hk => hs k (by omega))) h3),
    mul_le_mul h2 (h.compare_norm hij jm.le hs) (div_pos (H_pos h.pos h.unit im) hp).le h3⟩
end Law
end
end LST
