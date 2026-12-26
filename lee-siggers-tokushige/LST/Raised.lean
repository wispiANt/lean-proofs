module

public import LST.Crossing

@[expose] public section

namespace LST
noncomputable section
open Finset

def eta (t i : ℕ) : ℝ := ((i:ℝ)+1)/(t+(i:ℝ))
def gamma (t : ℕ) (z : ℝ) (i : ℕ) := min z (eta t i)
def factor (t : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => factor t z j * (eta t j / gamma t z j)

def raised (t : ℕ) (p z : ℝ) (m j : ℕ) := factor t z j * atom p m j
def total (t : ℕ) (p z : ℝ) (m j : ℕ) := ∑ i ∈ range (j+1), raised t p z m i
def param (t : ℕ) (z : ℝ) (i j : ℕ) := eta t i * gamma t z j
def share (m i : ℕ) := ((i:ℝ)+1)/((m:ℝ)+1)

structure Law (t : ℕ) (p z : ℝ) : Prop where
  size : 2 ≤ t
  pos : 0 < p
  unit : p < 1
  odds : z*(1-p) = p

variable {t i j m n : ℕ} {p z : ℝ}

theorem total_step (t : ℕ) (p z : ℝ) (m j : ℕ) :
    total t p z m (j+1) = total t p z m j + raised t p z m (j+1) := sum_range_succ _ _

theorem share_atom (p : ℝ) (hi : i < m) :
    (1-p)*atom p m i = share m i * atom p (m+1) (i+1) := by
  rw [atom_pascal p hi,share,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have h := atom_ratio hi p
  rw [Nat.cast_sub hi.le] at h
  linear_combination -h

theorem share_pos (m i : ℕ) : 0 < share m i := by unfold share;positivity

theorem share_lt (hi : i < m) : share m i < 1 := by
  unfold share
  rw [div_lt_one (by positivity), add_lt_add_iff_right]
  exact_mod_cast hi

namespace Law
variable (h : Law t p z)
include h

theorem zp : 0 < z := pos_of_mul_pos_left (h.odds.symm ▸ h.pos) (sub_nonneg.mpr h.unit.le)
theorem tp : 1 < (t:ℝ) := by exact_mod_cast (show 1 < t from h.size)
theorem ep (i : ℕ) : 0 < eta t i := by
  have : 0 < (t:ℝ) := zero_lt_one.trans h.tp
  unfold eta; positivity
theorem eu (i : ℕ) : eta t i < 1 := by
  have : 0 < (t:ℝ) := zero_lt_one.trans h.tp
  exact (div_lt_one (by positivity : 0 < t+(i:ℝ))).mpr (by linarith [h.tp])
theorem em (hij : i < j) : eta t i < eta t j := by
  have h1 : 0 < (t:ℝ) := zero_lt_one.trans h.tp
  unfold eta
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h2 : (i:ℝ) < j := by exact_mod_cast hij
  linarith only [mul_pos (sub_pos.mpr h.tp) (sub_pos.mpr h2)]

theorem gp (i : ℕ) : 0 < gamma t z i := lt_min h.zp (h.ep i)
theorem gu (i : ℕ) : gamma t z i < 1 := (min_le_right _ _).trans_lt (h.eu i)
theorem cp (i j : ℕ) : 0 < param t z i j := mul_pos (h.ep i) (h.gp j)
theorem cu (i j : ℕ) : param t z i j < 1 :=
  (mul_lt_of_lt_one_right (h.ep i) (h.gu j)).trans (h.eu i)

theorem fm (i : ℕ) : 1 ≤ factor t z i ∧ factor t z i ≤ factor t z (i+1) := by
  have aux (j : ℕ) (hj : 1 ≤ factor t z j) : factor t z j ≤ factor t z (j+1) := by
    rw [factor]
    exact le_mul_of_one_le_right (zero_le_one.trans hj) ((one_le_div (h.gp j)).mpr (min_le_right _ _))
  induction i with
  | zero => exact ⟨le_rfl,aux 0 le_rfl⟩
  | succ i ih =>
    have e := ih.1.trans ih.2
    exact ⟨e,aux _ e⟩

theorem fp (i : ℕ) : 0 < factor t z i := zero_lt_one.trans_le (h.fm i).1
theorem rp (hi : i ≤ m) : 0 < raised t p z m i := mul_pos (h.fp i) (atom_pos h.pos h.unit hi)
theorem dominates (hi : i ≤ m) : H p m i ≤ total t p z m i := by
  refine sum_le_sum fun j hj => ?_
  have := mem_range.mp hj
  exact le_mul_of_one_le_left (atom_pos h.pos h.unit (by omega : j ≤ m)).le (h.fm j).1

theorem flat (hi : eta t i ≤ z) : factor t z (i+1) = 1 := by
  induction i with
  | zero => rw [factor,factor,gamma,min_eq_right hi,div_self (h.ep _).ne',one_mul]
  | succ i ih =>
    rw [factor,ih ((h.em (Nat.lt_succ_self i)).le.trans hi),gamma,min_eq_right hi,
      div_self (h.ep _).ne',one_mul]

theorem flat_total (hi : eta t i ≤ z) (hj : j ≤ i+1) : total t p z m j = H p m j := by
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  cases k with
  | zero => simp [raised,factor,atom]
  | succ k =>
    have hk' : eta t k ≤ z := by
      rcases lt_or_eq_of_le (by omega : k ≤ i) with e|e
      · exact (h.em e).le.trans hi
      · rwa [e]
    rw [raised,h.flat hk',one_mul];rfl

theorem total_loss (hj : j ≤ m) :
    total t p z m j - (1-p)*raised t p z m j ≤ total t p z (m+1) j := by
  induction j with
  | zero =>
    simp [total,raised,factor,atom,pow_succ];exact le_of_eq (by ring)
  | succ j ih =>
    rw [total_step,total_step t p z (m+1),raised,raised,atom_pascal p hj]
    have e := mul_le_mul_of_nonneg_right (h.fm j).2
      (mul_nonneg (sub_nonneg.mpr h.unit.le) (atom_pos h.pos h.unit (by omega : j ≤ m)).le)
    specialize ih (by omega)
    unfold raised at ih
    linarith only [ih,e]

theorem share_eq (hm : m = t+i+j) :
    share m i = eta t i * (1-share m j) := by
  have : 0 < (t:ℝ) := zero_lt_one.trans h.tp
  unfold share eta
  rw [hm];push_cast;field_simp;ring

theorem raised_share (hm : m = t+i+j) :
    (1-p)*raised t p z m j = gamma t z j*(1-share m i)*raised t p z (m+1) (j+1) := by
  have := h.size
  rw [raised,raised,← mul_assoc,mul_comm (1-p),mul_assoc,share_atom p (by omega : j < m),
    h.share_eq (by omega : m = t+j+i),factor]
  have := h.gp j
  field_simp

end Law

def prevL (t : ℕ) (z : ℝ) (i j : ℕ) :=
  if i = 0 then param t z i j/2 else param t z (i-1) j
def prevR (t : ℕ) (z : ℝ) (i j : ℕ) :=
  if j = 0 then param t z i j/2 else param t z i (j-1)

namespace Law
variable (h : Law t p z)
include h

theorem right_lt (hj : eta t j ≤ z) : prevR t z i j < param t z i j := by
  unfold prevR
  split
  · linarith [h.cp i j]
  · unfold param
    apply mul_lt_mul_of_pos_left _ (h.ep i)
    unfold gamma; rw [min_eq_right hj]
    exact (min_le_right _ _).trans_lt (h.em (by omega : j-1 < j))

theorem widths (hm : m = t+i+j) (hi : eta t i ≤ z) :
    Widths (eta t i) (gamma t z j) (prevL t z i j) (prevR t z i j)
      (share m i) (1-share m j) (gamma t z j*(1-share m i)) z p
      (atom p m i) (atom p m (i+1)) (raised t p z m j) (raised t p z m (j+1))
      (atom p (m+1) (i+1)) (raised t p z (m+1) (j+1)) := by
  have := h.size
  have im : i < m := by omega
  have jm : j < m := by omega
  have hs : Splice (eta t i) (gamma t z j) (prevL t z i j) (prevR t z i j)
      (share m i) (1-share m j) (gamma t z j*(1-share m i)) z := by
    refine ⟨h.ep i,h.gp j,h.eu i,h.gu j,hi,min_le_left _ _,?_,?_,?_,?_,
      sub_pos.mpr (share_lt jm),share_lt im,h.share_eq hm,rfl,?_⟩
    · unfold prevL;split
      · exact half_pos (h.cp i j)
      · exact h.cp _ _
    · change _ < param _ _ _ _
      unfold prevL;split
      · linarith [h.cp i j]
      · exact mul_lt_mul_of_pos_right (h.em (by omega : i-1 < i)) (h.gp j)
    · unfold prevR;split
      · exact half_pos (h.cp i j)
      · exact h.cp _ _
    · change _ ≤ param _ _ _ _
      unfold prevR;split
      · linarith [h.cp i j]
      · exact mul_le_mul_of_nonneg_left
          (min_le_min le_rfl (h.em (by omega : j-1 < j)).le) (h.ep i).le
    · have h1 := mul_le_mul_of_nonneg_right (min_le_right z (eta t j)) (sub_nonneg.mpr (share_lt im).le)
      unfold gamma
      linarith only [h1,h.share_eq (by omega : m = t+j+i)]
  have e (k : ℕ) (hk : k < m) : p*atom p m (k+1) = (1-share m k)*atom p (m+1) (k+1) := by
    rw [sub_mul,one_mul,← share_atom p hk,atom_pascal p hk];ring
  refine ⟨hs,h.pos,h.unit,h.odds,atom_pos h.pos h.unit im.le,atom_pos h.pos h.unit im,
    atom_pos h.pos h.unit (by omega),h.rp (by omega),share_atom p im,e i im,?_,h.raised_share hm⟩
  unfold raised
  linear_combination factor t z (j+1) * e j jm

end Law
end
end LST
