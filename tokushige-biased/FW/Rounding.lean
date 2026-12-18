module

public import FW.Score
public import FW.Models

@[expose] public section

/-! Soundness of dyadic bounds for grid points, including the grid-zero case. -/
namespace FW.Cells
noncomputable section

def val (k : ℕ) := (k:ℝ) / S
def Exp.real (e : Exp) := (e.a:ℝ) / e.b

theorem val_nn (k : ℕ) : 0 ≤ val k := div_nonneg (Nat.cast_nonneg _) S_pos.le

theorem val_pos {k : ℕ} (h : 0 < k) : 0 < val k := div_pos (by exact_mod_cast h) S_pos

theorem val_add (i j : ℕ) : val (i+j) = val i + val j := by
  simp [val,add_div]

theorem val_mono {i j : ℕ} (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) S_pos.le

theorem val_sub {i j : ℕ} (h : j ≤ i) : val (i-j) = val i - val j := by
  apply eq_sub_of_add_eq
  rw [← val_add,Nat.sub_add_cancel h]

theorem val_S : val S = 1 := div_self S_pos.ne'

theorem lower_div (x : ℕ) {y : ℕ} (hy : 0 < y) : val (x*S/y) ≤ val x / val y := by
  rw [le_div_iff₀ (val_pos hy)]
  unfold val
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos S_pos S_pos) S_pos]
  have h := floor_mul (x*S) y
  rw [Nat.cast_mul] at h
  linarith only [mul_le_mul_of_nonneg_right h S_pos.le]

theorem ceil_mul (x : ℕ) {y : ℕ} (hy : 0 < y) : x ≤ up x y * y := by
  have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((x+y-1)/y)) hy
  rw [Nat.succ_mul] at h
  unfold up
  omega

theorem upper_div (x : ℕ) {y : ℕ} (hy : 0 < y) : val x / val y ≤ val (up (x*S) y) := by
  rw [div_le_iff₀ (val_pos hy)]
  unfold val
  rw [div_mul_div_comm,div_le_div_iff₀ S_pos (mul_pos S_pos S_pos)]
  have h : (x:ℝ)*S ≤ (up (x*S) y:ℝ)*y := by exact_mod_cast ceil_mul (x*S) hy
  linarith only [mul_le_mul_of_nonneg_right h S_pos.le]

theorem upper_mul (x y : ℕ) : val x * val y ≤ val (up (x*y) S) := by
  unfold val
  rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos S_pos S_pos) S_pos]
  have h : (x:ℝ)*y ≤ (up (x*y) S:ℝ)*S := by exact_mod_cast ceil_mul (x*y) (show 0 < S by decide)
  linarith only [mul_le_mul_of_nonneg_right h S_pos.le]

theorem lower_mul (x y : ℕ) : val (x*y/S) ≤ val x * val y := by
  unfold val
  rw [div_mul_div_comm,div_le_div_iff₀ S_pos (mul_pos S_pos S_pos)]
  have h := floor_mul (x*y) S
  rw [Nat.cast_mul] at h
  linarith only [mul_le_mul_of_nonneg_right h S_pos.le]

theorem critical_bracket : val p ≤ P ∧ P ≤ val (p+1) := by
  have hs := endpoint
  have hpos := P_pos
  have h1 : 4*(val p)^2 < val p + 1 := by norm_num [val,p,S]
  have h2 : val (p+1)+1 < 4*(val (p+1))^2 := by norm_num [val,p,S]
  constructor
  · by_contra! h
    nlinarith [show 1/2 < P by nlinarith]
  · by_contra! h
    nlinarith [show 1/2 < val (p+1) by norm_num [val,p,S]]

theorem q_bracket : val q ≤ 1-P ∧ 1-P ≤ val (q+1) := by
  have h1 : val q + val (p+1) = 1 := by norm_num [val,p,q,S]
  have h2 : val (q+1) + val p = 1 := by norm_num [val,p,q,S]
  constructor <;> linarith [critical_bracket.1,critical_bracket.2]

theorem m_bracket : val m ≤ P^2 ∧ P^2 ≤ val mh := by
  rw [sq]
  constructor
  · exact (lower_mul p p).trans
      (mul_self_le_mul_self (val_nn _) critical_bracket.1)
  · exact (mul_self_le_mul_self P_pos.le critical_bracket.2).trans (upper_mul _ _)

theorem lower_power {e : Exp} {k t : ℕ} (he : 0 < e.b) (h : power k e t = true)
    {x : ℝ} (hx : val k ≤ x) : val t ≤ x^e.real :=
  (power_bounds he h).1.trans (Real.rpow_le_rpow (val_nn _) hx (by positivity))

theorem upper_power {e : Exp} {k t : ℕ} (he : 0 < e.b) (h : power k e t = true)
    {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ val k) : x^e.real ≤ val (t+1) := by
  apply (Real.rpow_le_rpow h0 hx (show 0 ≤ e.real by unfold Exp.real; positivity)).trans
  simpa only [val,Exp.real,Nat.cast_add,Nat.cast_one] using (power_bounds he h).2.le

def point (r : Row) := r.i*(S/32768)

theorem grid_round {B : Exp} {d : ℕ} {r : Row}
    (hb : 0 < B.b) (hg : grid B d r = true) :
    let s := val (point r)
    s < 1-P ∧ val r.R ≤ A P B.real s ∧ val r.U ≤ T P B.real s ∧
      T P B.real s ≤ val r.H := by
  simp only [grid,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hl,hr⟩,hh⟩,ht⟩,hu⟩,_⟩,_⟩,_⟩ := hg
  let i := point r
  have hi : i < q := hl
  have hi' : i ≤ S := hi.le.trans (by decide)
  have hs : val i < 1-P :=
    lt_of_lt_of_le (div_lt_div_of_pos_right (by exact_mod_cast hi) S_pos) q_bracket.1
  refine ⟨hs,lower_power hb hr ?_,lower_power hb hu ?_,?_⟩
  · apply (lower_div _ (show 0 < p+1 by decide)).trans
    change val (S-i) / val (p+1) ≤ (1-val i)/P
    rw [val_sub hi',val_S]
    exact div_le_div₀ (by linarith [P_pos]) le_rfl P_pos critical_bracket.2
  · exact (lower_div _ (show 0 < q+1 by decide)).trans
      (div_le_div₀ (val_nn _) le_rfl (sub_pos.mpr P_lt_one) q_bracket.2)
  change T P B.real (val i) ≤ val r.H
  have ht' : val i/(1-P) ≤ val (up (i*S) q) :=
    (div_le_div₀ (val_nn _) le_rfl (val_pos (show 0 < q by decide)) q_bracket.1).trans
      (upper_div _ (by decide))
  simpa only [T,Nat.sub_add_cancel hh] using upper_power hb ht
    (div_nonneg (val_nn i) (sub_pos.mpr P_lt_one).le) ht'

end
end FW.Cells
