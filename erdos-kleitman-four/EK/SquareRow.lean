module

public import EK.SquareBound
public import EK.RefinedRow

@[expose] public section


open Finset EMC EK.Finite
noncomputable section
namespace EK.Square
variable {k : ℕ} {F : Family k} {v : Row} {y : ℚ}

def params (k : ℕ) (v : Row) : Params :=
  ⟨v.M,v.B,v.J,v.l,v.tau,v.W,v.C,GlobalSpec.d k, gamma k, 3/5,(k:ℝ)/(k+1)⟩

private def safe (xs : List Row) : Bool := xs.all fun r => decide (r.M*r.M ≠ 1 ∧ 0 < r.B)

private lemma safe_all : safe group0 ∧ safe group1 ∧ safe group2 ∧
    safe group3 ∧ safe group4 ∧ safe group5 := by decide +kernel

lemma safe_row (hv : v ∈ rows k y) : v.M*v.M ≠ 1 ∧ 0 < v.B := by
  have h : safe (rows k y) := by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := safe_all
    unfold rows
    split_ifs <;> assumption
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

def slope (v : Row) :=
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  (1-q)*(v.l+2*v.B*v.tau)+sig*v.J

def z2 (k : ℚ) (v : Row) :=
  let q := -2*v.M/(1+v.M*v.M)
  let A2 := 3/5*(1-q)*v.B
  A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))

def z1 (k : ℚ) (v : Row) :=
  let q := -2*v.M/(1+v.M*v.M)
  let A2 := 3/5*(1-q)*v.B
  (-(slope v*k/(k+1)-2*v.tau*A2)/3)

def heightQ (k : ℚ) (v : Row) :=
  (z1 k v-2*v.r*z2 k v)/(2*(v.r^2-v.U*v.r+v.F)*(v.U-2*v.r))

def intercept (k : ℚ) (v : Row) :=
  z2 k v*v.r^2-z1 k v*v.r-heightQ k v*(v.r^2-v.U*v.r+v.F)^2
lemma slope_cast : (slope v : ℝ) = (params k v).R := by
  unfold slope Params.R Params.Q Params.σ params
  push_cast
  simp [sq]

lemma z2_cast : (z2 k v : ℝ) = (params k v).z₂ k := by
  unfold z2 Params.z₂ Params.A₂ Params.Q params V
  push_cast
  simp [sq]

lemma z1_cast : (z1 k v : ℝ) = (params k v).z₁ := by
  unfold z1 Params.z₁ Params.A₁ Params.A₂
  push_cast
  rw [slope_cast (k := k)]
  simp only [Params.Q, params, sq]
  ring

set_option maxHeartbeats 800000 in
lemma row_valid (hk : 4 ≤ k) (hv : v ∈ rows k y) (hsig : signs k (g k y) v = true) :
    (params k v).Valid ∧ 0 ≤ (heightQ k v : ℝ) := by
  have cert := of_decide_eq_true hsig
  have hr : 0 < slope v := cert.1
  have hh : 0 < heightQ k v := cert.2.2.1
  obtain ⟨hs,hb⟩ := safe_row hv
  refine ⟨⟨?_,?_,?_,?_,by change (0:ℝ) ≤ 3/5; norm_num⟩, (Rat.cast_pos.mpr hh).le⟩
  · have h : (v.M:ℝ)*v.M ≠ 1 := by exact_mod_cast hs
    unfold Params.σ
    exact div_ne_zero (sub_ne_zero.mpr (by simpa only [params,sq] using Ne.symm h))
      (by positivity)
  · exact Rat.cast_pos.mpr hb
  · change 0 ≤ (gamma k : ℝ)
    have h : 1 ≤ E k := by
      unfold E
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < k))]
      have hp : (0:ℚ) ≤ k := by positivity
      linarith
    exact Rat.cast_nonneg.mpr (mul_nonneg (by linarith : 0 ≤ E k) (sub_nonneg.mpr h))
  · rw [← slope_cast]
    exact (Rat.cast_pos.mpr hr).le

set_option maxHeartbeats 800000 in
theorem row_bound (hk : 4 ≤ k) (hf : NoFour F) (hs : Shifted F)
    (hy : ∀ X ∈ layer k univ, 0 ≤ Slope.Y F X)
    (hv : v ∈ rows k y) (hsig : signs k (g k y) v = true) :
    let a := density F k
    let m := a - (E k : ℝ)*Counting.two k k (Counting.pair F)
    let w := moment F k 2
    0 ≤ (params k v).bound (GlobalSpec.B₂ k a m w) (1-(E k : ℝ)*a) a m w
      (moment F k 3) (moment F k 4)
      (correctionBound F (params k v) (intercept k v) (heightQ k v) v.U v.F) := by
  obtain ⟨hp,hh⟩ := row_valid hk hv hsig
  refine bound_nonneg hk hf hs _ hp rfl rfl rfl le_rfl hh ?_ hy
  rw [← z2_cast, ← z1_cast]
  exact (Refined.row hsig).1

end EK.Square
