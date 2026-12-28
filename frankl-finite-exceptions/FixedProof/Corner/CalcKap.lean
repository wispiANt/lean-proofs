module

public import FixedProof.Corner.CalcNr

@[expose] public section

/-! The kernel `kap x = F'(z + x) / W z`, `∫₀ˣ kap = (F (z + x) - F z) / W z`, with two `z`-derivatives. -/
open Finset Asymptotics Filter
namespace Corner

section
variable (t : ℕ) (W Φ Φ1 Φ2 : ℝ → ℝ) (z x : ℝ)
noncomputable def kap : ℝ := pf t W Φ (z + x) * (W (z + x) / W z)
noncomputable def kapx : ℝ := (pf1 t W Φ Φ1 (z + x) + pf t W Φ (z + x) * Φ (z + x)) * (W (z + x) / W z)
noncomputable def kapz : ℝ := (pf1 t W Φ Φ1 (z + x) + pf t W Φ (z + x) * (Φ (z + x) - Φ z)) * (W (z + x) / W z)
noncomputable def kapzz : ℝ := (pf2 t W Φ Φ1 Φ2 (z + x) + 2 * pf1 t W Φ Φ1 (z + x) * (Φ (z + x) - Φ z)
  + pf t W Φ (z + x) * (Φ1 (z + x) - Φ1 z) + pf t W Φ (z + x) * (Φ (z + x) - Φ z) ^ 2) * (W (z + x) / W z)
/-- `(F (z + x) - F z) / W z` and its `z`-derivatives -/
noncomputable def KK : ℝ := (lat t W (z + x) - lat t W z) / W z
noncomputable def KKz : ℝ := kap t W Φ z x - pf t W Φ z - Φ z * KK t W z x
noncomputable def KKzz : ℝ := kapz t W Φ Φ1 z x - pf1 t W Φ Φ1 z - Φ1 z * KK t W z x - Φ z * KKz t W Φ z x
end

/-- linear interpolation error for functions vanishing at `0` -/
theorem mvt0 {G k p p' : ℝ → ℝ} {E x : ℝ} (hG : ∀ u ∈ Set.Icc (0:ℝ) 1, HasDerivAt G (k u) u) (hp : ∀ u, HasDerivAt p (p' u) u)
    (G0 : G 0 = 0) (p0 : p 0 = 0) (hE : ∀ u ∈ Set.Icc (0:ℝ) 1, |k u - p' u| ≤ E) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |G x - p x| ≤ E * x := by
  have := (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => G u - p u)
    (f' := fun u => k u - p' u) (C := E) (fun u (hu : u ∈ Set.Icc 0 x) => ((hG u ⟨hu.1, hu.2.trans hx.2⟩).fun_sub (hp u)).hasDerivWithinAt)
    (fun u hu => by rw [Real.norm_eq_abs]; exact hE u ⟨hu.1, hu.2.trans hx.2⟩) (Set.left_mem_Icc.2 hx.1) (Set.right_mem_Icc.2 hx.1)
  simpa [G0, p0, Real.norm_eq_abs, abs_of_nonneg hx.1] using this

namespace Cf
variable {C : ℝ}

theorem h0 (c : Cf C) : 0 < c.h := c.S.h0
theorem w0 (c : Cf C) : 0 < c.w := c.S.w0
theorem he (c : Cf C) : c.h ≤ c.e := le_trans (by
  have := c.h0; have := c.w0
  rw [er]; have : (0:ℝ) < 1 / (c.w * c.h ^ 2) := by positivity
  linarith) c.ee
theorem e0 (c : Cf C) : 0 < c.e := c.h0.trans_le c.he
theorem wh (c : Cf C) : 1 / c.w ≤ c.e * c.h ^ 2 := by
  have := c.h0; have := c.w0
  have h1 : 1 / (c.w * c.h ^ 2) ≤ c.e := le_trans (by rw [er]; linarith) c.ee
  calc 1 / c.w = 1 / (c.w * c.h ^ 2) * c.h ^ 2 := by field_simp
    _ ≤ _ := by gcongr
theorem hx (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : c.z + x ∈ Set.Ioo (c.A + c.t + 1) c.B :=
  ⟨by linarith [h.1, c.z0.1], by linarith [h.2, c.z1.2]⟩
theorem hy (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : c.z + x ∈ Set.Ioo c.A c.B := c.S.mem_z (c.hx h)
theorem hz (c : Cf C) : c.z ∈ Set.Ioo c.A c.B := c.S.mem_z c.z0

theorem dlat (c : Cf C) {y : ℝ} (hy : y ∈ Set.Ioo (c.A + c.t + 1) c.B) :
    HasDerivAt (lat c.t c.W) (pf c.t c.W c.Φ y * c.W y) y := by
  have : HasDerivAt (fun y => ∑ l ∈ range (c.t + 1), c.W (y - l)) (∑ l ∈ range (c.t + 1), c.Φ (y - l) * c.W (y - l)) y :=
    HasDerivAt.fun_sum fun l hl => Sys.shift l (c.S.dW _ (c.S.mem_l hy (Nat.le_of_lt (mem_range.1 hl))))
  refine this.congr_deriv ?_
  rw [pf, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  have := (c.S.pos _ (c.S.mem_z hy)).ne'
  rw [om]; field_simp

theorem dKx (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : HasDerivAt (KK c.t c.W c.z) (kap c.t c.W c.Φ c.z x) x := by
  have h1 : HasDerivAt (fun x => lat c.t c.W (c.z + x)) _ x := (c.dlat (c.hx h)).comp_const_add c.z x
  refine ((h1.sub_const _).div_const _).congr_deriv ?_
  rw [kap]; ring

theorem dkx (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (kap c.t c.W c.Φ c.z) (kapx c.t c.W c.Φ c.Φ1 c.z x) x := by
  have h1 : HasDerivAt (fun x => pf c.t c.W c.Φ (c.z + x)) _ x := (c.S.dpf (c.hx h)).comp_const_add c.z x
  have h2 : HasDerivAt (fun x => c.W (c.z + x)) _ x := (c.S.dW _ (c.hy h)).comp_const_add c.z x
  refine (h1.fun_mul (h2.div_const (c.W c.z))).congr_deriv ?_
  rw [kapx]; ring

theorem dKzx (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (KKz c.t c.W c.Φ c.z) (kapz c.t c.W c.Φ c.Φ1 c.z x) x := by
  refine (((c.dkx h).sub_const _).fun_sub ((c.dKx h).const_mul (c.Φ c.z))).congr_deriv ?_
  rw [kapx, kapz, kap]; ring

theorem dkzx (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (kapz c.t c.W c.Φ c.Φ1 c.z) (kapzz c.t c.W c.Φ c.Φ1 c.Φ2 c.z x
      + c.Φ1 c.z * kap c.t c.W c.Φ c.z x + c.Φ c.z * kapz c.t c.W c.Φ c.Φ1 c.z x) x := by
  have h1 : HasDerivAt (fun x => pf c.t c.W c.Φ (c.z + x)) _ x := (c.S.dpf (c.hx h)).comp_const_add c.z x
  have h1' : HasDerivAt (fun x => pf1 c.t c.W c.Φ c.Φ1 (c.z + x)) _ x := (c.S.dpf1 (c.hx h)).comp_const_add c.z x
  have h2 : HasDerivAt (fun x => c.W (c.z + x)) _ x := (c.S.dW _ (c.hy h)).comp_const_add c.z x
  have h3 : HasDerivAt (fun x => c.Φ (c.z + x)) _ x := (c.S.d1 _ (c.hy h)).comp_const_add c.z x
  refine ((h1'.fun_add (h1.fun_mul (h3.sub_const (c.Φ c.z)))).fun_mul (h2.div_const (c.W c.z))).congr_deriv ?_
  rw [kapzz, kap, kapz]; ring

theorem dKzzx (c : Cf C) {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (KKzz c.t c.W c.Φ c.Φ1 c.z) (kapzz c.t c.W c.Φ c.Φ1 c.Φ2 c.z x) x := by
  refine ((((c.dkzx h).sub_const _).fun_sub ((c.dKx h).const_mul (c.Φ1 c.z))).fun_sub
    ((c.dKzx h).const_mul (c.Φ c.z))).congr_deriv ?_
  ring

theorem zeros (c : Cf C) : KK c.t c.W c.z 0 = 0 ∧ KKz c.t c.W c.Φ c.z 0 = 0 ∧ KKzz c.t c.W c.Φ c.Φ1 c.z 0 = 0 := by
  have h1 : KK c.t c.W c.z 0 = 0 := by simp [KK]
  have h0 : c.W c.z / c.W c.z = 1 := div_self (c.S.pos _ c.hz).ne'
  have h2 : KKz c.t c.W c.Φ c.z 0 = 0 := by rw [KKz, h1, kap, add_zero, h0]; ring
  refine ⟨h1, h2, ?_⟩
  rw [KKzz, h1, h2, kapz, add_zero, h0]; ring

/-- sizes of the kernel -/
theorem kap_near (C : ℝ) (hC : 1 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ ∀ c : Cf C, ∀ x ∈ Set.Icc (0:ℝ) 1,
    |kap c.t c.W c.Φ c.z x - (1 + (1 / 2 + x) * c.Φ c.z)| ≤ K * (c.e * c.h) ∧
    |kapx c.t c.W c.Φ c.Φ1 c.z x| ≤ K * c.h ∧
    |kapz c.t c.W c.Φ c.Φ1 c.z x - (1 / 2 + x) * c.Φ1 c.z| ≤ K * (c.e * (1 / c.w)) ∧
    |kapzz c.t c.W c.Φ c.Φ1 c.Φ2 c.z x - ((x ^ 2 + x + 1 / 6) * c.Φ1 c.z ^ 2 + (1 / 2 + x) * c.Φ2 c.z)|
      ≤ K * (c.e * (1 / c.w ^ 2)) := by
  let α := Cf C × Set.Icc (0:ℝ) 1
  obtain ⟨K0, hK0, H0⟩ := pf_first C hC
  obtain ⟨K1, hK1, H1⟩ := Sys.pf_bounds C hC
  have hC0 : 0 < C := by linarith
  let e : α → ℝ := fun i => i.1.e
  let h : α → ℝ := fun i => i.1.h
  let U : α → ℝ := fun i => 1 / i.1.w
  let x : α → ℝ := fun i => i.2
  let y : α → ℝ := fun i => i.1.z + i.2
  let R : α → ℝ := fun i => i.1.W (y i) / i.1.W i.1.z
  let F0 : α → ℝ := fun i => i.1.Φ i.1.z
  let F1 : α → ℝ := fun i => i.1.Φ1 i.1.z
  let F2 : α → ℝ := fun i => i.1.Φ2 i.1.z
  let p : α → ℝ := fun i => pf i.1.t i.1.W i.1.Φ (y i)
  let p1 : α → ℝ := fun i => pf1 i.1.t i.1.W i.1.Φ i.1.Φ1 (y i)
  let p2 : α → ℝ := fun i => pf2 i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.Φ2 (y i)
  let D : α → ℝ := fun i => i.1.Φ (y i) - i.1.Φ i.1.z
  let D1 : α → ℝ := fun i => i.1.Φ1 (y i) - i.1.Φ1 i.1.z
  have ep : ∀ i, 0 < e i := fun i => i.1.e0
  have hp : ∀ i, 0 < h i := fun i => i.1.h0
  have Up : ∀ i, 0 < U i := fun i => one_div_pos.2 i.1.w0
  have xp : ∀ i, 0 ≤ x i := fun i => i.2.2.1
  have x1 : ∀ i, x i ≤ 1 := fun i => i.2.2.2
  have e1 : ∀ i, e i ≤ 1 := fun i => i.1.e1
  have hle : ∀ i, h i ≤ e i := fun i => i.1.he
  have h1 : ∀ i, h i ≤ 1 := fun i => (hle i).trans (e1 i)
  have Uh : ∀ i, U i ≤ e i * h i ^ 2 := fun i => i.1.wh
  have Ueh : ∀ i, U i ≤ e i * h i := fun i => (Uh i).trans (by
    have := hp i; have := ep i; have := h1 i; gcongr; nlinarith)
  have Ue : ∀ i, U i ≤ e i := fun i => (Ueh i).trans (by have := ep i; have := h1 i; nlinarith)
  have h2e : ∀ i, h i ^ 2 ≤ e i * h i := fun i => by have := hp i; have := hle i; nlinarith
  have oU : ∀ i, |U i| = U i := fun i => abs_of_pos (Up i)
  have oh : ∀ i, |h i| = h i := fun i => abs_of_pos (hp i)
  have oe : ∀ i, |e i| = e i := fun i => abs_of_pos (ep i)
  have heO : e =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [oe]; simpa using e1 i
  have hxO : x =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [abs_of_nonneg (xp i)]; simpa using x1 i
  have xN : Nr e x x (fun _ => 1) := Nr.refl hxO
  have F0O : F0 =O[⊤] h := bO C fun i => by
    rw [oh]; have := i.1.S.lo _ i.1.hz; have q := i.1.S.hi _ i.1.hz
    rw [abs_of_nonneg ((div_nonneg i.1.h0.le hC0.le).trans this)]; exact q
  have divU : ∀ i : α, ∀ K, K / i.1.w = K * U i := fun i K => div_eq_mul_one_div _ _
  have divU2 : ∀ i : α, ∀ K, K / i.1.w ^ 2 = K * U i ^ 2 := fun i K => by
    show _ = K * (1 / i.1.w) ^ 2; rw [one_div_pow, ← div_eq_mul_one_div]
  have divU3 : ∀ i : α, ∀ K, K / i.1.w ^ 3 = K * U i ^ 3 := fun i K => by
    show _ = K * (1 / i.1.w) ^ 3; rw [one_div_pow, ← div_eq_mul_one_div]
  have F1O : F1 =O[⊤] U := bO C fun i => by rw [oU, ← divU]; exact i.1.S.b1 _ i.1.hz
  have F2O : F2 =O[⊤] fun i => U i ^ 2 := bO C fun i => by
    rw [abs_of_pos (pow_pos (Up i) 2), ← divU2]; exact i.1.S.b2 _ i.1.hz
  have mz : ∀ i : α, i.1.z ≤ y i := fun i => by show i.1.z ≤ i.1.z + i.2; linarith [xp i]
  have yz : ∀ i : α, y i - i.1.z = x i := fun i => by show i.1.z + i.2 - i.1.z = i.2; ring
  have hy : ∀ i : α, y i ∈ Set.Ioo i.1.A i.1.B := fun i => i.1.hy i.2.2
  have Dle : ∀ i, |D i| ≤ C * U i := fun i => by
    have := i.1.S.dPhi i.1.hz (hy i) (mz i)
    rw [yz, divU] at this
    exact this.trans (mul_le_of_le_one_right (by have := Up i; positivity) (x1 i))
  have D1le : ∀ i, |D1 i| ≤ C * U i ^ 2 := fun i => by
    have := i.1.S.dPhi1 i.1.hz (hy i) (mz i)
    rw [yz, divU2] at this
    exact this.trans (mul_le_of_le_one_right (by have := Up i; positivity) (x1 i))
  -- second order
  have DN : Nr e D (fun i => x i * F1 i) U := by
    refine ⟨bO C fun i => ?_, (hxO.mul F1O).congr_right fun i => one_mul _⟩
    have := i.1.S.mvt (f := fun u => i.1.Φ u - F1 i * u) (f' := fun u => i.1.Φ1 u - F1 i) (K := C * U i ^ 2)
      (fun u hu => by simpa using (i.1.S.d1 u hu).fun_sub ((hasDerivAt_id u).const_mul (F1 i))) i.1.hz (hy i)
      (fun u hu => by
        have := i.1.S.dPhi1 i.1.hz (y := u) ⟨by linarith [i.1.hz.1, hu.1], by linarith [(hy i).2, hu.2]⟩ hu.1
        rw [divU2] at this
        refine this.trans (mul_le_of_le_one_right (by have := Up i; positivity) ?_)
        have := yz i; linarith [x1 i, hu.2]) (mz i)
    rw [yz] at this
    have e2 : D i - x i * F1 i = i.1.Φ (y i) - F1 i * y i - (i.1.Φ i.1.z - F1 i * i.1.z) := by
      show i.1.Φ (y i) - i.1.Φ i.1.z - x i * F1 i = _; rw [← yz i]; ring
    rw [e2, abs_mul, oe, oU]
    refine this.trans ?_
    have a1 := Up i; have a2 := Ue i; have a3 := x1 i
    calc C * U i ^ 2 * x i ≤ C * U i ^ 2 * 1 := by gcongr
      _ = C * (U i * U i) := by ring
      _ ≤ _ := by gcongr
  have D1N : Nr e D1 (fun i => x i * F2 i) (fun i => U i ^ 2) := by
    refine ⟨bO C fun i => ?_, (hxO.mul F2O).congr_right fun i => one_mul _⟩
    have := i.1.S.mvt (f := fun u => i.1.Φ1 u - F2 i * u) (f' := fun u => i.1.Φ2 u - F2 i) (K := C * U i ^ 3)
      (fun u hu => by simpa using (i.1.S.d2 u hu).fun_sub ((hasDerivAt_id u).const_mul (F2 i))) i.1.hz (hy i)
      (fun u hu => by
        have := i.1.S.dPhi2 i.1.hz (y := u) ⟨by linarith [i.1.hz.1, hu.1], by linarith [(hy i).2, hu.2]⟩ hu.1
        rw [divU3] at this
        refine this.trans (mul_le_of_le_one_right (by have := Up i; positivity) ?_)
        have := yz i; linarith [x1 i, hu.2]) (mz i)
    rw [yz] at this
    have e2 : D1 i - x i * F2 i = i.1.Φ1 (y i) - F2 i * y i - (i.1.Φ1 i.1.z - F2 i * i.1.z) := by
      show i.1.Φ1 (y i) - i.1.Φ1 i.1.z - x i * F2 i = _; rw [← yz i]; ring
    have a1 := Up i; have a2 := Ue i; have a3 := x1 i
    rw [e2, abs_mul, oe, abs_of_pos (pow_pos a1 2)]
    refine this.trans ?_
    calc C * U i ^ 3 * x i ≤ C * U i ^ 3 * 1 := by gcongr
      _ = C * (U i * U i ^ 2) := by ring
      _ ≤ _ := by gcongr
  -- the ratio
  have R1 : ∀ i, |R i - (1 + x i * F0 i)| ≤ (2 * C + 4 * C ^ 2) * (e i * h i) := fun i => by
    have a1 := Up i; have a2 := Ueh i; have a3 := x1 i; have a4 := hp i; have a5 := h1 i; have a6 := ep i
    have q := i.1.S.log_quad i.1.hz (hy i) (mz i)
    rw [yz, divU] at q
    set L := Real.log (i.1.W (y i)) - Real.log (i.1.W i.1.z) with hL
    have eR : R i = Real.exp L := by
      rw [hL, Real.exp_sub, Real.exp_log (i.1.S.pos _ (hy i)), Real.exp_log (i.1.S.pos _ i.1.hz)]
    have q1 : |L - x i * F0 i| ≤ 2 * C * U i := by
      have : L - x i * F0 i = (L - i.1.Φ (y i) * x i) + x i * D i := by
        show _ = _ + x i * (i.1.Φ (y i) - i.1.Φ i.1.z); ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (xp i)]
      have b1 : C * U i * x i ^ 2 ≤ C * U i * 1 := by gcongr; exact pow_le_one₀ (xp i) a3
      have b2 : x i * |D i| ≤ 1 * (C * U i) := by gcongr; exact Dle i
      linarith
    have q2 : |x i * F0 i| ≤ C * h i := by
      have := i.1.S.lo _ i.1.hz; have q := i.1.S.hi _ i.1.hz
      rw [abs_mul, abs_of_nonneg (xp i), abs_of_nonneg ((div_nonneg i.1.h0.le hC0.le).trans this : 0 ≤ F0 i)]
      have p0 : 0 ≤ F0 i := (div_nonneg i.1.h0.le hC0.le).trans this
      calc x i * F0 i ≤ 1 * (C * h i) := mul_le_mul (x1 i) q p0 zero_le_one
        _ = _ := one_mul _
    have hs : 4 * C * h i ≤ 1 := i.1.small
    have q3 : |L| ≤ 2 * C * h i := by
      have : L = (L - x i * F0 i) + x i * F0 i := by ring
      rw [this]; refine (abs_add_le _ _).trans ?_
      have : 2 * C * U i ≤ C * h i := by
        have h3 : U i ≤ h i ^ 2 := (Uh i).trans (by have := e1 i; nlinarith [sq_nonneg (h i)])
        calc 2 * C * U i ≤ 2 * C * h i ^ 2 := by gcongr
          _ = (2 * h i) * (C * h i) := by ring
          _ ≤ 1 * (C * h i) := by gcongr; nlinarith
          _ = _ := one_mul _
      linarith
    have q4 := Real.abs_exp_sub_one_sub_id_le (x := L) (by linarith)
    have : R i - (1 + x i * F0 i) = (Real.exp L - 1 - L) + (L - x i * F0 i) := by rw [eR]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have q5 : L ^ 2 ≤ 4 * C ^ 2 * (e i * h i) := by
      calc L ^ 2 = |L| ^ 2 := (sq_abs L).symm
        _ ≤ (2 * C * h i) ^ 2 := by gcongr
        _ = 4 * C ^ 2 * h i ^ 2 := by ring
        _ ≤ _ := by gcongr; exact h2e i
    have q6 : 2 * C * U i ≤ 2 * C * (e i * h i) := by gcongr
    linarith
  have RO : (fun i => R i - (1 + x i * F0 i)) =O[⊤] fun i => e i * h i := bO _ fun i => by
    rw [abs_mul, oe, oh]; exact R1 i
  have hO1 : h =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [oh]; simpa using h1 i
  have hOe : h =O[⊤] e := bO 1 fun i => by rw [oh, oe, one_mul]; exact hle i
  have ehe : (fun i => e i * h i) =O[⊤] fun i => e i * 1 := (isBigO_refl e ⊤).mul hO1
  have one : (fun _ : α => (1:ℝ)) =O[⊤] fun _ => (1:ℝ) := isBigO_refl _ _
  have xF0 : (fun i => x i * F0 i) =O[⊤] h := (hxO.mul F0O).congr_right fun i => one_mul _
  have RN : Nr e R (fun _ => 1) (fun _ => 1) := by
    refine ⟨((RO.trans ehe).add ((xF0.trans hOe).congr_right fun i => (mul_one _).symm)).congr_left fun i => ?_, one⟩
    ring
  have pO : (fun i => p i - (1 + F0 i / 2)) =O[⊤] fun i => e i * h i := bO (K0 + C) fun i => by
    rw [abs_mul, oe, oh]
    have q := H0 i.1.h i.1.w i.1.t i.1.A i.1.B i.1.W i.1.Φ i.1.Φ1 i.1.Φ2 i.1.Φ3 i.1.S i.1.small (y i) (i.1.hx i.2.2)
    have e2 : p i - (1 + F0 i / 2) = (p i - (1 + i.1.Φ (y i) / 2)) + D i / 2 := by
      show _ = _ + (i.1.Φ (y i) - i.1.Φ i.1.z) / 2; show p i - (1 + i.1.Φ i.1.z / 2) = _; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have q1 := Dle i
    have q2 : C * U i ≤ C * (e i * h i) := by gcongr; exact Ueh i
    have q3 : K0 * h i ^ 2 ≤ K0 * (e i * h i) := by gcongr; exact h2e i
    have q4 : |p i - (1 + i.1.Φ (y i) / 2)| ≤ K0 * h i ^ 2 := q
    have q5 := abs_nonneg (D i)
    linarith
  have pN : Nr e p (fun _ => 1) (fun _ => 1) := by
    refine ⟨((pO.trans ehe).add ((((F0O.const_mul_left (1 / 2))).trans hOe).congr_right fun i => (mul_one _).symm)).congr_left
      fun i => ?_, one⟩
    ring
  have hE : ∀ i : α, er i.1.h i.1.w ≤ e i := fun i => i.1.ee
  have p1N : Nr e p1 (fun i => 1 / 2 * F1 i) U := by
    refine ⟨bO (K1 + C) fun i => ?_, F1O.const_mul_left _⟩
    have q := (H1 i.1.h i.1.w i.1.t i.1.A i.1.B i.1.W i.1.Φ i.1.Φ1 i.1.Φ2 i.1.Φ3 i.1.S i.1.small (y i) (i.1.hx i.2.2)).2.1
    rw [div_eq_mul_one_div (er _ _)] at q
    have a1 := Up i; have a2 := Ue i
    have e2 : p1 i - 1 / 2 * F1 i = (p1 i - i.1.Φ1 (y i) / 2) + D1 i / 2 := by
      show p1 i - 1 / 2 * i.1.Φ1 i.1.z = _ + (i.1.Φ1 (y i) - i.1.Φ1 i.1.z) / 2; ring
    rw [e2, abs_mul, oe, oU]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]
    have q1 := D1le i
    have q2 : C * U i ^ 2 ≤ C * (e i * U i) := by rw [sq]; gcongr
    have q3 : K1 * (er i.1.h i.1.w * U i) ≤ K1 * (e i * U i) := by gcongr; exact hE i
    have q4 : |p1 i - i.1.Φ1 (y i) / 2| ≤ K1 * (er i.1.h i.1.w * U i) := q
    have q5 := abs_nonneg (D1 i)
    linarith
  have p2N : Nr e p2 (fun i => 1 / 2 * F2 i + 1 / 6 * F1 i ^ 2) (fun i => U i ^ 2) := by
    refine ⟨bO (K1 + C + C ^ 2) fun i => ?_, (F2O.const_mul_left _).add ((F1O.pow 2).const_mul_left _)⟩
    have q := (H1 i.1.h i.1.w i.1.t i.1.A i.1.B i.1.W i.1.Φ i.1.Φ1 i.1.Φ2 i.1.Φ3 i.1.S i.1.small (y i) (i.1.hx i.2.2)).2.2
    rw [divU2] at q
    have a1 := Up i; have a2 := Ue i; have a3 := ep i
    have q0 : |i.1.Φ2 (y i) - F2 i| ≤ C * U i ^ 3 := by
      have := i.1.S.dPhi2 i.1.hz (hy i) (mz i)
      rw [yz, divU3] at this
      exact this.trans (mul_le_of_le_one_right (by positivity) (x1 i))
    have e2 : p2 i - (1 / 2 * F2 i + 1 / 6 * F1 i ^ 2) = (p2 i - (i.1.Φ2 (y i) / 2 + i.1.Φ1 (y i) ^ 2 / 6))
        + (i.1.Φ2 (y i) - F2 i) / 2 + D1 i * (i.1.Φ1 (y i) + F1 i) / 6 := by
      show _ = _ + _ + (i.1.Φ1 (y i) - i.1.Φ1 i.1.z) * (i.1.Φ1 (y i) + i.1.Φ1 i.1.z) / 6
      show p2 i - (1 / 2 * F2 i + 1 / 6 * i.1.Φ1 i.1.z ^ 2) = _; ring
    rw [e2, abs_mul, oe, abs_of_pos (pow_pos a1 2)]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_div, abs_two, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have s1 : |i.1.Φ1 (y i) + F1 i| ≤ 2 * C * U i := by
      have b1 := i.1.S.b1 _ (hy i); have b2 := i.1.S.b1 _ i.1.hz
      rw [divU] at b1 b2
      refine (abs_add_le _ _).trans ?_
      have : |F1 i| ≤ C * U i := b2
      linarith
    have q1 : |D1 i| * |i.1.Φ1 (y i) + F1 i| ≤ C * U i ^ 2 * (2 * C * U i) := by gcongr; exact D1le i
    have q3 : K1 * er i.1.h i.1.w * U i ^ 2 ≤ K1 * e i * U i ^ 2 := by gcongr; exact hE i
    have q4 : |p2 i - (i.1.Φ2 (y i) / 2 + i.1.Φ1 (y i) ^ 2 / 6)| ≤ K1 * (er i.1.h i.1.w * U i ^ 2) := q
    have q5 : U i ^ 3 ≤ e i * U i ^ 2 := by
      have : U i ^ 3 = U i * U i ^ 2 := by ring
      rw [this]; gcongr
    have q6 := mul_le_mul_of_nonneg_left q5 hC0.le
    have q7 := mul_le_mul_of_nonneg_left q5 (sq_nonneg C)
    have q8 : 0 ≤ C * (e i * U i ^ 2) := by positivity
    have q9 : 0 ≤ C ^ 2 * (e i * U i ^ 2) := by positivity
    nlinarith
  -- assembling
  have cc : ∀ r : ℝ, Nr e (fun _ => r) (fun _ => r) (fun _ => 1) := fun r => Nr.refl (bO |r| fun i => by simp)
  have kzN : Nr e (fun i => kapz i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z i.2) (fun i => (1 / 2 + x i) * F1 i) U :=
    ((p1N.add ((pN.mul heO DN).congr (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _))).mul heO RN).congr
      (fun i => rfl) (fun i => by ring) (fun i => mul_one _)
  have kzzN : Nr e (fun i => kapzz i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.Φ2 i.1.z i.2)
      (fun i => (x i ^ 2 + x i + 1 / 6) * F1 i ^ 2 + (1 / 2 + x i) * F2 i) (fun i => U i ^ 2) := by
    have m1 := (((cc 2).mul heO p1N).mul heO DN).congr (t := fun i => U i ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    have m2 := (pN.mul heO D1N).congr (t := fun i => U i ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    have m3 := (pN.mul heO (DN.mul heO DN)).congr (t := fun i => U i ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    refine ((((p2N.add m1).add m2).add m3).mul heO RN).congr (fun i => ?_) (fun i => by ring) (fun i => mul_one _)
    show _ = (p2 i + 2 * p1 i * D i + p i * D1 i + p i * D i ^ 2) * R i
    ring
  have kO : (fun i => kap i.1.t i.1.W i.1.Φ i.1.z i.2 - (1 + (1 / 2 + x i) * F0 i)) =O[⊤] fun i => e i * h i := by
    have RB := RN.big heO
    have b1 := (pO.mul RB).congr_right (g₂ := fun i => e i * h i) fun i => mul_one _
    have o2 : (fun i => 1 + F0 i / 2) =O[⊤] fun _ => (1:ℝ) :=
      one.add (((F0O.trans hO1).const_mul_left (1 / 2)).congr_left fun i => by ring)
    have b2 := (o2.mul RO).congr_right (g₂ := fun i => e i * h i) fun i => one_mul _
    have b3 : (fun i => F0 i / 2 * (x i * F0 i)) =O[⊤] fun i => e i * h i :=
      ((((F0O.trans hOe).mul xF0).const_mul_left (1 / 2))).congr_left fun i => by ring
    refine ((b1.add b2).add b3).congr_left fun i => ?_
    show _ = p i * R i - _
    ring
  have kxO : (fun i => kapx i.1.t i.1.W i.1.Φ i.1.Φ1 i.1.z i.2) =O[⊤] h := by
    have UO : U =O[⊤] h := bO 1 fun i => by
      rw [oU, oh, one_mul]; exact (Ueh i).trans (by have := e1 i; have := hp i; nlinarith)
    have b1 := (p1N.big heO).trans UO
    have b2 : (fun i => i.1.Φ (y i)) =O[⊤] h := ((((DN.big heO).trans UO)).add F0O).congr_left fun i => by
      show i.1.Φ (y i) - i.1.Φ i.1.z + i.1.Φ i.1.z = _; ring
    have b3 := ((pN.big heO).mul b2).congr_right (g₂ := h) fun i => one_mul _
    exact ((b1.add b3).mul (RN.big heO)).congr_right fun i => mul_one _
  obtain ⟨M1, m1, G1⟩ := bO' kO
  obtain ⟨M2, m2, G2⟩ := bO' kxO
  obtain ⟨M3, m3, G3⟩ := bO' kzN.1
  obtain ⟨M4, m4, G4⟩ := bO' kzzN.1
  refine ⟨1 + M1 + M2 + M3 + M4, by linarith, fun c u hu => ?_⟩
  let i : α := (c, ⟨u, hu⟩)
  have a1 : 0 < c.e := c.e0
  have a2 := c.h0
  have a3 : 0 < 1 / c.w := one_div_pos.2 c.w0
  have g1 := G1 i; have g2 := G2 i; have g3 := G3 i; have g4 := G4 i
  rw [abs_of_pos (mul_pos (ep i) (hp i))] at g1
  rw [oh] at g2
  rw [abs_of_pos (mul_pos (ep i) (Up i))] at g3
  rw [abs_of_pos (mul_pos (ep i) (pow_pos (Up i) 2))] at g4
  refine ⟨g1.trans ?_, g2.trans ?_, g3.trans ?_, g4.trans ?_⟩
  · show M1 * (c.e * c.h) ≤ _; gcongr; linarith
  · show M2 * c.h ≤ _; gcongr; linarith
  · show M3 * (c.e * (1 / c.w)) ≤ _; gcongr; linarith
  · show M4 * (c.e * (1 / c.w) ^ 2) ≤ _; rw [one_div_pow]; gcongr; linarith

end Cf
end Corner
