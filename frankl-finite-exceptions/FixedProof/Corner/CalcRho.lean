module

public import FixedProof.Corner.CalcRec

@[expose] public section

/-! Values of `Rs`, `Rs1`, `Rs2` in the window: a `Sol` for the radius after one more label. -/
open Finset Asymptotics Filter
namespace Corner

/-- a rank in the window at width `s + 1` -/
structure Hc (r : ℕ) (K : ℝ) where
  (P : Dat r) (s : ℕ) (D z : ℝ)
  wf : WF K P (s + 1) D
  hz : |z - P.x (s + 1)| ≤ 4 * P.et * P.t

namespace Hc
variable {r : ℕ} {K : ℝ}
theorem K1 (c : Hc r K) : 1 ≤ K := c.wf.S.C1
theorem r3 (c : Hc r K) : (3:ℝ) ≤ r := by exact_mod_cast c.P.r3
theorem h0 (c : Hc r K) : 0 < c.P.h := c.wf.S.h0
theorem w0 (c : Hc r K) : 0 < c.P.w := c.wf.S.w0
theorem e1 (c : Hc r K) : c.P.et ≤ 1 := by
  have := c.wf.er2; have := c.K1; have := c.wf.e0; nlinarith
theorem sn (c : Hc r K) : c.s < c.P.n := by have := c.wf.mn; omega
theorem Ns (c : Hc r K) : (c.P.n : ℝ) - c.s = ((c.P.n - (c.s + 1) : ℕ) : ℝ) + 1 := by
  rw [c.wf.cN]; push_cast; ring
theorem N0 (c : Hc r K) : 0 < ((c.P.n - (c.s + 1) : ℕ) : ℝ) := by have := c.wf.N2; have := c.w0; linarith
theorem m0 (c : Hc r K) : 0 < ((c.s + 1 : ℕ) : ℝ) := by have := c.wf.m2; have := c.w0; linarith
theorem hz6 (c : Hc r K) {y : ℝ} (hy : |y - c.z| ≤ 2) : |y - c.P.x (c.s + 1)| ≤ 6 * c.P.et * c.P.t := by
  have e : y - c.P.x (c.s + 1) = (y - c.z) + (c.z - c.P.x (c.s + 1)) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have := c.hz; have := c.wf.eb; linarith
theorem mem (c : Hc r K) {y : ℝ} (hy : |y - c.z| ≤ 2) :
    y ∈ Set.Ioo (c.P.x (c.s + 1) - 3 * c.P.t + c.P.t + 1) (c.P.x (c.s + 1) + c.P.t / (16 * r)) := c.wf.mem y (c.hz6 hy)

/-- the configuration with relative error `K η` -/
noncomputable def cf (c : Hc r K) : Cf K where
  h := c.P.h
  w := c.P.w
  e := K * c.P.et
  t := c.P.t
  A := c.P.x (c.s + 1) - 3 * c.P.t
  B := c.P.x (c.s + 1) + c.P.t / (16 * r)
  W := c.P.W (c.s + 1) c.D
  Φ := f0 (c.s + 1) (c.P.n - (c.s + 1) : ℕ) c.D
  Φ1 := f1 (c.s + 1) (c.P.n - (c.s + 1) : ℕ) c.D
  Φ2 := f2 (c.s + 1) (c.P.n - (c.s + 1) : ℕ) c.D
  Φ3 := f3 (c.s + 1) (c.P.n - (c.s + 1) : ℕ) c.D
  z := c.z
  S := c.wf.S
  small := c.wf.small
  e1 := c.wf.er2
  ee := c.wf.er1
  z0 := c.mem (by simp)
  z1 := c.mem (by simp)

theorem hs (c : Hc r K) : 400 * r * c.P.h ≤ 1 := by
  have := c.wf.small; have := c.wf.kr; have := c.h0; nlinarith

theorem iN (c : Hc r K) : 1 / ((c.P.n - (c.s + 1) : ℕ) : ℝ) ≤ 2 * (1 / c.P.w) := by
  calc _ ≤ 1 / (c.P.w / 2) := one_div_le_one_div_of_le (by have := c.w0; linarith) c.wf.N2
    _ = _ := by field_simp
theorem im (c : Hc r K) : 1 / ((c.s + 1 : ℕ) : ℝ) ≤ 2 * (1 / c.P.w) := by
  calc _ ≤ 1 / (c.P.w / 2) := one_div_le_one_div_of_le (by have := c.w0; linarith) c.wf.m2
    _ = _ := by field_simp

/-- `α`, `β` of the recurrence -/
noncomputable def al (c : Hc r K) : ℝ := 1 / ((c.s + 1 : ℕ) : ℝ)
noncomputable def be (c : Hc r K) : ℝ := 1 / ((c.P.n : ℝ) - c.s)
noncomputable def be' (c : Hc r K) : ℝ := 1 / ((c.P.n - (c.s + 1) : ℕ) : ℝ)

theorem be_eq (c : Hc r K) : c.be = c.be' - c.be * c.be' := by
  have h1 := c.N0
  rw [be, be', c.Ns]; field_simp; ring
theorem be0 (c : Hc r K) : 0 < c.be := by have := c.N0; rw [be, c.Ns]; positivity
theorem be'0 (c : Hc r K) : 0 < c.be' := by have := c.N0; rw [be']; positivity
theorem al0 (c : Hc r K) : 0 < c.al := by have := c.m0; rw [al]; positivity
theorem be_le (c : Hc r K) : c.be ≤ 2 * (1 / c.P.w) := by
  refine le_trans ?_ c.iN
  rw [be, c.Ns]; exact one_div_le_one_div_of_le c.N0 (by linarith)

/-- `b` and `1 - b` on the whole range of the lattice sum, `α z` is bounded -/
theorem bb (c : Hc r K) {y : ℝ} (h1 : c.z - (c.P.t + 2) ≤ y) (h2 : y ≤ c.z + 2) :
    |c.be * (c.D - y)| ≤ 1 / 2 ∧ |1 - c.al * y| ≤ 2 := by
  have r3 := c.r3; have h0 := c.h0; have w0 := c.w0; have hs := c.hs; have N0 := c.N0; have m0 := c.m0
  have t0 : (0:ℝ) ≤ c.P.t := Nat.cast_nonneg _
  have t1 : (1:ℝ) ≤ c.P.t := by have := c.P.t3; exact_mod_cast (by omega : 1 ≤ c.P.t)
  obtain ⟨va, vb⟩ := c.wf.va c.z (c.hz6 (by simp))
  have eh : K * (c.P.et * c.P.h) ≤ c.P.h := by
    calc _ = K * c.P.et * c.P.h := by ring
      _ ≤ 1 * c.P.h := by gcongr; exact c.wf.er2
      _ = _ := one_mul _
  have va := abs_le.1 (va.trans eh); have vb := abs_le.1 (vb.trans eh)
  have q0 : (0:ℝ) < 1 / r := by positivity
  have q3 : (1:ℝ) / r ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  have rh : r * c.P.h ≤ 1 / 400 := by linarith
  have h3 : c.P.h ≤ 1 / 1200 := by nlinarith
  have tw : ∀ X : ℝ, 1 / X ≤ 2 * (1 / c.P.w) → 0 < X → (c.P.t + 2) * (1 / X) ≤ 3 / 100 := fun X hX hX0 => by
    have h5 : c.P.t * (1 / c.P.w) ≤ 2 * r * c.P.h := by
      rw [mul_one_div, div_le_iff₀ w0]; linarith [c.wf.thi]
    calc _ ≤ (3 * c.P.t) * (2 * (1 / c.P.w)) := by gcongr; linarith
      _ = 6 * (c.P.t * (1 / c.P.w)) := by ring
      _ ≤ 6 * (2 * r * c.P.h) := by gcongr
      _ ≤ _ := by linarith
  have tN := tw _ c.iN N0; have tm := tw _ c.im m0
  have pos : ∀ X : ℝ, 0 < X → (c.P.t + 2) * (1 / X) ≤ 3 / 100 → |(y - c.z) * (1 / X)| ≤ 3 / 100 := fun X hX h => by
    have i0 : 0 < 1 / X := by positivity
    rw [abs_mul, abs_of_pos i0]; refine le_trans ?_ h
    gcongr; rw [abs_le]; constructor <;> linarith
  have pN := abs_le.1 (pos _ N0 tN); have pm := abs_le.1 (pos _ m0 tm)
  constructor
  · have e : c.be * (c.D - y) = ((c.D - c.z) / ((c.P.n - (c.s + 1) : ℕ) : ℝ) - (y - c.z) * (1 / ((c.P.n - (c.s + 1) : ℕ) : ℝ)))
        * (c.be / c.be') := by
      have := c.N0; have h5 : (((c.P.n - (c.s + 1) : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      rw [be, be', c.Ns]; field_simp; ring
    have f1 : 0 < c.be / c.be' := div_pos c.be0 c.be'0
    have f2 : c.be / c.be' ≤ 1 := by
      rw [div_le_one c.be'0, be, be', c.Ns]; exact one_div_le_one_div_of_le c.N0 (by linarith)
    rw [e, abs_mul, abs_of_pos f1]
    refine (mul_le_of_le_one_right (abs_nonneg _) f2).trans ?_
    rw [abs_le]; constructor <;> linarith
  · have e : c.al * y = c.z / ((c.s + 1 : ℕ) : ℝ) + (y - c.z) * (1 / ((c.s + 1 : ℕ) : ℝ)) := by rw [al]; ring
    rw [e, abs_le]; constructor <;> linarith

theorem ob (c : Hc r K) {y : ℝ} (h1 : c.z - (c.P.t + 2) ≤ y) (h2 : y ≤ c.z + 2) : 1 / 2 ≤ 1 - c.be * (c.D - y) := by
  have := (abs_le.1 (c.bb h1 h2).1).2; linarith

set_option maxHeartbeats 1000000 in
/-- sizes -/
theorem Rs_near (r : ℕ) (K : ℝ) (hK : 1 ≤ K) : ∃ E : ℝ, 1 ≤ E ∧ ∀ c : Hc r K,
    |Rs c.P.t (c.P.W (c.s + 1) c.D) c.al c.be c.D c.z - 1 / r - 1 / r * (1 + 1 / r) / 2 * c.cf.Φ c.z| ≤ E * (c.cf.e * c.P.h) ∧
    |Rs1 c.P.t (c.P.W (c.s + 1) c.D) c.cf.Φ c.al c.be c.D c.z + (c.al * (1 / r) + c.be') / (1 - 1 / r)| ≤ E * (c.cf.e * (1 / c.P.w)) ∧
    |Rs2 c.P.t (c.P.W (c.s + 1) c.D) c.cf.Φ c.cf.Φ1 c.al c.be c.D c.z - 2 * c.be' * (c.al + c.be') / (1 - 1 / r) ^ 2|
      ≤ E * (c.cf.e * (1 / c.P.w ^ 2)) := by
  let α := Hc r K
  have K0 : 0 < K := by linarith
  let e : α → ℝ := fun c => K * c.P.et
  let h : α → ℝ := fun c => c.P.h
  let U : α → ℝ := fun c => 1 / c.P.w
  let q : ℝ := 1 / r
  let u0 : ℝ := (1 - q)⁻¹
  let a : α → ℝ := fun c => c.al * c.z
  let b : α → ℝ := fun c => c.be * (c.D - c.z)
  let u : α → ℝ := fun c => (1 - c.be * (c.D - c.z))⁻¹
  let F : α → ℝ := fun c => c.cf.Φ c.z
  let z' : α → ℝ := fun c => c.z - (c.P.t + 1 : ℕ)
  let o : α → ℝ := fun c => om (c.P.W (c.s + 1) c.D) c.z (c.P.t + 1)
  let L : α → ℝ := fun c => dl c.cf.Φ c.z (c.P.t + 1)
  let L1 : α → ℝ := fun c => dl c.cf.Φ1 c.z (c.P.t + 1)
  by_cases hr : 3 ≤ r
  swap
  · exact ⟨1, le_rfl, fun c => absurd c.P.r3 hr⟩
  have r3 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0:ℝ) < r := by linarith
  have q0 : 0 < q := by positivity
  have q3 : q ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) r3
  have qn : q ≠ 0 := q0.ne'
  have q1 : 1 - q ≠ 0 := by linarith
  have ep : ∀ c, 0 < e c := fun c => mul_pos K0 c.wf.e0
  have hp : ∀ c, 0 < h c := fun c => c.h0
  have Up : ∀ c, 0 < U c := fun c => one_div_pos.2 c.w0
  have e1 : ∀ c, e c ≤ 1 := fun c => c.wf.er2
  have hle : ∀ c, h c ≤ e c := fun c => c.cf.he
  have h1 : ∀ c, h c ≤ 1 := fun c => (hle c).trans (e1 c)
  have Uh2 : ∀ c, U c ≤ e c * h c ^ 2 := fun c => c.cf.wh
  have Uh : ∀ c, U c ≤ e c * h c := fun c => (Uh2 c).trans (by
    have := hp c; have := ep c; have := h1 c; gcongr; nlinarith)
  have Ue : ∀ c, U c ≤ e c := fun c => (Uh c).trans (by have := ep c; have := h1 c; nlinarith)
  have U1 : ∀ c, U c ≤ 1 := fun c => (Ue c).trans (e1 c)
  have oU : ∀ i, |U i| = U i := fun i => abs_of_pos (Up i)
  have oh : ∀ i, |h i| = h i := fun i => abs_of_pos (hp i)
  have oe : ∀ i, |e i| = e i := fun i => abs_of_pos (ep i)
  have heO : e =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [oe]; simpa using e1 i
  have hOe : h =O[⊤] fun i => e i * 1 := bO 1 fun i => by rw [oh, mul_one, oe, one_mul]; exact hle i
  have hO1 : h =O[⊤] fun _ => (1:ℝ) := bO 1 fun i => by rw [oh]; simpa using h1 i
  have hhO : h =O[⊤] h := isBigO_refl _ _
  have cc : ∀ r : ℝ, Nr e (fun _ => r) (fun _ => r) (fun _ => 1) := fun r => Nr.refl (bO |r| fun i => by simp)
  have UeU : (fun c => U c ^ 2) =O[⊤] fun c => e c * U c := bO 1 fun i => by
    rw [abs_of_pos (pow_pos (Up i) 2), abs_of_pos (mul_pos (ep i) (Up i)), one_mul, sq]
    exact mul_le_mul_of_nonneg_right (Ue i) (Up i).le
  have UeU2 : (fun c => U c ^ 3) =O[⊤] fun c => e c * U c ^ 2 := bO 1 fun i => by
    rw [abs_of_pos (pow_pos (Up i) 3), abs_of_pos (mul_pos (ep i) (pow_pos (Up i) 2)), one_mul, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (Ue i) (pow_pos (Up i) 2).le
  have U3 : (fun c => U c ^ 3) =O[⊤] fun c => e c * U c := bO 1 fun i => by
    rw [abs_of_pos (pow_pos (Up i) 3), abs_of_pos (mul_pos (ep i) (Up i)), one_mul]
    calc U i ^ 3 = U i * U i * U i := by ring
      _ ≤ e i * 1 * U i := by have := Up i; have := ep i; gcongr; exact Ue i; exact U1 i
      _ = _ := by ring
  have U3h : (fun c => U c ^ 3) =O[⊤] fun c => e c * h c := bO 1 fun i => by
    rw [abs_of_pos (pow_pos (Up i) 3), abs_of_pos (mul_pos (ep i) (hp i)), one_mul]
    calc U i ^ 3 = U i * (U i * U i) := by ring
      _ ≤ e i * h i * (1 * 1) := by have := Up i; have := ep i; have := hp i; gcongr; exact Uh i; exact U1 i; exact U1 i
      _ = _ := by ring
  have alO : (fun c : α => c.al) =O[⊤] U := bO 2 fun c => by rw [abs_of_pos c.al0, oU]; exact c.im
  have beO : (fun c : α => c.be) =O[⊤] U := bO 2 fun c => by rw [abs_of_pos c.be0, oU]; exact c.be_le
  have be'O : (fun c : α => c.be') =O[⊤] U := bO 2 fun c => by rw [abs_of_pos c.be'0, oU]; exact c.iN
  have alN : Nr e (fun c : α => c.al) (fun c => c.al) U := Nr.refl alO
  have beN : Nr e (fun c : α => c.be) (fun c => c.be') U := by
    refine ⟨?_, be'O⟩
    refine (((beO.mul be'O).neg_left).congr_right (fun c => (sq (U c)).symm) |>.trans UeU).congr_left fun c => ?_
    have := c.be_eq; linarith
  -- `a`, `b`
  have dA : Nr e (fun c => a c - q) (fun c => -h c) h := by
    refine ⟨bO 1 fun c => ?_, hhO.neg_left⟩
    rw [abs_mul, oe, oh, one_mul]
    have := (c.wf.va c.z (c.hz6 (by simp))).1
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; show c.al * c.z - 1 / r - -c.P.h = _; rw [al]; ring
    · show _ = K * c.P.et * c.P.h; ring
  have dB : Nr e (fun c => b c - q) h h := by
    refine ⟨bO 2 fun c => ?_, hhO⟩
    rw [abs_mul, oe, oh]
    have h5 := (c.wf.va c.z (c.hz6 (by simp))).2
    have h6 := (c.bb (y := c.z) (by have : (0:ℝ) ≤ c.P.t := Nat.cast_nonneg _
                                    linarith) (by linarith)).1
    have h7 : c.be * (c.D - c.z) = (c.D - c.z) / ((c.P.n - (c.s + 1) : ℕ) : ℝ) - c.be * (c.D - c.z) * c.be' := by
      have h8 := c.be_eq
      have h9 : (c.D - c.z) / ((c.P.n - (c.s + 1) : ℕ) : ℝ) = (c.D - c.z) * c.be' := by rw [be']; ring
      rw [h9]; linear_combination (c.D - c.z) * h8
    have h10 : b c - q - h c = ((c.D - c.z) / ((c.P.n - (c.s + 1) : ℕ) : ℝ) - (1 / r + c.P.h)) - c.be * (c.D - c.z) * c.be' := by
      show c.be * (c.D - c.z) - 1 / r - c.P.h = _; linear_combination h7
    rw [h10]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul _ c.be', abs_of_pos c.be'0]
    have h11 : |c.be * (c.D - c.z)| * c.be' ≤ 1 / 2 * (2 * U c) := by gcongr; exact c.be'0.le; exact c.iN
    have h12 := Uh c
    have h13 : K * (c.P.et * c.P.h) = e c * h c := by show _ = K * c.P.et * c.P.h; ring
    linarith
  have hh1 : ∀ {X m : α → ℝ}, Nr e X m h → Nr e X (fun _ => 0) (fun _ => 1) := fun hX =>
    ⟨(((hX.big heO).trans hOe)).congr_left fun i => by ring, bO 0 fun i => by simp⟩
  have bN : Nr e b (fun _ => q) (fun _ => 1) := ((cc q).add (hh1 dB)).congr (fun i => by ring) (fun i => by ring) fun _ => rfl
  have aN : Nr e a (fun _ => q) (fun _ => 1) := ((cc q).add (hh1 dA)).congr (fun i => by ring) (fun i => by ring) fun _ => rfl
  have tpos : ∀ c : α, (0:ℝ) ≤ c.P.t := fun c => Nat.cast_nonneg _
  have ub : ∀ c : α, 1 / 2 ≤ 1 - b c := fun c => c.ob (by linarith [tpos c]) (by linarith)
  have uN : Nr e u (fun _ => u0) (fun _ => 1) := by
    refine (((cc 1).sub bN).inv heO (c := 1 / 2) (by norm_num) (fun i => ?_) (fun i => ?_) (fun i => one_ne_zero)).congr
      (fun _ => rfl) (fun _ => rfl) (fun _ => inv_one)
    · rw [abs_one, mul_one, abs_of_pos (by linarith [ub i])]; exact ub i
    · rw [abs_one, mul_one, abs_of_pos (by linarith)]; linarith
  have FN : Nr e F (fun c => 2 * h c * (q⁻¹ * u0)) h := by
    refine ⟨bO 1 fun c => ?_, ?_⟩
    · rw [abs_mul, oe, oh, one_mul]
      refine le_trans (le_of_eq ?_) ((c.wf.v0 c.z (c.hz6 (by simp))).trans (le_of_eq ?_))
      · congr 1; show _ - 2 * c.P.h * (q⁻¹ * (1 - q)⁻¹) = _ - 2 * c.P.h / (q * (1 - q)); rw [div_eq_mul_inv, mul_inv]; rfl
      · show _ = K * c.P.et * c.P.h; ring
    · exact (hhO.const_mul_left (2 * (q⁻¹ * u0))).congr_left fun i => by ring
  -- the tail
  have oO : o =O[⊤] fun c => U c ^ 3 := bO 1 fun c => by
    have x : o c ≤ (c.P.w⁻¹) ^ 100 := c.wf.S.om_tail c.cf.z0; have y : 0 < o c := c.wf.S.om_pos c.cf.z0 (le_refl (c.P.t + 1))
    rw [abs_of_pos y, abs_of_pos (pow_pos (Up c) 3), one_mul]
    refine x.trans ?_
    show (c.P.w⁻¹) ^ 100 ≤ (1 / c.P.w) ^ 3
    rw [← one_div]; exact pow_le_pow_of_le_one (Up c).le (U1 c) (by norm_num)
  have zz : ∀ c : α, c.z - (c.P.t + 2) ≤ z' c ∧ z' c ≤ c.z + 2 := fun c => by
    show _ ≤ c.z - ((c.P.t + 1 : ℕ) : ℝ) ∧ c.z - ((c.P.t + 1 : ℕ) : ℝ) ≤ _
    push_cast; constructor <;> linarith [tpos c]
  let b' : α → ℝ := fun c => c.be * (c.D - z' c)
  let v : α → ℝ := fun c => (1 - b' c)⁻¹
  have b'O : b' =O[⊤] fun _ => (1:ℝ) := bO (1 / 2) fun c => by rw [abs_one, mul_one]; exact (c.bb (zz c).1 (zz c).2).1
  have vO : v =O[⊤] fun _ => (1:ℝ) := bO 2 fun c => by
    have := c.ob (zz c).1 (zz c).2
    rw [abs_inv, abs_one, mul_one, abs_of_pos (by linarith), inv_le_comm₀ (by linarith) two_pos]; linarith
  have aO : (fun c : α => 1 - c.al * z' c) =O[⊤] fun _ => (1:ℝ) := bO 2 fun c => by rw [abs_one, mul_one]; exact (c.bb (zz c).1 (zz c).2).2
  have t0 : (fun c : α => ro c.al c.be c.D (z' c)) =O[⊤] fun _ => (1:ℝ) := by
    refine (((aO.mul b'O).mul vO).congr_left fun c => ?_).congr_right fun c => by norm_num
    show _ = _ / _; rw [div_eq_mul_inv]
  have t1 : (fun c : α => ro1 c.al c.be c.D (z' c)) =O[⊤] fun _ => (1:ℝ) := by
    have UO : U =O[⊤] fun _ => (1:ℝ) := bO 1 fun c => by rw [oU]; simpa using U1 c
    refine ((((((alO.trans UO).mul b'O).mul vO).neg_left).sub (((aO.mul (beO.trans UO)).mul (vO.pow 2)).congr_right fun c => by norm_num)).congr_left
      fun c => ?_).congr_right fun c => by norm_num
    show -(c.al * b' c * (1 - b' c)⁻¹) - (1 - c.al * z' c) * c.be * (1 - b' c)⁻¹ ^ 2
      = -(c.al * b' c / (1 - b' c)) - (1 - c.al * z' c) * c.be / (1 - b' c) ^ 2
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  have t2 : (fun c : α => ro2 c.al c.be c.D (z' c)) =O[⊤] fun _ => (1:ℝ) := by
    have UO : U =O[⊤] fun _ => (1:ℝ) := bO 1 fun c => by rw [oU]; simpa using U1 c
    refine (((((((alO.trans UO).mul (beO.trans UO)).mul (vO.pow 2)).const_mul_left 2).congr_right (g₂ := fun _ => (1:ℝ)) fun c => by norm_num).add
      (((((aO.mul ((beO.trans UO).pow 2)).mul (vO.pow 3)).const_mul_left 2)).congr_right (g₂ := fun _ => (1:ℝ)) fun c => by norm_num))).congr_left
      fun c => ?_
    show 2 * (c.al * c.be * (1 - b' c)⁻¹ ^ 2) + 2 * ((1 - c.al * z' c) * c.be ^ 2 * (1 - b' c)⁻¹ ^ 3)
      = 2 * c.al * c.be / (1 - b' c) ^ 2 + 2 * (1 - c.al * z' c) * c.be ^ 2 / (1 - b' c) ^ 3
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]; ring
  have LO : L =O[⊤] fun _ => (1:ℝ) := bO 1 fun c => by
    have y0 := c.wf.S.mem_l c.cf.z0 (le_refl (c.P.t + 1))
    have k1 := c.wf.S.lo _ y0; have k2 := c.wf.S.hi _ y0; have k3 := c.wf.S.lo _ c.cf.hz; have k4 := c.wf.S.hi _ c.cf.hz
    have k5 : 0 < c.P.h / K := div_pos c.h0 K0
    have k6 := c.wf.small
    rw [abs_one, mul_one, abs_le]
    constructor
    · show -1 ≤ c.cf.Φ (c.z - ((c.P.t + 1 : ℕ) : ℝ)) - c.cf.Φ c.z
      have k1' : c.P.h / K ≤ c.cf.Φ (c.z - ((c.P.t + 1 : ℕ) : ℝ)) := k1
      have k4' : c.cf.Φ c.z ≤ K * c.P.h := k4
      linarith
    · show c.cf.Φ (c.z - ((c.P.t + 1 : ℕ) : ℝ)) - c.cf.Φ c.z ≤ 1
      have k2' : c.cf.Φ (c.z - ((c.P.t + 1 : ℕ) : ℝ)) ≤ K * c.P.h := k2
      have k3' : c.P.h / K ≤ c.cf.Φ c.z := k3
      linarith
  have L1O : L1 =O[⊤] fun _ => (1:ℝ) := bO (2 * K) fun c => by
    have y0 := c.wf.S.mem_l c.cf.z0 (le_refl (c.P.t + 1))
    have k1 := c.wf.S.b1 _ y0; have k3 := c.wf.S.b1 _ c.cf.hz
    have k5 : K / c.P.w ≤ K := div_le_self K0.le c.wf.S.w1
    rw [abs_one, mul_one]
    refine (abs_sub _ _).trans ?_
    have k1' : |c.cf.Φ1 (c.z - ((c.P.t + 1 : ℕ) : ℝ))| ≤ K / c.P.w := k1
    have k3' : |c.cf.Φ1 c.z| ≤ K / c.P.w := k3
    linarith
  have T0 : (fun c : α => ro c.al c.be c.D (z' c) * o c) =O[⊤] fun c => U c ^ 3 := (t0.mul oO).congr_right fun c => one_mul _
  have oL : (fun c : α => o c * L c) =O[⊤] fun c => U c ^ 3 := (oO.mul LO).congr_right fun c => mul_one _
  have T1 : (fun c : α => ro1 c.al c.be c.D (z' c) * o c + ro c.al c.be c.D (z' c) * (o c * L c)) =O[⊤] fun c => U c ^ 3 :=
    ((t1.mul oO).congr_right fun c => one_mul _).add ((t0.mul oL).congr_right fun c => one_mul _)
  have T2 : (fun c : α => ro2 c.al c.be c.D (z' c) * o c + 2 * (ro1 c.al c.be c.D (z' c) * (o c * L c))
      + ro c.al c.be c.D (z' c) * (o c * L c * L c + o c * L1 c)) =O[⊤] fun c => U c ^ 3 :=
    (((t2.mul oO).congr_right fun c => one_mul _).add (((t1.mul oL).congr_right fun c => one_mul _).const_mul_left 2)).add
      ((t0.mul (((oL.mul LO).congr_right fun c => mul_one _).add ((oO.mul L1O).congr_right fun c => mul_one _))).congr_right fun c => one_mul _)
  have uu : ∀ c : α, 1 - b c ≠ 0 := fun c => by have := ub c; linarith
  -- main terms
  have M0 : Nr e (fun c : α => ro c.al c.be c.D c.z - q - q * (1 + q) / 2 * F c) (fun _ => 0) h := by
    have m1 := (((dB.sub ((bN.mul heO dA).congr (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _))).mul heO uN).congr (t := h)
      (fun _ => rfl) (fun _ => rfl) (fun i => mul_one _)).sub (((cc (q * (1 + q) / 2)).mul heO FN).congr (t := h) (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _))
    refine m1.congr (fun c => ?_) (fun c => ?_) fun _ => rfl
    · show (b c - q - b c * (a c - q)) * (1 - b c)⁻¹ - q * (1 + q) / 2 * F c = (1 - a c) * b c / (1 - b c) - q - q * (1 + q) / 2 * F c
      have := uu c; field_simp; ring
    · show (h c - q * -h c) * (1 - q)⁻¹ - q * (1 + q) / 2 * (2 * h c * (q⁻¹ * (1 - q)⁻¹)) = 0
      field_simp; ring
  have M1 : Nr e (fun c : α => ro1 c.al c.be c.D c.z) (fun c => -((c.al * q + c.be') * u0)) U := by
    have m1 := ((alN.mul heO bN).mul heO uN).congr (t := U) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    have m2 := (((((cc 1).sub aN).mul heO beN).mul heO (uN.mul heO uN))).congr (t := U) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    refine ((((cc (-1)).mul heO m1).congr (t := U) (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _)).sub m2).congr (fun c => ?_) (fun c => ?_) fun _ => rfl
    · show -1 * (c.al * b c * (1 - b c)⁻¹) - (1 - a c) * c.be * ((1 - b c)⁻¹ * (1 - b c)⁻¹)
        = -(c.al * b c / (1 - b c)) - (1 - a c) * c.be / (1 - b c) ^ 2
      have := uu c; field_simp
    · show -1 * (c.al * q * (1 - q)⁻¹) - (1 - q) * c.be' * ((1 - q)⁻¹ * (1 - q)⁻¹) = -((c.al * q + c.be') * (1 - q)⁻¹)
      field_simp; ring
  have M2 : Nr e (fun c : α => ro2 c.al c.be c.D c.z) (fun c => 2 * c.be' * (c.al + c.be') * u0 ^ 2) (fun c => U c ^ 2) := by
    have m1 := (((cc 2).mul heO (alN.mul heO beN)).mul heO (uN.mul heO uN)).congr (t := fun c => U c ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    have m2 := (((((cc 1).sub aN).mul heO (beN.mul heO beN)).mul heO (uN.mul heO (uN.mul heO uN)))).congr (t := fun c => U c ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => by ring)
    refine (m1.add (((cc 2).mul heO m2).congr (t := fun c => U c ^ 2) (fun _ => rfl) (fun _ => rfl) (fun i => one_mul _))).congr (fun c => ?_) (fun c => ?_) fun _ => rfl
    · show 2 * (c.al * c.be) * ((1 - b c)⁻¹ * (1 - b c)⁻¹) + 2 * ((1 - a c) * (c.be * c.be) * ((1 - b c)⁻¹ * ((1 - b c)⁻¹ * (1 - b c)⁻¹)))
        = 2 * c.al * c.be / (1 - b c) ^ 2 + 2 * (1 - a c) * c.be ^ 2 / (1 - b c) ^ 3
      have := uu c; field_simp
    · show 2 * (c.al * c.be') * ((1 - q)⁻¹ * (1 - q)⁻¹) + 2 * ((1 - q) * (c.be' * c.be') * ((1 - q)⁻¹ * ((1 - q)⁻¹ * (1 - q)⁻¹)))
        = 2 * c.be' * (c.al + c.be') * (1 - q)⁻¹ ^ 2
      field_simp
  obtain ⟨E1, p1, G1⟩ := bO' (M0.1.sub (T0.trans U3h))
  obtain ⟨E2, p2, G2⟩ := bO' (M1.1.sub (T1.trans U3))
  obtain ⟨E3, p3, G3⟩ := bO' (M2.1.sub (T2.trans UeU2))
  refine ⟨1 + E1 + E2 + E3, by linarith, fun c => ⟨?_, ?_, ?_⟩⟩
  · have g := G1 c
    rw [abs_of_pos (mul_pos (ep c) (hp c))] at g
    refine le_trans (le_of_eq ?_) (g.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_pos (ep c) (hp c)).le))
    congr 1; show _ - _ - _ - _ = _ - _ - _ - 0 - _; ring
  · have g := G2 c
    rw [abs_of_pos (mul_pos (ep c) (Up c))] at g
    refine le_trans (le_of_eq ?_) (g.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_pos (ep c) (Up c)).le))
    congr 1; show _ - _ + _ / (1 - q) = _ - -(_ * (1 - q)⁻¹) - _; rw [div_eq_mul_inv]; ring
  · have g := G3 c
    have U2 : 1 / c.P.w ^ 2 = U c ^ 2 := (one_div_pow _ _).symm
    rw [abs_of_pos (mul_pos (ep c) (pow_pos (Up c) 2))] at g
    rw [U2]
    refine le_trans (le_of_eq ?_) (g.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_pos (ep c) (pow_pos (Up c) 2)).le))
    congr 1; show _ - _ - _ / (1 - q) ^ 2 = _ - _ * (1 - q)⁻¹ ^ 2 - _; rw [div_eq_mul_inv, inv_pow]; ring
end Hc
end Corner
