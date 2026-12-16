module

public import Duchi.Base

@[expose] public section

/-! Real Hilbert space geometry. The two orientations use the same singular
vectors in opposite order. Scalar is the remaining numerical inequality
after the backtrack terms have been estimated. -/

noncomputable section
namespace Duchi
open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

def score {ι : Type} (A : ι → Op E) (l : List ι) := ‖(l.map A).prod‖

structure PSD (A : Op E) : Prop where
  sym : star A = A
  pos : ∀ x, 0 ≤ ⟪A x, x⟫

structure Proj (A : Op E) : Prop where
  sym : star A = A
  idem : A * A = A

variable {A B C D : Op E}

lemma move (h : star A = A) (x y : E) : ⟪A x, y⟫ = ⟪x, A y⟫ := by
  simpa only [← star_eq_adjoint, h] using (adjoint_inner_right A x y).symm

lemma Proj.fix (h : Proj A) (x : E) : A (A x) = A x :=
  DFunLike.congr_fun h.idem x

lemma Proj.dot (h : Proj A) (x : E) : ⟪A x, x⟫ = ‖A x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, move h.sym x (A x), h.fix, real_inner_comm]

lemma Proj.psd (h : Proj A) : PSD A :=
  ⟨h.sym, fun x => by rw [h.dot]; positivity⟩

lemma Proj.contract (h : Proj A) : ‖A‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := A)
  rw [h.sym, h.idem] at e
  nlinarith

lemma Proj.bound (h : Proj A) (x : E) : ‖A x‖ ≤ ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) h.contract)

lemma Proj.sandwich (h : Proj A) (k : Proj B) : ‖A * B * A‖ = ‖A * B‖^2 := by
  have e := CStarRing.norm_self_mul_star (x := A * B)
  rwa [star_mul, h.sym, k.sym, ← mul_assoc, mul_assoc A B B, k.idem, ← sq] at e

lemma cube (h : star A = A) : ‖A * A * A‖ = ‖A‖^3 := by
  have e := CStarRing.norm_star_mul_self (x := A)
  rw [h] at e
  have d := CStarRing.norm_star_mul_self (x := A * A)
  rw [star_mul, h, ← mul_assoc, e] at d
  apply le_antisymm
  · exact (norm_mul_le _ _).trans (by rw [e]; exact le_of_eq (by ring))
  by_cases z : A = 0
  · simp [z]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
  exact le_trans (by rw [d]; exact le_of_eq (by ring)) (norm_mul_le (A*A*A) A)

lemma Proj.alternate (h : Proj A) (k : Proj B) :
    ‖A * B * A * B‖ = ‖A * B‖^3 := by
  have e := CStarRing.norm_self_mul_star (x := A * B * A * B)
  have d := cube (A := A * B * A) (by simp [h.sym, k.sym, mul_assoc])
  rw [h.sandwich k] at d
  simp only [star_mul, h.sym, k.sym, ← mul_assoc, mul_assoc (A*B*A) B B, k.idem] at e
  simp only [← mul_assoc, mul_assoc (A*B) A A, h.idem,
    mul_assoc (A*B*A*B) A A] at d
  nlinarith [norm_nonneg (A*B*A*B), pow_nonneg (norm_nonneg (A*B)) 3]

lemma singular (T : Op E) (ht : 0 < ‖T‖) :
    ∃ x y : E, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ T y = ‖T‖ • x ∧ star T x = ‖T‖ • y := by
  have : Nontrivial E := by
    by_contra! h
    have : T = 0 := by ext; exact Subsingleton.elim _ _
    simp [this] at ht
  obtain ⟨y, hy, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) T.continuous.norm.continuousOn
  rw [Metric.mem_sphere, dist_zero_right] at hy
  have he : ‖T y‖ = ‖T‖ := le_antisymm (by simpa [hy] using T.le_opNorm y)
    (opNorm_le_of_unit_norm (norm_nonneg _) fun z hz => hm (by simpa using hz))
  let x := ‖T‖⁻¹ • T y
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, he, ht.ne']
  have he' : T y = ‖T‖ • x := (smul_inv_smul₀ ht.ne' _).symm
  refine ⟨x,y,hx,hy,he',sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  have hb := (star T).le_opNorm x
  rw [star_eq_adjoint, adjoint.norm_map, ← star_eq_adjoint, hx, mul_one] at hb
  have hi : ⟪star T x, y⟫ = ‖T‖ := by
    rw [star_eq_adjoint, adjoint_inner_left, he', real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx]; ring
  have ee := norm_sub_sq_real (star T x) (‖T‖ • y)
  rw [real_inner_smul_right, hi, norm_smul, Real.norm_of_nonneg ht.le, hy] at ee
  nlinarith [norm_nonneg (star T x)]

lemma revNorm (T : Op E) : ‖star T‖ = ‖T‖ := by rw [star_eq_adjoint, adjoint.norm_map]

omit [FiniteDimensional ℝ E] in
lemma unit_bound (T : Op E) {x : E} (h : ‖x‖ = 1) : ‖T x‖ ≤ ‖T‖ := by
  simpa [h] using T.le_opNorm x

lemma triangle (ha : Proj A) (hb : Proj B) (hc : Proj C)
    {x : E} (hx : ‖x‖ = 1) (ax : A x = x)
    {g v : ℝ} (eg : ‖B x‖ = g) (gp : 0 < g)
    (vp : 0 < v) (hv : g*v ≤ ‖C (B x)‖) :
    (g*v)^2 - g*v*Real.sqrt (1-v^2)*Real.sqrt (1-g^2) ≤ ‖A*B*C*A‖ := by
  let p := B x
  let u := ‖C p‖ / g
  have eu : ‖C p‖ = g*u := by unfold u; field_simp
  have vu : v ≤ u := (le_div_iff₀ gp).mpr (by rwa [mul_comm])
  have up := vp.trans_le vu
  have u1 : u ≤ 1 := (div_le_iff₀ gp).mpr (by simpa [p, eg] using hc.bound p)
  have ep : ⟪p,x⟫ = g^2 := (hb.dot x).trans (by rw [eg])
  have ex : ‖x-p‖ = Real.sqrt (1-g^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x-p)), norm_sub_sq_real, hx, real_inner_comm, ep,
      show ‖p‖ = g from eg]; congr 1; ring
  have ec : ⟪C p,p⟫ = (g*u)^2 := by rw [hc.dot, eu]
  have en : ‖C p - u^2 • p‖ = g*u*Real.sqrt (1-u^2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sub_sq_real, real_inner_smul_right, ec, norm_smul,
      Real.norm_of_nonneg (sq_nonneg _), eu, show ‖p‖ = g from eg,
      mul_pow (g*u), Real.sq_sqrt (by nlinarith : 0 ≤ 1-u^2)]
    ring
  have hi := (abs_le.mp (abs_real_inner_le_norm (C p - u^2 • p) (x-p))).1
  rw [en, ex, inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    ep, real_inner_self_eq_norm_sq, show ‖p‖ = g from eg, ec] at hi
  have ht : ⟪C p,x⟫ ≤ ‖A*B*C*A‖ := by
    have t := (real_inner_le_norm ((A*B*C*A) x) x).trans
      (by rw [hx, mul_one]; exact unit_bound _ hx : _ ≤ ‖A*B*C*A‖)
    change ⟪A (B (C (A x))),x⟫ ≤ _ at t
    rw [ax, move ha.sym, ax, move hb.sym, move hc.sym, real_inner_comm] at t
    exact t
  rw [show (g*v)^2 - _ = g*v*(g*v-Real.sqrt (1-v^2)*Real.sqrt (1-g^2)) by ring]
  by_cases h : g*v-Real.sqrt (1-v^2)*Real.sqrt (1-g^2) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (norm_nonneg _)
  have w := mul_le_mul_of_nonneg_left vu gp.le
  have z := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by nlinarith : 1-u^2 ≤ 1-v^2)) (Real.sqrt_nonneg (1-g^2))
  exact (mul_le_mul w (sub_le_sub w z) (le_of_not_ge h) (by positivity)).trans
    (by linarith : g*u*(g*u-Real.sqrt (1-u^2)*Real.sqrt (1-g^2)) ≤ ‖A*B*C*A‖)

lemma ends {x y : E} {l : ℝ} (ha : Proj A) (hl : 0 < l)
    (eq : A (B (C (D y))) = l • x) : A x = x := by
  apply smul_right_injective E hl.ne'
  change l • A x = l • x
  rw [← map_smul, ← eq, ha.fix]

lemma link {x y : E} {l : ℝ} (ha : Proj A) (hb : Proj B) (hc : Proj C)
    (hx : ‖x‖ = 1) (ax : A x = x) (dy : D y = y)
    (eq : A (B (C (D y))) = l • x) :
    l ≤ ‖C (B x)‖ * ‖C y‖ ∧ l * ‖B x‖ ≤ ‖B*A*B*C‖ * ‖C y‖ := by
  rw [dy] at eq
  constructor
  · have t := real_inner_le_norm (C (B x)) (C y)
    rw [move hc.sym, hc.fix, move hb.sym, ← ax, move ha.sym, eq,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx] at t
    simpa [ax] using t
  · have t := (B*A*B*C).le_opNorm (C y)
    change ‖B (A (B (C (C y))))‖ ≤ _ at t
    rw [hc.fix, eq, map_smul, norm_smul, Real.norm_eq_abs] at t
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans t

def H (t : ℝ) := 3*t + 3*t^2 + t^3

lemma Hmono {g r : ℝ} (gp : 0 ≤ g) (gr : g ≤ r) : H g ≤ H r := by
  unfold H
  gcongr

def loss (g v : ℝ) := (g*v)^2 - g*v*Real.sqrt (1-v^2)*Real.sqrt (1-g^2)
def side (a c g v : ℝ) := 3*g*v + max 0 (loss g v) + a*H g + c
def cost (a c : ℝ) (A B C : Op E) :=
  3*‖A*B*C‖ + ‖A*B*C*A‖ + a*H ‖A*B‖ + c*‖A‖ + 2*‖B*A*B*C‖

lemma orient {x : E} (ha : Proj A) (hb : Proj B) (hc : Proj C)
    (hx : ‖x‖ = 1) (ax : A x = x)
    {a c v : ℝ} (ap : 0 ≤ a) (gp : 0 < ‖B x‖)
    (vp : 0 < v) (hv : ‖B x‖*v ≤ ‖C (B x)‖) :
    side a c ‖B x‖ v + 2*‖B*A*B*C‖ ≤ cost a c A B C := by
  have q := unit_bound (star (A*B*C)) hx
  rw [revNorm, star_mul, star_mul, ha.sym, hb.sym, hc.sym] at q
  change ‖C (B (A x))‖ ≤ _ at q
  rw [ax] at q
  have r := unit_bound (star (A*B)) hx
  rw [revNorm, star_mul, ha.sym, hb.sym] at r
  change ‖B (A x)‖ ≤ _ at r
  rw [ax] at r
  have z := unit_bound A hx
  rw [ax, hx] at z
  unfold cost side loss
  rw [le_antisymm ha.contract z, mul_one]
  exact add_le_add_left (add_le_add_left (add_le_add (add_le_add
    (by linarith) (max_le (norm_nonneg _) (triangle ha hb hc hx ax rfl gp vp hv)))
    (mul_le_mul_of_nonneg_left (Hmono gp.le r) ap)) _) _

lemma back {l g h r s : ℝ} (gp : 0 < g) (hp : 0 < h) (rp : 0 ≤ r) (sp : 0 ≤ s)
    (u : l*g ≤ r*h) (w : l*h ≤ s*g) (lp : 0 < l) : 2*l ≤ r+s := by
  have e : l^2 ≤ r*s := by
    apply le_of_mul_le_mul_right _ (mul_pos gp hp)
    linarith only [mul_le_mul u w (by positivity) (by positivity)]
  nlinarith [sq_nonneg (r-s)]

def Scalar (a c K : ℝ) := ∀ g h v : ℝ, 0 < g → g ≤ 1 → 0 < h → h ≤ 1 →
  0 < v → v ≤ 1 → 2*K*(g*h*v) ≤ side a c g v + side a c h v

lemma paired {a c K : ℝ} (ap : 0 ≤ a) (cp : 0 ≤ c) (bound : Scalar a c K)
    (ha : Proj A) (hb : Proj B) (hc : Proj C) (hd : Proj D) :
    2*(K+2)*‖A*B*C*D‖ ≤ cost a c A B C + cost a c D C B := by
  let l := ‖A*B*C*D‖
  rcases (norm_nonneg (A*B*C*D)).eq_or_lt with e|e
  · rw [← e, mul_zero]; unfold cost H; positivity
  obtain ⟨x,y,hx,hy,u,w⟩ := singular _ e
  simp only [star_mul, ha.sym, hb.sym, hc.sym, hd.sym] at w
  change A (B (C (D y))) = l • x at u
  change D (C (B (A x))) = l • y at w
  have ax := ends ha e u
  have dy := ends hd e w
  obtain ⟨i,j⟩ := link ha hb hc hx ax dy u
  obtain ⟨p,q⟩ := link hd hc hb hy dy ax w
  have gh : l ≤ ‖B x‖ * ‖C y‖ :=
    i.trans (mul_le_mul_of_nonneg_right (hc.bound _) (norm_nonneg _))
  have gp : 0 < ‖B x‖ := pos_of_mul_pos_left (lt_of_lt_of_le e gh) (norm_nonneg _)
  have hp : 0 < ‖C y‖ := pos_of_mul_pos_right (lt_of_lt_of_le e gh) (norm_nonneg _)
  let v := l / (‖B x‖ * ‖C y‖)
  have vp : 0 < v := div_pos e (mul_pos gp hp)
  have ev : ‖B x‖ * ‖C y‖ * v = l := by unfold v; field_simp
  have o := orient (c := c) ha hb hc hx ax ap gp vp
    (le_of_mul_le_mul_right (by linarith only [ev,i]) hp)
  have t := orient (c := c) hd hc hb hy dy ap hp vp
    (le_of_mul_le_mul_right (by linarith only [ev,p]) gp)
  have b := bound _ _ _ gp ((hb.bound x).trans_eq hx) hp ((hc.bound y).trans_eq hy)
    vp ((div_le_one (mul_pos gp hp)).mpr gh)
  rw [ev] at b
  change 2*(K+2)*l ≤ _
  linarith only [o,t,b,back gp hp (norm_nonneg _) (norm_nonneg _) j q e]

end Duchi
