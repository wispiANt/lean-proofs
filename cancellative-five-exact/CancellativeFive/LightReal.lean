module

public import CancellativeFive.Midpoint
public import CancellativeFive.Analysis
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

/-! Real interpretation of `Light.tripleGrid`.

The weights `bR`, `cR` are the piecewise linear functions through the knots
stored in `Light.lean`, extended by zero beyond their last knot.
`V` is the left side of the triple inequality
`f(uᵢ,uⱼ,uₖ) + ∑ᵢ [bᵢ G(uⱼ,uₖ) + cᵢ (uⱼ²+uₖ²)] ≥ 0`.
The main result `lightTriple` proves it for all real `yᵢ ∈ [0, 13/5]` with
`∑ (7uᵢ² − uᵢ³) ≤ 27/2`, using only the kernel-checked Boolean certificate,
exact dyadic midpoints, real decoding of the corner arithmetic and the
one-variable chord bound. -/
namespace CancellativeFive.Light

open Set

noncomputable section

/-- Weight `b` of the light-vertex table. -/
def bR (y : ℝ) : ℝ :=
  if y ≤ 1/20 then 4/25 - 4/5*y
  else if y ≤ 1/10 then 3/25 - 4/5*(y-1/20)
  else if y ≤ 3/20 then 2/25 - 3/5*(y-1/10)
  else if y ≤ 1/5 then 1/20 - 3/5*(y-3/20)
  else if y ≤ 1/4 then 1/50 - 2/5*(y-1/5)
  else 0

/-- Weight `c` of the light-vertex table. -/
def cR (y : ℝ) : ℝ :=
  if y ≤ 1/20 then 1/25 - 3/25*y
  else if y ≤ 1/10 then 17/500 - 6/25*(y-1/20)
  else if y ≤ 3/20 then 11/500 - 7/50*(y-1/10)
  else if y ≤ 1/5 then 3/200 - 1/10*(y-3/20)
  else if y ≤ 1/4 then 1/100 + 1/50*(y-1/5)
  else if y ≤ 2/5 then 11/1000 - 11/150*(y-1/4)
  else 0

/-- The triple expression with explicit weights. -/
def Wf (y₁ b₁ c₁ y₂ b₂ c₂ y₃ b₃ c₃ : ℝ) : ℝ :=
  1/10 + ((y₁-1)+(y₂-1)+(y₃-1))/8
    + ((y₁-1)*(y₂-1)+(y₁-1)*(y₃-1)+(y₂-1)*(y₃-1))/6 + (y₁-1)*(y₂-1)*(y₃-1)/4
    + b₁*(1/6+((y₂-1)+(y₃-1))/3+(y₂-1)*(y₃-1)) + c₁*((y₂-1)^2+(y₃-1)^2)
    + b₂*(1/6+((y₁-1)+(y₃-1))/3+(y₁-1)*(y₃-1)) + c₂*((y₁-1)^2+(y₃-1)^2)
    + b₃*(1/6+((y₁-1)+(y₂-1))/3+(y₁-1)*(y₂-1)) + c₃*((y₁-1)^2+(y₂-1)^2)

/-- The triple expression at table weights. -/
def V (y₁ y₂ y₃ : ℝ) : ℝ := Wf y₁ (bR y₁) (cR y₁) y₂ (bR y₂) (cR y₂) y₃ (bR y₃) (cR y₃)

/-- One summand of the light budget, `7u² − u³` with `u = y − 1`. -/
def g (y : ℝ) : ℝ := 7*(y-1)^2 - (y-1)^3

theorem V_swap12 (a b c : ℝ) : V a b c = V b a c := by unfold V Wf; ring
theorem V_swap13 (a b c : ℝ) : V a b c = V c b a := by unfold V Wf; ring
theorem V_swap23 (a b c : ℝ) : V a b c = V a c b := by unfold V Wf; ring

theorem cR_le {y : ℝ} (hy : 0 ≤ y) : cR y ≤ 1/25 := by
  unfold cR; split_ifs <;> linarith

/-! ### Exact decoding of table points -/

/-- Real coordinate of a scaled point. -/
def ry (p : Point) : ℝ := (p.y : ℝ) / (D : ℝ)

/-- Real box spanned by a scaled box. -/
def rbox (x : Box) : Set ℝ := Icc (ry x.1) (ry x.2)

theorem D_pos : (0:ℝ) < (D : ℝ) := by unfold D; positivity

theorem ry_knot (a b c : ℕ) : ry (knot a b c) = (a:ℝ)/1000 := by
  unfold ry knot D; push_cast; field_simp; ring

theorem b_knot (a b c : ℕ) : ((knot a b c).b:ℝ)/D = (b:ℝ)/1000 := by
  unfold knot D; push_cast; field_simp; ring

theorem c_knot (a b c : ℕ) : ((knot a b c).c:ℝ)/D = (c:ℝ)/1000 := by
  unfold knot D; push_cast; field_simp; ring

/-- Affine weights on a piece given by its knot coordinates in thousandths. -/
theorem knot_piece {a b c a' b' c' : ℕ} (mb kb mc kc : ℝ)
    (h : ∀ y : ℝ, (a:ℝ)/1000 ≤ y → y ≤ (a':ℝ)/1000 → bR y = mb*y+kb ∧ cR y = mc*y+kc)
    (h1 : (b:ℝ)/1000 = mb*((a:ℝ)/1000)+kb) (h2 : (b':ℝ)/1000 = mb*((a':ℝ)/1000)+kb)
    (h3 : (c:ℝ)/1000 = mc*((a:ℝ)/1000)+kc) (h4 : (c':ℝ)/1000 = mc*((a':ℝ)/1000)+kc) :
    let s : Box := (knot a b c, knot a' b' c')
    (∀ y ∈ rbox s, bR y = mb*y+kb ∧ cR y = mc*y+kc) ∧
    (s.1.b:ℝ)/D = mb*ry s.1+kb ∧ (s.2.b:ℝ)/D = mb*ry s.2+kb ∧
    (s.1.c:ℝ)/D = mc*ry s.1+kc ∧ (s.2.c:ℝ)/D = mc*ry s.2+kc := by
  intro s
  simp only [s, rbox, ry_knot, b_knot, c_knot, mem_Icc]
  exact ⟨fun y hy => h y hy.1 hy.2, h1, h2, h3, h4⟩

/-- Each table piece carries affine `b` and `c`, matching its scaled knots. -/
theorem piece_affine {s : Box} (hs : s ∈ pieces) : ∃ mb kb mc kc : ℝ,
    (∀ y ∈ rbox s, bR y = mb*y+kb ∧ cR y = mc*y+kc) ∧
    (s.1.b:ℝ)/D = mb*ry s.1+kb ∧ (s.2.b:ℝ)/D = mb*ry s.2+kb ∧
    (s.1.c:ℝ)/D = mc*ry s.1+kc ∧ (s.2.c:ℝ)/D = mc*ry s.2+kc := by
  simp only [pieces, knots, List.tail_cons, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,knot_piece (-4/5) (4/25) (-3/25) (1/25)
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨_,_,_,_,knot_piece (-4/5) (4/25) (-6/25) (23/500)
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨_,_,_,_,knot_piece (-3/5) (2/25+3/50) (-7/50) (11/500+7/500)
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨_,_,_,_,knot_piece (-3/5) (1/20+9/100) (-1/10) (3/200+3/200)
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨_,_,_,_,knot_piece (-2/5) (1/50+2/25) (1/50) (1/100-1/250)
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨_,_,_,_,knot_piece 0 0 (-11/150) (11/1000+11/600)
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  · exact ⟨_,_,_,_,knot_piece 0 0 0 0
      (by intro y h1 h2; norm_num at h1 h2; unfold bR cR; constructor <;> split_ifs <;> linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Exact interpolation on a segment agrees with the affine table. -/
theorem onSeg_real {s : Box} {p : Point} (h : OnSeg s p) {m k : ℝ}
    (h1 : (s.1.b:ℝ)/D = m*ry s.1+k) (h2 : (s.2.b:ℝ)/D = m*ry s.2+k)
    (lt : s.1.y < s.2.y) : (p.b:ℝ)/D = m*ry p+k := by
  obtain ⟨-,-,hb,-⟩ := h
  have hb' : (p.b:ℝ) * ((s.2.y:ℝ) - s.1.y) =
      s.1.b * ((s.2.y:ℝ) - p.y) + s.2.b * ((p.y:ℝ) - s.1.y) := by exact_mod_cast hb
  have hD := D_pos
  have hL : (0:ℝ) < (s.2.y:ℝ) - s.1.y := by
    have : (s.1.y:ℝ) < s.2.y := by exact_mod_cast lt
    linarith
  unfold ry at *
  rw [div_eq_iff hD.ne'] at h1 h2 ⊢
  apply mul_right_cancel₀ hL.ne'
  have e : (m * (p.y / D) + k) * D = m*p.y + k*D := by field_simp
  have e1 : (m * (s.1.y / D) + k) * D = m*s.1.y + k*D := by field_simp
  have e2 : (m * (s.2.y / D) + k) * D = m*s.2.y + k*D := by field_simp
  rw [e] ; rw [e1] at h1; rw [e2] at h2
  linear_combination hb' + ((s.2.y:ℝ) - p.y) * h1 + ((p.y:ℝ) - s.1.y) * h2

/-- Same statement for `c`. -/
theorem onSeg_real_c {s : Box} {p : Point} (h : OnSeg s p) {m k : ℝ}
    (h1 : (s.1.c:ℝ)/D = m*ry s.1+k) (h2 : (s.2.c:ℝ)/D = m*ry s.2+k)
    (lt : s.1.y < s.2.y) : (p.c:ℝ)/D = m*ry p+k := by
  obtain ⟨a1,a2,hb,hc⟩ := h
  exact onSeg_real (p := ⟨p.y,p.c,p.b⟩) (s := (⟨s.1.y,s.1.c,s.1.b⟩,⟨s.2.y,s.2.c,s.2.b⟩))
    ⟨a1,a2,hc,hb⟩ h1 h2 lt

theorem pieces_lt : ∀ s ∈ pieces, s.1.y < s.2.y := by decide +kernel

/-- A point on a table piece has the table weights at its real coordinate. -/
theorem decode {s : Box} (hs : s ∈ pieces) {p : Point} (h : OnSeg s p) :
    bR (ry p) = (p.b:ℝ)/D ∧ cR (ry p) = (p.c:ℝ)/D := by
  obtain ⟨mb,kb,mc,kc,hl,b1,b2,c1,c2⟩ := piece_affine hs
  have lt := pieces_lt s hs
  have hy : ry p ∈ rbox s := by
    obtain ⟨a1,a2,-,-⟩ := h
    have hD := D_pos
    unfold rbox ry
    constructor <;> apply div_le_div_of_nonneg_right _ hD.le <;> exact_mod_cast (by assumption)
  obtain ⟨e1,e2⟩ := hl _ hy
  rw [e1,e2,onSeg_real h b1 b2 lt,onSeg_real_c h c1 c2 lt]
  exact ⟨rfl,rfl⟩

end

end CancellativeFive.Light
