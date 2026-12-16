module

public import EK.RefinedRow
public import EK.BoxSound

@[expose] public section


namespace EK.Refined
open EK.Finite EK.Finite.Box
noncomputable section

/-- Coefficients at fixed a,b,t, before evaluating any of the eight corners. -/
structure Data where
  k : ℚ
  G : ℚ
  d : ℚ
  u : ℚ
  kap : ℚ
  P₃ : ℚ
  P₄ : ℚ
  Q : ℚ
  C : ℚ
  a : ℝ
  c : ℝ
  main : ℝ
  wlin : ℝ

namespace Data
variable (s : Data)

def j := 1/(n s.k*s.G)
def coeff := s.P₃+2*(s.G-s.j)*s.P₄

/-- Reconstruct the coefficients before eliminating S₄. The table stores
the constant and linear terms after this substitution. -/
def form : Form :=
  reducedForm
    (s.main - ofQ (s.u-s.d)*(s.a*s.c) + ofQ (s.u*s.d)*(s.a*(1-s.a)) + s.P₄/(n s.k:ℝ))
    (ofQ (-2*s.C)+ofQ (s.u-s.d))
    (ofQ ((1-s.u)*(1+s.d))+s.wlin - (s.P₄:ℝ)*(2/(n s.k:ℝ)-(s.G-s.j:ℝ)^2)/s.kap)
    s.Q s.P₃ s.P₄ s.G s.j (n s.k) (ofQ (3*s.k/n s.k)) s.kap

def check (m : ℝ) (y x : ℚ) : ℝ :=
  let z := s.G-13/5*x
  let const := z*n s.k*s.j^2+4*x*(3*s.k/n s.k+s.j)^2
  let V := s.a*(1-s.a)
  let cov := m-s.a*s.c
  let part := s.main + ofQ (-2*s.C)*m + ofQ (s.u-s.d)*cov + ofQ (s.u*s.d)*V
  let w := ofQ (1/(1-y))*cov + ofQ (-y/(1-y))*V
  let val := part + ofQ ((1-s.u)*(1+s.d))*w + w*s.wlin + ofQ s.Q*(w*w)
  (-val) + ofQ (-s.coeff*const) + ofQ (-s.coeff*(z-2*s.j)/s.kap)*w

set_option maxHeartbeats 900000 in
theorem check_eq (m : ℝ) (y x : ℚ) :
    s.check m y x = -s.form.eval m (endpoint s.a s.c m y) x := by
  have e : endpoint s.a s.c m y =
      ofQ (1/(1-y))*(m-s.a*s.c) + ofQ (-y/(1-y))*(s.a*(1-s.a)) := by
    unfold endpoint ofQ
    push_cast
    ring
  unfold form
  rw [eval_reduced,e]
  unfold check
  dsimp only
  generalize ofQ (1/(1-y))*(m-s.a*s.c) + ofQ (-y/(1-y))*(s.a*(1-s.a)) = w

  unfold reduced cubic coeff ofQ
  push_cast
  ring

theorem negative {lo hi m w x : ℝ}
    (hq : 0 ≤ s.Q) (hl : lo ≤ m) (hu : m ≤ hi)
    (hw : endpoint s.a s.c m s.u ≤ w)
    (hw' : w ≤ endpoint s.a s.c m (-(s.d : ℝ)))
    (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hc : ∀ z ∈ [lo,hi], ∀ y ∈ [s.u,-s.d], ∀ b ∈ [0,(1/4:ℚ)], 0 < s.check z y b) :
    s.form.eval m w x < 0 := by
  refine endpoint_test (by change 0 ≤ (s.Q:ℝ); exact_mod_cast hq) hl hu hw hw' hx hx' ?_
  intro z hz y hy b hb
  have hr (r t : ℚ) (hr : r ∈ [s.u,-s.d]) (ht : t ∈ [0,(1/4:ℚ)]) :
      s.form.eval z (endpoint s.a s.c z r) t < 0 := by
    have u := hc z hz r hr t ht
    rw [check_eq,neg_pos] at u
    exact u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy hb
  rcases hy with rfl|rfl <;> rcases hb with rfl|rfl
  · simpa using hr s.u 0 (by simp) (by simp)
  · simpa using hr s.u (1/4) (by simp) (by simp)
  · simpa using hr (-s.d) 0 (by simp) (by simp)
  · simpa using hr (-s.d) (1/4) (by simp) (by simp)

end Data

def data (K : ℕ) (G : ℚ) (v : Row) (a b t : ℝ) : Data :=
  let k : Rat := K
  let N := n k
  let d := (k-1)/(3*k)
  let u := d*(k-2)/(3*k-1)
  let kap := k*(N-k)/(N*(N-1))
  let kap1 := (k+1)*(N-k-1)/(N*(N-1))
  let h3 := (moment N k).1
  let h4 := (moment N k).2.1
  let h22 := (moment N k).2.2
  let s3 := (moment N (k+1)).1
  let s4 := (moment N (k+1)).2.1
  let s22 := (moment N (k+1)).2.2
  let q := -2*v.M/(1+v.M*v.M)
  let sig := (1-v.M*v.M)/(1+v.M*v.M)
  let R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  let A2 := 3/5*(1-q)*v.B
  let A1 := R*k/(k+1)-2*v.tau*A2
  let z2 := A2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  let z1 := -A1/3
  let poly := v.r^2-v.U*v.r+v.F
  let h := (z1-2*v.r*z2)/(2*poly*(v.U-2*v.r))
  let L := z2*v.r^2-z1*v.r-h*poly^2
  let quartic := v.B^2*h4+2*gamma k*h*s4
  let raw := 2*v.B*(1+(k-1)/(3*k)+v.l)*h3+4*gamma k*h*v.U*s3
  let j := 1/(N*G)
  let D0 := v.J^2/(2*v.B)-d
  let H := (v.C-(1-q)*(v.W-v.B*v.tau^2)-q*D0)/sig
  let variance := 2*k/(9*k-3)
  let wcoef : ℚ := v.l^2+2*(1-D0)*v.l+2*v.J*H-2*R*d+2*v.B*v.W+
    (2*gamma k*h*(2*v.F+v.U^2)*kap1+quartic*(2/N-(G-j)^2))/kap
  let wquad : ℚ := (2*gamma k*h*s22+v.B^2*h22)/kap^2
  let c := 1 + ((-E k : ℚ) : ℝ)*a
  let main := c*c + ((2*v.W : ℚ) : ℝ)*c + ofQ (v.W^2+2*gamma k*h*v.F^2-quartic/N) +
    ofQ (D0^2+H^2-2*D0*v.W)*a + ofQ (2*gamma k*(A2*v.tau^2+L))*t
  let wlin := (wcoef : ℝ) + ofQ (2*v.B)*c + ofQ (2*v.B*d)*a + ofQ (2*gamma k*A2*variance/kap)*b
  ⟨k,G,d,u,kap,raw,quartic,wquad,v.C,a,c,main,wlin⟩

variable {K : ℕ} {G : ℚ} {v : Row} {a b t m w x : ℝ}

set_option maxHeartbeats 800000 in
theorem data_q (hs : signs K G v = true) :
    0 ≤ (data K G v a b t).Q := by
  have h := row hs
  dsimp only at h
  have hp := Rat.cast_pos.mp h.2.2.2
  exact div_nonneg hp.le (sq_nonneg _)

/- Transfer the eight rational-parameter corners to the entire real region. -/
set_option maxHeartbeats 800000 in
theorem bridge (hs : signs K G v = true) (hc : corners K G v a b t)
    (hl : ofQ (-3*gamma K/5)*t ≤ m)
    (hu : m ≤ ofQ (E K/6) + ofQ (1-2*E K/3)*a + ofQ (-2*E K/3)*t)
    (hw : endpoint a (1 + ofQ (-E K)*a) m (data K G v a b t).u ≤ w)
    (hw' : w ≤ endpoint a (1 + ofQ (-E K)*a) m (-(ofQ (data K G v a b t).d)))
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    (data K G v a b t).form.eval m w x < 0 := by
  exact Data.negative _ (data_q hs) hl hu hw hw' hx hx' hc

end
end EK.Refined
