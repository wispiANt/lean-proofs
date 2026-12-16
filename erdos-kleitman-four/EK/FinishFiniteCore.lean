module

public import EK.GlobalSpecBridge
public import EK.SquareBound

@[expose] public section


open Finset EMC
noncomputable section
namespace EK.FinishFinite
open EK.Refined EK.Finite EK.Finite.Box EK.GlobalSpec EK.Counting

/-- Before bounding the top two coefficient moments. -/
def full (s : Data) (m w S₂ S₃ S₄ : ℝ) :=
  s.main + ofQ (-2*s.C)*m + ofQ (s.u-s.d)*(m-s.a*s.c) +
    ofQ (s.u*s.d)*(s.a*(1-s.a)) + ofQ ((1-s.u)*(1+s.d))*w +
    w*s.wlin + ofQ s.Q*w^2 + ofQ s.P₃*S₃ +
    ofQ s.P₄*(S₄-(2/(n s.k:ℝ)-(s.G-s.j:ℝ)^2)*S₂+1/(n s.k:ℝ))

theorem full_le (s : Data) {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι)
    {c : ι → ℝ} {m w x : ℝ}
    (hn : (n s.k:ℝ) = Fintype.card ι) (hs : ∑ i, c i = 0)
    (h₂ : S c 2 = w/s.kap) (hx : 0 ≤ x) (hj : 0 ≤ (s.j:ℝ))
    (h0 : 0 ≤ c i) (hp : c i ≤ ofQ (3*s.k/n s.k))
    (he : c i ≤ (s.G:ℝ)-13/5*x+4*x) (h : ∀ a, a ≠ i → c a ≤ (s.G:ℝ)-13/5*x)
    (h₄ : (s.P₄:ℝ) < 0) (h₃ : 0 < (s.coeff:ℝ)) :
    full s m w (S c 2) (S c 3) (S c 4) ≤ s.form.eval m w x := by
  have t := third i hs hx hj h0 hp he h
  have v := fourth hs (s.G:ℝ) (s.j:ℝ)
  rw [← hn,h₂] at t v
  unfold Data.coeff at h₃
  push_cast at h₃
  have l := eliminate h₄.le h₃.le t v
  unfold Data.form full
  rw [eval_reduced, reduced, cubic,h₂]
  unfold ofQ at *
  linear_combination l

variable {k : ℕ} {F : Family k} {G : ℚ} {v : Row}

def datum (F : Family k) (G : ℚ) (v : Row) :=
  data k G v (density F k) (density (univ \ F) (k+1)) (three (tri F))

def rawValue (F : Family k) (G : ℚ) (v : Row) :=
  let c := coeff k (ind F)
  full (datum F G v) (mass F) (GlobalSpec.weight F) (S c 2) (S c 3) (S c 4)

theorem kap_pos (hk : 4 ≤ k) (F : Family k) (G : ℚ) (v : Row) :
    0 < ((datum F G v).kap:ℝ) := by
  change 0 < ofQ ((k:ℚ)*(n k-k)/(n k*(n k-1)))
  unfold ofQ n
  push_cast
  have : (4:ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem raw_negative (hk : 4 ≤ k) (hG : 0 ≤ G) (hs : signs k G v = true)
    (i : Point k) (x : ℝ) (hx : 0 ≤ x)
    (h0 : 0 ≤ coeff k (ind F) i) (hp : coeff k (ind F) i ≤ 3*k/(4*(k:ℝ)+1))
    (he : coeff k (ind F) i ≤ (G:ℝ)-13/5*x+4*x)
    (h : ∀ a, a ≠ i → coeff k (ind F) a ≤ (G:ℝ)-13/5*x)
    (hn : (datum F G v).form.eval (mass F) (GlobalSpec.weight F) x < 0) :
    rawValue F G v < 0 := by
  have hr := Refined.row hs
  dsimp only at hr
  refine lt_of_le_of_lt (full_le _ i ?_ (sum_coeff k (ind F)) ?_ hx ?_ h0 ?_ he h
    hr.2.1 hr.2.2.1) hn
  · change (n (k:ℚ):ℝ) = _
    simp [n, Point]
  · rw [eq_div_iff (kap_pos hk F G v).ne',mul_comm]
    exact (Square.moment_values F (by omega : 3 ≤ k) (by omega)).1.symm
  · change 0 ≤ ofQ (1/(n k*G))
    unfold ofQ n
    positivity
  · change _ ≤ ofQ (3*(k:ℚ)/n k)
    unfold ofQ n
    push_cast
    exact hp

end EK.FinishFinite
