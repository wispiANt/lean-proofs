module

public import EK.RefinedCorners

@[expose] public section


namespace EK.Refined
noncomputable section

/-- Endpoint of the variance interval, affine in m. -/
def endpoint (a c₀ m y : ℝ) := (m-a*c₀-y*a*(1-a))/(1-y)

theorem endpoint_test {f : Form} {lo hi a c₀ u d m w x : ℝ}
    (hq : 0 ≤ f.q) (hl : lo ≤ m) (hu : m ≤ hi)
    (hw : endpoint a c₀ m u ≤ w) (hw' : w ≤ endpoint a c₀ m (-d))
    (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hc : ∀ z ∈ [lo,hi], ∀ y ∈ [u,-d], ∀ b ∈ [0,1/4],
      f.eval z (endpoint a c₀ z y) b < 0) :
    f.eval m w x < 0 := by
  let p := fun y : ℝ => (1-y)⁻¹
  let r := fun y : ℝ => (-a*c₀-y*a*(1-a))/(1-y)
  have e (v y : ℝ) : endpoint a c₀ v y = p y*v+r y := by
    unfold endpoint p r
    ring
  rw [e] at hw hw'
  apply eight_corners hq hl hu hw hw' hx hx'
  intro z hz t ht b hb
  rw [← e, ← e] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl
  · exact hc z hz u (by simp) b hb
  · exact hc z hz (-d) (by simp) b hb

/-- The affine upper bound for the cubic moment at fixed x. -/
def cubic (g j n p w κ x : ℝ) :=
  (g-13/5*x-2*j)*(w/κ) + (g-13/5*x)*n*j^2 + 4*x*(p+j)^2

/-- The terms depending on m, w, S₃ and S₄ after moment expansion, with
S₃ and S₄ replaced by the centered estimates. -/
def reduced (base M W Q P₃ P₄ g j n p κ m w x : ℝ) :=
  base + M*m + W*w + Q*w^2 + (P₃+2*(g-j)*P₄)*cubic g j n p w κ x +
    P₄*(2/n-(g-j)^2)*(w/κ) - P₄/n

def reducedForm (base M W Q P₃ P₄ g j n p κ : ℝ) : Form :=
  let P := P₃+2*(g-j)*P₄
  ⟨base + P*g*n*j^2-P₄/n, M, W + (P*(g-2*j)+P₄*(2/n-(g-j)^2))/κ, Q,
    P*(-13/5*n*j^2+4*(p+j)^2), -13/5*P/κ⟩

theorem eval_reduced (base M W Q P₃ P₄ g j n p κ m w x : ℝ) :
    (reducedForm base M W Q P₃ P₄ g j n p κ).eval m w x =
    reduced base M W Q P₃ P₄ g j n p κ m w x := by
  unfold Form.eval reducedForm reduced cubic
  dsimp
  ring

/-- All eight corner sign checks together imply strict negativity before
either moment substitution, uniformly over the allowed variance interval. -/
theorem reduce {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ} (i₀ : ι)
    {base M W Q P₃ P₄ g j n p κ m w x lo hi a c₀ u d : ℝ}
    (hn : n = Fintype.card ι) (hs : ∑ i, c i = 0) (hs₂ : S c 2 = w/κ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hj : 0 ≤ j)
    (h₀ : 0 ≤ c i₀) (hp : c i₀ ≤ p) (he : c i₀ ≤ g-13/5*x+4*x)
    (h : ∀ i, i ≠ i₀ → c i ≤ g-13/5*x)
    (hq : 0 ≤ Q) (h₄ : P₄ ≤ 0) (h₃ : 0 ≤ P₃+2*(g-j)*P₄)
    (hl : lo ≤ m) (hu : m ≤ hi)
    (hw : endpoint a c₀ m u ≤ w) (hw' : w ≤ endpoint a c₀ m (-d))
    (hc : ∀ z ∈ [lo,hi], ∀ y ∈ [u,-d], ∀ b ∈ [0,1/4],
      reduced base M W Q P₃ P₄ g j n p κ z (endpoint a c₀ z y) b < 0) :
    base + M*m + W*w + Q*w^2 + P₃*S c 3 + P₄*S c 4 < 0 := by
  have t := third i₀ hs hx hj h₀ hp he h
  have v := fourth hs g j
  rw [← hn,hs₂] at t v
  have l := eliminate h₄ h₃ (show S c 3 ≤ cubic g j n p w κ x from t) v
  have r : (reducedForm base M W Q P₃ P₄ g j n p κ).eval m w x < 0 := by
    refine endpoint_test hq hl hu hw hw' hx hx' ?_
    intro z hz y hy b hb
    rw [eval_reduced]
    exact hc z hz y hy b hb
  rw [eval_reduced, reduced] at r
  linarith only [r,l]

end
end EK.Refined
