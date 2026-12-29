module

public import Myers.ScalarMoments

@[expose] public section

namespace Myers.Sampling
open Finset
variable {V : Type*} [Fintype V]

theorem sum6 (F : V → V → V → V → V → V → ℤ) :
    ∑ v : Draw V, F (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) =
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun v => (v 0,v 1,v 2,v 3,v 4,v 5),
    fun x => ![x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2],
    fun v => ?_, fun x => ?_⟩ _ _ (fun v => rfl)
  · funext i; fin_cases i <;> rfl
  · rfl

variable (r : V → V → Bool)
def pairSum : ℤ := ∑ x, ∑ y, edge (r x y)
def tripleSum (b : Bool) : ℤ := ∑ x, ∑ y, ∑ z, tri b (r x y) (r x z) (r y z)
def quadSum (b : Bool) : ℤ :=
  ∑ x, ∑ y, ∑ z, ∑ t, quad b (r x y) (r x z) (r x t) (r y z) (r y t) (r z t)

def Moments.total (c : Moments) (n p s t a b : ℤ) : ℤ :=
  c.k0*n^6 + c.P*p*n^4 + c.PP*p^2*n^2 + c.PPP*p^3 +
    c.R*s*n^3 + c.T*t*n^3 + c.PR*s*p*n + c.PT*t*p*n + c.M*(a+b)*n^2 + c.B*b*n^2

set_option maxHeartbeats 1000000 in
theorem sum_eval (c : Moments) :
    ∑ v : Draw V, c.eval (fun i j => r (v i) (v j)) =
    c.total (Fintype.card V) (pairSum r) (tripleSum r true) (tripleSum r false)
      (quadSum r true) (quadSum r false) := by
  rw [show (∑ v : Draw V, c.eval (fun i j => r (v i) (v j))) = _ from
    sum6 (fun a b d e f g => c.eval (fun i j => r (![a,b,d,e,f,g] i) (![a,b,d,e,f,g] j)))]
  simp only [Moments.eval, Matrix.cons_val, Moments.total, pairSum, tripleSum, quadSum,
    sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  ring
end Myers.Sampling
