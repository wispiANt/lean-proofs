module

public import Myers.Loops

@[expose] public section

namespace Myers.Sampling
open Finset
variable {n : ℕ} (π : Equiv.Perm (Fin n))

private theorem both (x y z u v w : Bool) :
    Four.mono ⟨x,y,z,u,v,w⟩ = quad true x y z u v w + quad false x y z u v w := by
  simp [Four.mono, Four.b2, quad, and_assoc]

private theorem red3 (x y z : Bool) : Four.b2 (x && y && z) = tri true x y z := by
  simp [Four.b2, tri, and_assoc]

theorem four_moments (r : Fin n → Fin n → Bool) (hr : ∀ x y, r x y = r y x) :
    4*(n:ℤ)^4 ≤ 27*(quadSum r true + quadSum r false) + 9*pairSum r*n^2 ∧
    7*(n:ℤ)^4 ≤ 27*(quadSum r true + quadSum r false) + 27*pairSum r*n^2 -
      27*tripleSum r true*n := by
  have hm : ∑ v : Fin 4 → Fin n, Four.mono (Four.gr r v) = quadSum r true + quadSum r false := by
    rw [show (∑ v : Fin 4 → Fin n, Four.mono (Four.gr r v)) = _ from
      Four.sum4 (fun a b c d => Four.mono ⟨r a b,r a c,r a d,r b c,r b d,r c d⟩)]
    simp only [both, sum_add_distrib, quadSum]
  have hp : ∑ v : Fin 4 → Fin n, Four.b2 (r (v 0) (v 1)) = pairSum r*n^2 := by
    rw [Four.sum4 (fun a b _ _ => Four.b2 (r a b))]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, pairSum, Four.b2, edge]
    ring
  have ht : ∑ v : Fin 4 → Fin n, Four.b2 (r (v 0) (v 1) && r (v 0) (v 2) && r (v 1) (v 2)) =
      tripleSum r true*n := by
    rw [Four.sum4 (fun a b c _ => Four.b2 (r a b && r a c && r b c))]
    simp only [red3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, tripleSum]
    ring
  have h := Four.four_point r hr
  simpa only [sum_add_distrib, sum_sub_distrib, ← mul_sum, Fintype.card_fin, hm, hp, ht,
    mul_assoc] using h
end Myers.Sampling
