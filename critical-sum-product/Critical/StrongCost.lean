module
public import Critical.HeadSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Cert
namespace Critical.TwoRow
variable {r n k l : ℕ} {p : Fin r → ℝ} {i j : Fin r} {D : Fin r → Family (k+l)}
    {α ε η τ : ℝ} {S : Finset (Fin r)}

theorem success_square (hp : Parameters p) (ne : i ≠ j) (ha : 0 < α) (u : α ≤ p i) (v : α ≤ p j)
    (b : share p (One.rest i j) ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3)
    (w : 2*share p (One.rest i j) ≤ τ*α^2) {E : Fin r → Family n} (d : Avoid E) :
    let a := mass p E i
    let z := mass p E j
    (max (a+z-1) 0)^2*success p (One.rest i j) E ≤ 120*τ*(minor a+minor z) := by
  let a := mass p E i
  let z := mass p E j
  let P := success p (One.rest i j) E
  have q := success_mem hp (One.rest i j) E
  have x := minor_mem (m_mem hp E i)
  have y := minor_mem (m_mem hp E j)
  change (max (a+z-1) 0)^2*P ≤ 120*τ*(minor a+minor z)
  have m := mul_nonneg (show 0 ≤ 120*τ by positivity) (add_nonneg x.1 y.1)
  rcases q.1.eq_or_lt with e|e
  · rw [show P = 0 from e.symm,mul_zero]; exact m
  rcases le_total (a+z-1) 0 with l|l
  · rw [max_eq_right l,zero_pow (by decide : 2 ≠ 0),zero_mul]; exact m
  have g : (a+z-1)*P ≤ √(P*(1-P))*(spread τ (minor a)+spread τ (minor z)) :=
    two_sum hp ne ha u v b t h w d
  have f := pow_le_pow_left₀ (mul_nonneg l q.1) g 2
  rw [mul_pow,mul_pow (√_),sq_sqrt (mul_nonneg q.1 (sub_nonneg.mpr q.2))] at f
  rw [max_eq_left l]
  apply le_of_mul_le_mul_left _ (show 0 < P from e)
  have a' : (spread τ (minor a)+spread τ (minor z))^2 ≤ 120*τ*(minor a+minor z) := by
    have f₁ := (spread_sq t h x).2
    have f₂ := (spread_sq t h y).2
    unfold a z
    linarith only [f₁,f₂,sq_nonneg (spread τ (minor (mass p E i))-spread τ (minor (mass p E j)))]
  linarith only [f,mul_le_mul_of_nonneg_left a' (show 0 ≤ P from q.1),
    mul_nonneg (sq_nonneg P) (sq_nonneg (spread τ (minor a)+spread τ (minor z)))]

theorem success_replace (hp : Parameters p) (A : Fin r → PointSet k) {m} (hm : m ∈ S)
    (v : ∀ b ∈ S, b ≠ m → A b = ∅) :
    sections p D m (A m)-emptyLoss S (sections (k := k) p D) ≤ success p S (tails D A) := by
  let X := sections (k := k) p D
  have h := success_union hp (tails D A) S
  rw [← add_sum_erase _ _ hm] at h
  have w : ∑ b ∈ S.erase m, (1-μ (1-p b) (tails D A b)) ≤ emptyLoss S X := by
    unfold emptyLoss
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset m S)
      (fun b _ _ => sub_nonneg.mpr (sections_mem hp D b ∅).2))
    apply sum_le_sum
    intro b hb
    rw [tails,v b (mem_erase.mp hb).2 (mem_erase.mp hb).1]
    exact le_rfl
  change _ ≤ 1-X m (A m)+_ at h
  change X m (A m)-emptyLoss S X ≤ _
  linarith

def testCost (τ : ℝ) (X : Cells r k) (i j : Fin r) (A : PointSet k)
    (a : Fin k) (m : Fin r) :=
  (max (X i A+X j (insert a A)ᶜ-1) 0)^2*(X m {a}-emptyLoss (One.rest i j) X) ≤
    120*τ*(minor (X i A)+minor (X j (insert a A)ᶜ))

theorem head_test (hp : Parameters p) (ne : i ≠ j) (ha : 0 < α) (u : α ≤ p i) (v : α ≤ p j)
    (b : share p (One.rest i j) ≤ 1/2) (t : 0 < τ) (h : τ ≤ 1/3)
    (w : 2*share p (One.rest i j) ≤ τ*α^2) (d : Avoid D) (A : PointSet k)
    (a : Fin k) (m : Fin r) (hm : m ∈ One.rest i j) :
    testCost τ (sections p D) i j A a m := by
  let B := fun s => if s=m then {a} else splitHead i j A (insert a A)ᶜ s
  have bi : B i = A := by simp [B,splitHead,(mem_erase.mp (mem_erase.mp hm).2).1.symm]
  have bj : B j = (insert a A)ᶜ := by simp [B,splitHead,(mem_erase.mp hm).1.symm,ne.symm]
  have bm : B m = {a} := by simp [B]
  have e : univ.biUnion B = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases l : z = a
    · exact mem_biUnion.mpr ⟨m,mem_univ _,by simp [bm,l]⟩
    by_cases f : z ∈ A
    · exact mem_biUnion.mpr ⟨i,mem_univ _,by rwa [bi]⟩
    exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [bj,l,f]⟩
  have y := success_replace (D := D) hp B hm (fun s hs l => by
    simp [B,l,splitHead,(mem_erase.mp hs).1,(mem_erase.mp (mem_erase.mp hs).2).1])
  rw [bm] at y
  have g := success_square hp ne ha u v b t h w (tails_avoid d B e)
  simp only [mass,tails,bi,bj] at g
  exact (mul_le_mul_of_nonneg_left y (sq_nonneg _)).trans g
end Critical.TwoRow
