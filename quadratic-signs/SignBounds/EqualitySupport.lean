module
public import SignBounds.EqualityForward
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

namespace Rigidity

theorem same_mass (P R : Cube n → Prop) (h : ∀ x, P x → R x)
    (hm : prob P = prob R) (x : Cube n) : P x ↔ R x := by
  classical
  unfold prob at hm
  have hn : (Fintype.card (Cube n) : ℝ) ≠ 0 := by positivity
  have hl (y : Cube n) :
      (if P y then (1:ℝ) else 0) ≤ (if R y then (1:ℝ) else 0) := by
    by_cases hp : P y
    · simp [hp, h y hp]
    · simp [hp]; split <;> norm_num
  have he := (Finset.sum_eq_sum_iff_of_le (fun y _ => hl y)).mp
    ((div_left_inj₀ hn).mp hm) x (Finset.mem_univ x)
  exact ⟨h x, fun hx => by by_contra hp; simp [hx, hp] at he⟩

theorem agree_mass (ι : Fin 4 ↪ Fin n) (σ : Cube 4) :
    prob (fun x => (∀ i, x (ι i) = σ i) ∨ (∀ i, x (ι i) = !(σ i))) = 1/8 := by
  let f (x : Cube n) :=
    let y := fun i => sign (σ i) * sign (x (ι i))
    (1:ℝ)*(y 0*y 1 + y 2*y 3) + 1*(y 0*y 2 + y 1*y 3) + 1*(y 0*y 3 + y 1*y 2)
  have hf : extremal f := by
    refine ⟨ι,σ,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,fun _ => rfl⟩
  refine Eq.trans (congrArg prob (funext fun x => propext ?_)) (extremal_prob hf)
  unfold f
  symm
  apply (four_iff 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => sign (σ i) * sign (x (ι i))) (fun i => signed _ _)).trans
  simp only [same, opposite]

theorem align (a : ℝ) (b d : Bool) (h : 0 < sign d * (a * sign b)) :
    b = if d then decide (0 < a) else !decide (0 < a) := by
  cases b <;> cases d <;> norm_num [sign] at * <;> linarith

end Rigidity
open Rigidity

theorem agree_of_linear (B : Mat n) (d i j k : Fin n) (a : Fin n → ℝ)
    (hdi : d ≠ i) (hdj : d ≠ j) (hdk : d ≠ k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (_hi : a i ≠ 0) (_hj : a i ^ 2 = a j ^ 2) (_hk : a i ^ 2 = a k ^ 2)
    (hp : prob (fun x => centered B x > 0) = 1/8)
    (h : ∀ x, centered B x > 0 → 0 < sign (x d) * (a i * sign (x i)) ∧
      a i * sign (x i) = a j * sign (x j) ∧ a i * sign (x i) = a k * sign (x k)) :
    ∃ (ι : Fin 4 ↪ Fin n) (σ : Cube 4),
      ∀ x, centered B x > 0 ↔ (∀ t, x (ι t) = σ t) ∨ (∀ t, x (ι t) = !(σ t)) := by
  let ι : Fin 4 ↪ Fin n := ⟨![d,i,j,k], by
    intro s t hs
    fin_cases s <;> fin_cases t <;>
      simp [hdi, hdj, hdk, hij, hik, hjk, hdi.symm, hdj.symm, hdk.symm, hij.symm, hik.symm,
        hjk.symm] at hs ⊢⟩
  let σ : Cube 4 := ![true, decide (0 < a i), decide (0 < a j), decide (0 < a k)]
  refine ⟨ι,σ,same_mass _ _ ?_ (hp.trans (agree_mass ι σ).symm)⟩
  intro x hx
  obtain ⟨hi,hj,hk⟩ := h x hx
  have h1 := align _ _ _ hi
  have h2 := align (a j) (x j) (x d) (by rw [← hj]; exact hi)
  have h3 := align (a k) (x k) (x d) (by rw [← hk]; exact hi)
  cases hd : x d
  · right
    intro t
    change x (![d,i,j,k] t) = _
    fin_cases t <;> simp [σ, h1, h2, h3, hd]
  · left
    intro t
    change x (![d,i,j,k] t) = _
    fin_cases t <;> simp [σ, h1, h2, h3, hd]

end QuadraticSigns
