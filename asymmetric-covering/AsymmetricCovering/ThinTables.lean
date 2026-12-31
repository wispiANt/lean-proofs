module
public import AsymmetricCovering.ThinBlock

/-! Project the coin experiments onto exclusion tables and take independent
products. This leaves correlations inside a block unrestricted. -/
@[expose] public section
namespace AsymmetricCovering.Thin
open Finset
open scoped Classical
noncomputable section

variable {Ω T A B : Type} [Fintype Ω] [Fintype T]

def push (p : Ω → ℝ) (f : Ω → T) (t : T) := ∑ x, if f x = t then p x else 0

theorem push_eval (p : Ω → ℝ) (f : Ω → T) (g : T → ℝ) :
    ∑ t, push p f t * g t = ∑ x, p x * g (f x) := by
  simp only [push,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem push_total (p : Ω → ℝ) (f : Ω → T) : ∑ t, push p f t = ∑ x, p x := by
  simpa using push_eval p f (fun _ => 1)

theorem push_event (p : Ω → ℝ) (f : Ω → T) (E : T → Prop) :
    (∑ t, if E t then push p f t else 0) = ∑ x, if E (f x) then p x else 0 := by
  simpa only [mul_ite,mul_one,mul_zero] using push_eval p f
    (fun t => if E t then 1 else 0)

omit [Fintype T] in
theorem push_nonneg {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x) (f : Ω → T) (t : T) :
    0 ≤ push p f t := by
  apply sum_nonneg
  intro x _
  split
  · exact hp _
  · exact le_rfl

variable [Fintype A] [DecidableEq A]

theorem exclude_law {V : Ω → Set A} {m : Ω × Coins A → ℝ} {τ β : ℝ}
    (h : Law V m τ β) :
    (∀ s, 0 ≤ push m (forbid V) s) ∧
    (∑ s, push m (forbid V) s = 1) ∧
    ∀ a : A, (∑ s, if a ∈ s then push m (forbid V) s else 0) = β := by
  exact ⟨push_nonneg h.nonneg _,(push_total _ _).trans h.total,
    fun a => (push_event m (forbid V) (fun s => a ∈ s)).trans (h.b_mass a)⟩

theorem expected_permits {V : Ω → Set A} {m : Ω × Coins A → ℝ} {τ β : ℝ}
    (h : Law V m τ β) :
    ∑ z, m z * ((univ.filter fun a => a ∈ permit V z).card : ℝ) =
      Fintype.card A * τ := by
  simp only [← sum_boole,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [h.p_mass,sum_const,nsmul_eq_mul,card_univ]

variable [Fintype B] [DecidableEq B]

omit [Fintype T] in
theorem push_product (p : B → Ω → ℝ) (f : B → Ω → T) (t : B → T) :
    push (Cells.mass p) (fun z b => f b (z b)) t =
      Cells.mass (fun b => push (p b) (f b)) t := by
  let g := fun b x => if f b x = t b then p b x else 0
  have he (x : B → Ω) : (if (fun b => f b (x b)) = t then Cells.mass p x else 0) =
      Cells.mass g x := by
    split
    · rename_i h
      exact prod_congr rfl fun b _ => (ite_eq_left (congrFun h b)).symm
    · rename_i h
      have : ∃ b, f b (x b) ≠ t b := by
        by_contra! hn
        exact h (funext hn)
      obtain ⟨b,hb⟩ := this
      exact (prod_eq_zero (mem_univ b) (show g b (x b) = 0 by simp [g,hb])).symm
  unfold push
  trans ∑ x, Cells.mass g x
  · refine sum_congr rfl fun x _ => ?_
    convert he x using 2
  rw [Cells.total]
  rfl

end
end AsymmetricCovering.Thin
