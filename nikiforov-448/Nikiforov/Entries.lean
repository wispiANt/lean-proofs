module

public import Nikiforov.Moments
public import Nikiforov.Intertwine
public import Nikiforov.EntryStep

public section
open Matrix Finset Nikiforov.Balanced Nikiforov.Cloning
open scoped Classical
namespace Nikiforov.Completion
variable {n r : ℕ} {z : Fin r → ℝ} {k a b : Fin r} {q ρ : ℝ}

theorem functional (f : ℝ → ℝ) :
    lift (symmetric z) f a b / (Real.sqrt (z a)*Real.sqrt (z b)) =
      ∑ i, f (lam z i)*wt z a b i := by
  simp [lift, basis, Matrix.mul_apply, diagonal_apply, wt, Balanced.vec, lam, ← mul_div_assoc,
    ← sum_div, mul_comm, mul_assoc]

theorem Normal.margin (h : Normal z k) (hd : total z ≤ base r+1/5)
    (hq : 0 < q) (hu : q < 1) (hab : a ≠ b) :
    (61/100+q/10)*(1-q/2+q/2*(∑ i, lam z i^3*wt z a b i)) <
      ∑ i, g q (lam z i)*wt z a b i := by
  obtain ⟨h₀,h₁⟩ := moments h.pos hab
  have hr : (3:ℝ) ≤ r := by exact_mod_cast h.rank
  have hp : 0 < (r:ℝ)-1 := by linarith
  have hs : z a+z b ≤ total z := by
    rw [total,← sum_erase_add _ _ (mem_univ b)]
    exact add_le_add (single_le_sum (fun i _ => (h.pos i).le) (mem_erase.mpr ⟨hab,mem_univ _⟩)) le_rfl
  exact entry_margin hq hu (h.pos a) (h.pos b)
    (show base r ∈ Set.Icc (1:ℝ) (3/2) from
      ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩)
    hs hd h.mass.1 h.mass.2 _ _ (cube h h₀ h₁ (h.weights a b))
    (fractional h hq hu (h.pos a) (h.pos b) h₀ h₁ (h.weights a b))

theorem entries (c : Fin n → Fin r) (hr : 0 < ρ) (hs : ∀ i, sizes c i = ρ*z i)
    (h : Normal z k) (hd : total z ≤ base r+1/5) (hq : 0 < q) (hu : q < 1) :
    Entry (complete c) q ρ := by
  intro i j hij
  have hf := entry_formula c hr hs h.pos (fun t => |t|^q) (g q) (ρ^q)
    (fun t => by rw [g,abs_mul,abs_of_pos hr,Real.mul_rpow hr.le (abs_nonneg _)]; ring) i j
  rw [show (fun t : ℝ => |t|^q*t) = g q by ext; rw [g,mul_comm], functional] at hf
  have hm := entry_formula c hr hs h.pos (fun t => t^2) (fun t => t^3) (ρ^2)
    (fun t => by ring) i j
  rw [show (fun t : ℝ => t^2*t) = fun t => t^3 by ext; ring,lift_pow,functional] at hm
  rw [hf,hm,mul_assoc]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [show ∀ u : ℝ, q/(2*ρ^2)*(ρ^2*u) = q/2*u by intro u; field_simp]
  exact h.margin hd hq hu (show c i ≠ c j from hij)

end Nikiforov.Completion
