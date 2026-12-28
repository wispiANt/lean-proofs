module

public import Joined.WindowHomogeneous.PairSlots

@[expose] public section

/-! Moments of two fresh labels, for centred scores with `dΣv² = N-1`. -/

namespace WindowHomogeneous

open Finset
open scoped BigOperators

variable {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
variable [Nonempty (Q ≃ L)] {v : L → ℝ} {e e₁ e₂ : Q}

theorem arrMean_const (c : ℝ) : arrMean (fun _ : Q ≃ L => c) = c := by
  unfold arrMean
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (by exact_mod_cast Fintype.card_pos.ne')

theorem arrMean_label (f : L → ℝ) (e : Q) :
    arrMean (fun p : Q ≃ L => f (p e)) = (∑ x, f x)/Fintype.card L := by
  have hP : (0:ℝ) < Fintype.card (Q ≃ L) := by exact_mod_cast Fintype.card_pos
  have : Nonempty L := (Classical.arbitrary (Q ≃ L)).symm.nonempty_congr.mpr ⟨e⟩
  have hN : (0:ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have h : (Fintype.card L : ℝ)*(∑ p : Q ≃ L, f (p e)) =
      (∑ x, f x)*Fintype.card (Q ≃ L) := by
    calc _ = (Fintype.card L : ℝ)*∑ p : Q ≃ L, ∑ x, f x*(if x = p e then (1:ℝ) else 0) := by
          congr 1; exact sum_congr rfl fun p _ => by simp
      _ = ∑ x, f x*((Fintype.card L : ℝ)*∑ p : Q ≃ L, if x = p e then (1:ℝ) else 0) := by
          rw [sum_comm,mul_sum]
          exact sum_congr rfl fun x _ => by rw [← mul_sum]; ring
      _ = _ := by rw [sum_mul]; exact sum_congr rfl fun x _ => by rw [sum_match]
  unfold arrMean
  rw [div_eq_div_iff hP.ne' hN.ne']; linarith

/-- `(N-1)E[f(x)v(y)] = -E[f(x)v(x)]` for distinct fresh labels and `Σv = 0`. -/
theorem arrMean_cross (he : e₁ ≠ e₂) (hv : ∑ x, v x = 0) (f : L → ℝ) :
    ((Fintype.card L : ℝ)-1)*arrMean (fun p : Q ≃ L => f (p e₁)*v (p e₂)) =
      -((∑ x, f x*v x)/Fintype.card L) := by
  have hcard : Fintype.card Q = Fintype.card L :=
    Fintype.card_congr (Classical.arbitrary (Q ≃ L))
  have h₁ (t : Q) (ht : t ∈ univ.erase e₁) :
      arrMean (fun p : Q ≃ L => f (p e₁)*v (p t)) =
        arrMean (fun p : Q ≃ L => f (p e₁)*v (p e₂)) := by
    rw [← arrMean_relabel (Equiv.swap e₂ t) (fun p : Q ≃ L => f (p e₁)*v (p t))]
    congr 1; funext p
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne he (mem_erase.mp ht).1.symm]
  have h₂ : ∑ t, arrMean (fun p : Q ≃ L => f (p e₁)*v (p t)) = 0 := by
    unfold arrMean
    rw [← sum_div,sum_comm]
    have (p : Q ≃ L) : ∑ t, f (p e₁)*v (p t) = 0 := by
      rw [← mul_sum,p.sum_comp v,hv,mul_zero]
    simp [this]
  rw [← add_sum_erase _ _ (mem_univ e₁),sum_congr rfl h₁,sum_const,
    card_erase_of_mem (mem_univ _),card_univ,hcard,nsmul_eq_mul,
    arrMean_label (fun x => f x*v x)] at h₂
  have hpos : 1 ≤ Fintype.card L := by
    rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨e₁⟩
  push_cast [Nat.cast_sub hpos] at h₂
  linarith

/-- `E(x-y)² = 2/d`. -/
theorem gap_square (he : e₁ ≠ e₂) {d : ℝ} (hd : 0 < d) (hN : 1 < Fintype.card L)
    (hv : ∑ x, v x = 0) (hn : d*∑ x, (v x)^2 = (Fintype.card L : ℝ)-1) :
    arrMean (fun p : Q ≃ L => (v (p e₁)-v (p e₂))^2/2) = 1/d := by
  have hN₁ : (0:ℝ) < (Fintype.card L : ℝ)-1 := by
    have : (1:ℝ) < Fintype.card L := by exact_mod_cast hN
    linarith
  have h₁ := arrMean_cross he hv v
  have h₂ := arrMean_label (Q := Q) (fun x => (v x)^2) e₁
  have h₃ := arrMean_label (Q := Q) (fun x => (v x)^2) e₂
  have h₄ : arrMean (fun p : Q ≃ L => (v (p e₁)-v (p e₂))^2/2) =
      1/2*arrMean (fun p : Q ≃ L => (v (p e₁))^2)+1/2*arrMean (fun p : Q ≃ L => (v (p e₂))^2)-
        arrMean (fun p : Q ≃ L => v (p e₁)*v (p e₂)) := by
    rw [← arrMean_mul,← arrMean_mul,← arrMean_add,← arrMean_sub]
    congr 1; funext p; ring
  have h₅ : (∑ x, v x*v x) = ∑ x, (v x)^2 := sum_congr rfl fun x _ => by ring
  rw [h₅] at h₁
  rw [h₄,h₂,h₃]
  have hs : (∑ x, (v x)^2) = ((Fintype.card L : ℝ)-1)/d := by field_simp; linarith
  have h₆ : arrMean (fun p : Q ≃ L => v (p e₁)*v (p e₂)) =
      -((∑ x, (v x)^2)/Fintype.card L)/((Fintype.card L : ℝ)-1) := by
    field_simp at h₁ ⊢; linarith
  rw [h₆,hs]
  have : (0:ℝ) < Fintype.card L := by linarith
  field_simp; ring

/-- `E[(x-y)²(x+y)/4] = Σv³/(2(N-1))`. -/
theorem gap_cubic (he : e₁ ≠ e₂) (hN : 1 < Fintype.card L) (hv : ∑ x, v x = 0) :
    arrMean (fun p : Q ≃ L => (v (p e₁)-v (p e₂))^2*(v (p e₁)+v (p e₂))/4) =
      (∑ x, (v x)^3)/(2*((Fintype.card L : ℝ)-1)) := by
  have hN₁ : (0:ℝ) < (Fintype.card L : ℝ)-1 := by
    have : (1:ℝ) < Fintype.card L := by exact_mod_cast hN
    linarith
  have h₁ := arrMean_cross he hv (fun x => (v x)^2)
  have h₁' := arrMean_cross he.symm hv (fun x => (v x)^2)
  have h₂ := arrMean_label (Q := Q) (fun x => (v x)^3) e₁
  have h₃ := arrMean_label (Q := Q) (fun x => (v x)^3) e₂
  have h₄ : arrMean (fun p : Q ≃ L => (v (p e₁)-v (p e₂))^2*(v (p e₁)+v (p e₂))/4) =
      1/4*arrMean (fun p : Q ≃ L => (v (p e₁))^3)+1/4*arrMean (fun p : Q ≃ L => (v (p e₂))^3)-
        1/4*arrMean (fun p : Q ≃ L => (v (p e₁))^2*v (p e₂))-
        1/4*arrMean (fun p : Q ≃ L => (v (p e₂))^2*v (p e₁)) := by
    rw [← arrMean_mul,← arrMean_mul,← arrMean_mul,← arrMean_mul,← arrMean_add,← arrMean_sub,
      ← arrMean_sub]
    congr 1; funext p; ring
  have h₅ : (∑ x, (v x)^2*v x) = ∑ x, (v x)^3 := sum_congr rfl fun x _ => by ring
  rw [h₅] at h₁ h₁'
  have h₆ : arrMean (fun p : Q ≃ L => (v (p e₁))^2*v (p e₂)) =
      -((∑ x, (v x)^3)/Fintype.card L)/((Fintype.card L : ℝ)-1) := by
    rw [eq_div_iff hN₁.ne']; linarith
  have h₇ : arrMean (fun p : Q ≃ L => (v (p e₂))^2*v (p e₁)) =
      -((∑ x, (v x)^3)/Fintype.card L)/((Fintype.card L : ℝ)-1) := by
    rw [eq_div_iff hN₁.ne']; linarith
  have : (0:ℝ) < Fintype.card L := by linarith
  rw [h₄,h₂,h₃,h₆,h₇]
  field_simp; ring

end WindowHomogeneous
