module

public import FixedProof.Exchange.FieldProjection

@[expose] public section

/-! Apply the rectangular maximal inequality after fixing the independent relabelling. -/

open Finset MulOpposite
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {m N : ℕ}

theorem relabel_ce (u : Orders m N) (H : Subgroup (PositionGroup m N)) (F : Orders m N → ℝ)
    (w : Orders m N) :
    ce H F (u * w) - ce H F w = ce H (fun v => F (u * v) - F v) w := by
  rw [ce_sub]
  congr 1

theorem rect_choice_sq {I : Type*} (J : Finset I) (a b : I → ℤ) (A B : ℕ)
    (bounds : ∀ i ∈ J, 0 ≤ a i ∧ a i ≤ A ∧ 0 ≤ b i ∧ b i ≤ B)
    (F : Orders m N → ℝ) (i : Orders m N → I) (hi : ∀ w, i w ∈ J) :
    EE (fun w => (ce (prefixH m N (a (i w)) (b (i w))) F w)^2) ≤
      16 * EE (fun w => F w ^ 2) := by
  classical
  have ht := prefix_rect_max J a b A B F (fun i => ce (prefixH m N (a i) (b i)) F)
    (C := 1) zero_le_one bounds (fun _ _ _ => by rw [one_mul])
  refine (EE_mono fun w => ?_).trans (by simpa using ht)
  rw [← sq_abs (ce (prefixH m N (a (i w)) (b (i w))) F w)]
  have e : |ce (prefixH m N (a (i w)) (b (i w))) F w| ≤
      (insert 0 (J.image fun j => |ce (prefixH m N (a j) (b j)) F w|)).sup'
        (by simp) id := by
          apply le_sup' (id : ℝ → ℝ)
          exact mem_insert_of_mem (mem_image.2 ⟨i w, hi w, rfl⟩)
  exact pow_le_pow_left₀ (abs_nonneg _) e 2

theorem rect_residual_choice {I : Type*} (J : Finset I) (a b : I → ℤ) (A B : ℕ)
    (bounds : ∀ i ∈ J, 0 ≤ a i ∧ a i ≤ A ∧ 0 ≤ b i ∧ b i ≤ B)
    {amin bmin : ℤ} (low : ∀ i ∈ J, amin ≤ a i ∧ bmin ≤ b i)
    (F : Orders m N → ℝ) (i : Orders m N → I) (hi : ∀ w, i w ∈ J) :
    EE (fun w => (ce (prefixH m N (a (i w)) (b (i w))) F w - F w)^2) ≤
      34 * (EE (fun w => F w ^ 2) -
        EE (fun w => ce (prefixH m N amin bmin) F w ^ 2)) := by
  let H := prefixH m N amin bmin
  let G := fun w => F w - ce H F w
  have e (w : Orders m N) : ce (prefixH m N (a (i w)) (b (i w))) F w - F w =
      ce (prefixH m N (a (i w)) (b (i w))) G w - G w := by
    obtain ⟨ha, hb⟩ := low (i w) (hi w)
    have hsub : prefixH m N (a (i w)) (b (i w)) ≤ H := prefixH_anti ha hb
    simp only [G, ce_sub, ce_of_le hsub]
    ring
  have h := EE_mono (f := fun w => (ce (prefixH m N (a (i w)) (b (i w))) F w - F w)^2)
    (f' := fun w => 2 * ((ce (prefixH m N (a (i w)) (b (i w))) G w)^2 + G w ^ 2)) fun w => by
    rw [e]
    nlinarith [sq_nonneg (ce (prefixH m N (a (i w)) (b (i w))) G w + G w)]
  rw [EE_mul, EE_add] at h
  have q := rect_choice_sq J a b A B bounds G i hi
  have pe : EE (fun w => G w ^ 2) =
      EE (fun w => F w ^ 2) - EE (fun w => ce H F w ^ 2) := by
    have e' : (fun w => G w ^ 2) = fun w => F w ^ 2 -
        2 * (ce H F w * F w) + ce H F w ^ 2 := by funext w; dsimp [G]; ring
    have mult := EE_mul_ce (ce_meas (H := H) (f := F)) F
    have mult' : EE (fun w => ce H F w * F w) = EE (fun w => ce H F w ^ 2) := by
      simpa only [pow_two] using mult
    rw [e', EE_add, EE_sub, EE_mul, mult']
    ring
  change _ ≤ 34 * (EE (fun w => F w ^ 2) - EE (fun w => ce H F w ^ 2))
  rw [← pe]
  linarith

end Exchange
