module

public import Shen.Structure.Staircase.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Staircase
open Finset
open scoped Classical

variable {R C : Type*} [Fintype R] [Fintype C] {A : R → C → ℤ} {γ δ : ℝ}

/-- Ordered triples, including repeated coordinates. -/
def robustTriples (A : R → C → ℤ) (γ : ℝ) : Finset (C × C × C) :=
  univ.filter fun p => robust A γ p.1 p.2.1 p.2.2

theorem sparse_iff [Nonempty C] : sparse A γ ↔
    ((robustTriples A γ).card : ℝ) ≤ γ * (Fintype.card C : ℝ)^3 := by
  have hp : (0:ℝ) < Fintype.card C := by exact_mod_cast (Fintype.card_pos (α := C))
  have e : ((robustTriples A γ).card : ℝ) =
      ∑ x, ∑ y, ∑ z, if robust A γ x y z then (1:ℝ) else 0 := by
    simp only [robustTriples,card_filter,Fintype.sum_prod_type,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  rw [e]
  simp only [sparse,avg,div_eq_mul_inv,← sum_mul]
  simp only [← div_eq_mul_inv,div_le_iff₀ hp]
  ring_nf

theorem choose_size (hd : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ q : ℕ, 2 ≤ q ∧ δ ≤ error q (δ^4) ∧ error q (δ^4) ≤ 10 * δ := by
  let q := ⌊1 / δ⌋₊
  have hq : 2 ≤ q := by
    apply Nat.le_floor
    rw [le_div_iff₀ hd]
    norm_num
    linarith
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : (q:ℝ) * δ ≤ 1 :=
    (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg zero_le_one hd.le : 0 ≤ 1 / δ))
  have he' : 1 < ((q:ℝ) + 1) * δ :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (1/δ))
  have hsmall : 4 / (q:ℝ) ≤ 8 * δ := (div_le_iff₀ hq').mpr (by linarith)
  have hlarge : δ ≤ 4 / (q:ℝ) := (le_div_iff₀ hq').mpr (by linarith)
  have hcube : ((q:ℝ) * δ)^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hq'.le hd.le) he 3
  refine ⟨q,hq,?_,?_⟩
  · unfold error
    exact hlarge.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq'.le _)) (pow_nonneg hd.le _)))
  unfold error
  linarith only [hsmall, mul_le_mul_of_nonneg_right hcube hd.le]

variable {m n : ℕ} {B : Board m n}

theorem approximate_quartic_small (hs : ∀ i x, IsSign (B i x)) (hn : 0 < n)
    (hd : 0 < δ) (hu : δ ≤ 1/2)
    (sp : ((robustTriples B (δ^4)).card : ℝ) ≤ δ^4 * (n : ℝ)^3) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧ (SignedStaircase T ∨ Exceptional T) ∧
      (edits B T : ℝ) ≤ 10 * δ * m * n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨q,hq,_,he⟩ := choose_size hd hu
  have hsp : sparse B (δ^4) := sparse_iff.mpr (by simpa using sp)
  obtain ⟨T,ht,hc,hb⟩ := approximate hs hn hsp (pow_nonneg hd.le _) hq
  exact ⟨T,ht,hc,hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) (Nat.cast_nonneg _))⟩

/-- Factor ten for the full positive range, parametrized by the fourth root
of the robust-triple threshold. -/
theorem approximate_quartic (hs : ∀ i x, IsSign (B i x)) (hn : 0 < n)
    (hd : 0 < δ) (sp : ((robustTriples B (δ^4)).card : ℝ) ≤ δ^4 * (n : ℝ)^3) :
    ∃ T : Board m n, (∀ i x, IsSign (T i x)) ∧ (SignedStaircase T ∨ Exceptional T) ∧
      (edits B T : ℝ) ≤ 10 * δ * m * n := by
  by_cases hu : δ ≤ 1/2
  · exact approximate_quartic_small hs hn hd hu sp
  let T : Board m n := fun _ _ => 1
  have ht : SignedStaircase T :=
    ⟨fun _ => 1,fun _ => 1,fun _ => .inl rfl,fun _ => .inl rfl,
      fun _ _ => .inl (fun _ h => h)⟩
  have he : edits B T ≤ m * n := by
    unfold edits
    exact (card_le_univ _).trans (by simp)
  refine ⟨T,fun _ _ => .inl rfl,.inl ht,?_⟩
  calc
    _ ≤ (m:ℝ) * n := by exact_mod_cast he
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)

end BrualdiShen.Staircase
