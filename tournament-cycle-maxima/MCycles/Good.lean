module

public import MCycles.Basic

@[expose] public section

/-!
# Functionals of a tournament that are constant up to a small error

`Good K f`: up to a function of the order `n` alone, `f` is at most
`n ^ (K - 5) * (δ (n² σ + e) + C)`, for every `δ > 0`, with a constant `C` depending on `δ`.
-/

namespace SavchenkoEight
open Finset Matrix

/-- A real functional of the sign matrices of all orders. -/
abbrev Fn := ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → ℝ

/-- The budget of a tournament. -/
def bud {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := (n : ℝ) ^ 2 * sig A + ee A

theorem bud_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ bud A := by
  have := sig_nonneg A; have := ee_nonneg A; unfold bud; positivity

theorem oo_fin (n : ℕ) : oo (Fin n) = n := by simp [oo]

theorem IsSgn.bud_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : IsSgn A) (hn : 1 ≤ n) :
    bud A ≤ 2 * (n : ℝ) ^ 5 := by
  have a := h.sig_le
  have b := h.ee_le
  rw [oo_fin] at a b
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have c : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ n1 (by norm_num)
  have d : (n : ℝ) ^ 2 * sig A ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 3 := by gcongr
  unfold bud; nlinarith

def Good (K : ℕ) (f : Fn) : Prop := ∃ U : ℕ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsSgn A →
    (n : ℝ) ^ 5 * |f n A - U n| ≤ (n : ℝ) ^ K * (δ * bud A + C)

namespace Good
variable {K : ℕ} {f g : Fn}

theorem congr (hf : Good K f) (e : ∀ n A, 1 ≤ n → IsSgn A → f n A = g n A) : Good K g := by
  obtain ⟨U, hU⟩ := hf
  refine ⟨U, fun δ hδ => ?_⟩
  obtain ⟨C, C0, hC⟩ := hU δ hδ
  exact ⟨C, C0, fun n A hn hA => by rw [← e n A hn hA]; exact hC n A hn hA⟩

theorem zero : Good K (fun _ _ => 0) := by
  refine ⟨fun _ => 0, fun δ hδ => ⟨0, le_rfl, fun n A _ _ => ?_⟩⟩
  have := bud_nonneg A
  simp; positivity

theorem add (hf : Good K f) (hg : Good K g) : Good K (fun n A => f n A + g n A) := by
  obtain ⟨U, hU⟩ := hf
  obtain ⟨W, hW⟩ := hg
  refine ⟨fun n => U n + W n, fun δ hδ => ?_⟩
  obtain ⟨C, C0, hC⟩ := hU (δ / 2) (by linarith)
  obtain ⟨D, D0, hD⟩ := hW (δ / 2) (by linarith)
  refine ⟨C + D, by linarith, fun n A hn hA => ?_⟩
  have t : |f n A + g n A - (U n + W n)| ≤ |f n A - U n| + |g n A - W n| := by
    rw [show f n A + g n A - (U n + W n) = (f n A - U n) + (g n A - W n) by ring]
    exact abs_add_le _ _
  calc (n : ℝ) ^ 5 * |f n A + g n A - (U n + W n)|
      ≤ (n : ℝ) ^ 5 * |f n A - U n| + (n : ℝ) ^ 5 * |g n A - W n| := by
        rw [← mul_add]; gcongr
    _ ≤ _ := add_le_add (hC n A hn hA) (hD n A hn hA)
    _ = _ := by ring

/-- Multiplication by a function of `n` that is at most linear costs one power of `n`. -/
theorem lin (hf : Good K f) (c : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (hc : ∀ n, 1 ≤ n → |c n| ≤ B * n) :
    Good (K + 1) (fun n A => c n * f n A) := by
  obtain ⟨U, hU⟩ := hf
  refine ⟨fun n => c n * U n, fun δ hδ => ?_⟩
  obtain ⟨C, C0, hC⟩ := hU (δ / B) (by positivity)
  refine ⟨B * C, by positivity, fun n A hn hA => ?_⟩
  rw [← mul_sub, abs_mul]
  have h1 := hC n A hn hA
  have b := bud_nonneg A
  calc (n : ℝ) ^ 5 * (|c n| * |f n A - U n|) = |c n| * ((n : ℝ) ^ 5 * |f n A - U n|) := by ring
    _ ≤ (B * n) * ((n : ℝ) ^ K * (δ / B * bud A + C)) := by
        apply mul_le_mul (hc n hn) h1 (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

theorem smul (hf : Good K f) (c : ℝ) : Good K (fun n A => c * f n A) := by
  obtain ⟨U, hU⟩ := hf
  refine ⟨fun n => c * U n, fun δ hδ => ?_⟩
  obtain ⟨C, C0, hC⟩ := hU (δ / (|c| + 1)) (by positivity)
  refine ⟨(|c| + 1) * C, by positivity, fun n A hn hA => ?_⟩
  rw [← mul_sub, abs_mul]
  have h1 := hC n A hn hA
  calc (n : ℝ) ^ 5 * (|c| * |f n A - U n|) = |c| * ((n : ℝ) ^ 5 * |f n A - U n|) := by ring
    _ ≤ (|c| + 1) * ((n : ℝ) ^ K * (δ / (|c| + 1) * bud A + C)) := by
        apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = _ := by field_simp

theorem neg (hf : Good K f) : Good K (fun n A => -f n A) :=
  (hf.smul (-1)).congr fun n A _ _ => by ring

theorem sub (hf : Good K f) (hg : Good K g) : Good K (fun n A => f n A - g n A) :=
  (hf.add hg.neg).congr fun n A _ _ => by ring

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Fn) (h : ∀ i ∈ s, Good K (F i)) :
    Good K (fun n A => ∑ i ∈ s, F i n A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    refine ((h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))).congr ?_
    intro n A _ _; rw [sum_insert ha]

theorem div (hf : Good (K + 1) (fun n A => n * f n A)) : Good K f := by
  obtain ⟨U, hU⟩ := hf
  refine ⟨fun n => U n / n, fun δ hδ => ?_⟩
  obtain ⟨C, C0, hC⟩ := hU δ hδ
  refine ⟨C, C0, fun n A hn hA => ?_⟩
  have n1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hC n A hn hA
  have e : |(n : ℝ) * f n A - U n| = n * |f n A - U n / n| := by
    rw [show (n : ℝ) * f n A - U n = n * (f n A - U n / n) by field_simp, abs_mul,
      abs_of_pos n1]
  rw [e] at h1
  have : (n : ℝ) * ((n : ℝ) ^ 5 * |f n A - U n / n|) ≤ n * ((n : ℝ) ^ K * (δ * bud A + C)) := by
    calc _ = (n : ℝ) ^ 5 * (n * |f n A - U n / n|) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left this n1

theorem triv (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsSgn A → (n : ℝ) ^ 5 * |f n A| ≤ c * (n : ℝ) ^ K) : Good K f := by
  refine ⟨fun _ => 0, fun δ hδ => ⟨c, hc, fun n A hn hA => ?_⟩⟩
  have b := bud_nonneg A
  rw [sub_zero]
  refine (h n A hn hA).trans ?_
  rw [mul_comm]
  gcongr
  have : 0 ≤ δ * bud A := by positivity
  linarith

/-- An error with one more factor `1 / n` than the budget. -/
theorem small (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 1 ≤ n → IsSgn A → (n : ℝ) ^ 6 * |f n A| ≤ c * (n : ℝ) ^ K * bud A) :
    Good K f := by
  refine ⟨fun _ => 0, fun δ hδ => ⟨c * (2 * (c / δ) ^ 5), by positivity, fun n A hn hA => ?_⟩⟩
  have b := bud_nonneg A
  have n1 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_zero]
  have key : c * bud A ≤ n * (δ * bud A + c * (2 * (c / δ) ^ 5)) := by
    rcases le_total c (δ * n) with g | g
    · have : 0 ≤ (n : ℝ) * (c * (2 * (c / δ) ^ 5)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right g b]
    · have g' : (n : ℝ) ≤ c / δ := by rw [le_div_iff₀ hδ]; linarith
      have g5 : (n : ℝ) ^ 5 ≤ (c / δ) ^ 5 := by gcongr
      have b2 := hA.bud_le hn
      have n1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have t1 : c * bud A ≤ c * (2 * (c / δ) ^ 5) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      have t2 : 0 ≤ c * (2 * (c / δ) ^ 5) := by positivity
      have t3 : 0 ≤ δ * bud A := by positivity
      nlinarith
  have : (n : ℝ) * ((n : ℝ) ^ 5 * |f n A|) ≤
      n * ((n : ℝ) ^ K * (δ * bud A + c * (2 * (c / δ) ^ 5))) := by
    calc _ = (n : ℝ) ^ 6 * |f n A| := by ring
      _ ≤ _ := h n A hn hA
      _ = (n : ℝ) ^ K * (c * bud A) := by ring
      _ ≤ (n : ℝ) ^ K * (n * (δ * bud A + c * (2 * (c / δ) ^ 5))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left this n1

end Good
end SavchenkoEight
