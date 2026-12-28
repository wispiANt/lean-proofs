module

public import BoundProof.First45.Fam
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
namespace First45


def Good (r n N P : ℕ) (s : ℝ) (X : Finset ℕ) : Prop :=
  ∀ h ≤ n, |(h:ℝ) - P| / (2*r) - s ≤ (X \ range h).card - ((N:ℝ) - h)/r

variable {r t n d N : ℕ} {D : Finset (Finset ℕ)} {X X' : Finset ℕ}

theorem step_card (X : Finset ℕ) (h : ℕ) : (X \ range h).card ≤ (X \ range (h+1)).card + 1 := by
  have : X \ range h ⊆ insert h (X \ range (h+1)) := by
    intro x hx
    simp only [mem_sdiff, mem_range, mem_insert] at hx ⊢
    by_cases h1 : x = h
    · exact .inl h1
    · exact .inr ⟨hx.1, by omega⟩
  exact (card_le_card this).trans (card_insert_le _ _)

/-- **Lemma 4.1.** -/
theorem class_exists (F : Fam r t n d D) (hN : N + t = n) (hr : 1 ≤ r) (hX : X ∈ D) :
    ∃ j, r*j ≤ N ∧ (X \ range (N - r*j)).card = j := by
  obtain ⟨h, h1, h2⟩ := F.wit (fun _ => X) fun _ => hX
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have key : ∀ m, h + r * (X \ range h).card ≤ N → N ≤ h + m → ∃ c, h ≤ c ∧ c + r * (X \ range c).card = N := by
    intro m
    induction m generalizing h with
    | zero => 
      intro h3 h4
      refine ⟨h, le_rfl, ?_⟩
      omega
    | succ m ih =>
      intro h3 h4
      by_cases he : h + r * (X \ range h).card = N
      · exact ⟨h, le_rfl, he⟩
      have h5 : (X \ range (h+1)).card ≤ (X \ range h).card :=
        card_le_card (sdiff_subset_sdiff le_rfl (range_mono (by omega)))
      have h6 := Nat.mul_le_mul_left r h5
      by_cases hn : h + 1 ≤ n
      · obtain ⟨c, c1, c2⟩ := ih (h+1) hn (by omega) (by omega) (by omega)
        exact ⟨c, by omega, c2⟩
      · omega
  obtain ⟨c, -, hc⟩ := key N (by omega) (by omega)
  refine ⟨(X \ range c).card, by omega, ?_⟩
  rw [show N - r * (X \ range c).card = c by omega]

theorem two_sum (m q a b : ℕ) : ∑ i : Fin (m+q), (if i.val < m then a else b) = m*a + q*b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then a else b), sum_range_add]
  congr 1
  · rw [sum_congr rfl fun x hx => ite_eq_left (mem_range.mp hx)]; simp
  · rw [sum_congr rfl fun x _ => ite_eq_right (by omega)]; simp

/-- **Lemma 4.2 (two rows).** -/
theorem two_rows (F : Fam r t n d D) (hN : N + t = n) (hr : 3 ≤ r) (hX : X ∈ D) (hX' : X' ∈ D) {j j' : ℕ} {s : ℝ}
    (hj : r*j ≤ N) (hj' : r*j' ≤ N) (g : Good r n N (N-r*j) s X) (g' : Good r n N (N-r*j') s X') :
    |(j:ℝ) - j'| ≤ 6*s := by
  obtain ⟨q, hq⟩ : ∃ q, r = r/2 + q := ⟨r - r/2, by omega⟩
  set m := r/2
  have hw : ∃ h ≤ n, h + (m * (X \ range h).card + q * (X' \ range h).card) + t ≤ n := by
    obtain ⟨h, h1, h2⟩ := F.wit (fun i => if i.val < m then X else X') fun i => by split_ifs <;> assumption
    refine ⟨h, h1, ?_⟩
    have h3 : ∑ i : Fin r, ((if i.val < m then X else X') \ range h).card = m * (X \ range h).card + q * (X' \ range h).card := by
      have h4 := two_sum m q (X \ range h).card (X' \ range h).card
      rw [← hq] at h4
      rw [← h4]
      exact sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [h3] at h2; exact h2
  obtain ⟨h, h1, h2⟩ := hw
  have e1 := g h h1; have e2 := g' h h1
  have h3 : (h:ℝ) + (m * (X \ range h).card + q * (X' \ range h).card) ≤ N := by exact_mod_cast (by omega : h + (m * (X \ range h).card + q * (X' \ range h).card) ≤ N)
  have hrr : (r:ℝ) = m + q := by exact_mod_cast hq
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hm : (r:ℝ)/3 ≤ m := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : r ≤ m*3)
  have hq' : (r:ℝ)/3 ≤ q := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : r ≤ q*3)
  rw [Nat.cast_sub hj, Nat.cast_mul] at e1; rw [Nat.cast_sub hj', Nat.cast_mul] at e2
  set a : ℝ := ((X \ range h).card : ℝ); set b : ℝ := ((X' \ range h).card : ℝ)
  set u : ℝ := |(h:ℝ) - (N - r*j)| with hu
  set v : ℝ := |(h:ℝ) - (N - r*j')| with hv
  have u0 : 0 ≤ u := abs_nonneg _
  have v0 : 0 ≤ v := abs_nonneg _
  have huv : r * |(j:ℝ) - j'| ≤ u + v := by
    have e : r * |(j:ℝ) - j'| = |r * ((j:ℝ) - j')| := by rw [abs_mul, abs_of_pos hr0]
    rw [e]
    have := abs_sub (((h:ℝ) - (N - r*j))) (h - (N - r*j'))
    rwa [show (h:ℝ) - (N - r*j) - (h - (N - r*j')) = r * (j - j') by ring] at this
  have k1 : m * (u/(2*r) - s) + q * (v/(2*r) - s) ≤ m * (a - (N-h)/r) + q * (b - (N-h)/r) := by gcongr
  have k2 : m * (a - ((N:ℝ)-h)/r) + q * (b - (N-h)/r) ≤ 0 := by
    have : m * (a - ((N:ℝ)-h)/r) + q * (b - (N-h)/r) = (h + (m*a+q*b)) - N := by
      have : ((m:ℝ)+q) * ((N-h)/r) = N - h := by rw [← hrr]; field_simp
      linear_combination -this
    rw [this]; linarith
  have k3 : (r:ℝ)/3 * (u/(2*r)) + r/3 * (v/(2*r)) ≤ m * (u/(2*r)) + q * (v/(2*r)) := by gcongr
  have k4 : (r:ℝ)/3 * (u/(2*r)) + r/3 * (v/(2*r)) = (u+v)/6 := by field_simp; ring
  have k5 : r * |(j:ℝ) - j'| ≤ r * (6*s) := by nlinarith
  exact le_of_mul_le_mul_left k5 hr0

theorem Good.mono {P : ℕ} {s s' : ℝ} (g : Good r n N P s X) (h : s ≤ s') : Good r n N P s' X :=
  fun c hc => by have := g c hc; linarith

/-- every set has a finite error -/
theorem good_top (P : ℕ) (X : Finset ℕ) (hr : 1 ≤ r) (hN : N ≤ n) (hP : P ≤ n) : Good r n N P (2*n) X := by
  intro h hh
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (h:ℝ) ≤ n := by exact_mod_cast hh
  have h2 : (N:ℝ) ≤ n := by exact_mod_cast hN
  have h3 : (P:ℝ) ≤ n := by exact_mod_cast hP
  have h4 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have h5 : (0:ℝ) ≤ P := Nat.cast_nonneg _
  have h6 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have h7 : |(h:ℝ) - P| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have h8 : |(h:ℝ) - P|/(2*r) ≤ n := (div_le_self (abs_nonneg _) (by linarith)).trans h7
  have h9 : ((N:ℝ) - h)/r ≤ n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have : (0:ℝ) ≤ (X \ range h).card := Nat.cast_nonneg _
  linarith

end First45
