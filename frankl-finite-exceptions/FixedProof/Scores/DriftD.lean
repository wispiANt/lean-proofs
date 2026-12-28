module

public import FixedProof.Scores.DriftC

@[expose] public section

/-! The drift between the ranks `0` and `j` of a chain. -/
open Finset
open scoped Pointwise BigOperators

namespace Last.Sc
variable {n m d K : ℕ}

/-- places `lo ≤ x < hi` -/
def seg (n lo hi : ℕ) : Finset (Fin n) := univ.filter fun x => lo ≤ x.val ∧ x.val < hi

theorem mem_seg {lo hi : ℕ} {x : Fin n} : x ∈ seg n lo hi ↔ lo ≤ x.val ∧ x.val < hi := by simp [seg]
theorem card_seg {lo hi : ℕ} (h : hi ≤ n) : (seg n lo hi).card = hi - lo := card_seg' h

theorem seg_in {lo hi : ℕ} (h : hi ≤ m) : ∃ I, IsSide n m I ∧ seg n lo hi ⊆ I :=
  ⟨_, Or.inl rfl, fun x hx => by rw [mem_seg] at hx; rw [mem_inside]; omega⟩
theorem seg_out {lo hi : ℕ} (h : m ≤ lo) : ∃ I, IsSide n m I ∧ seg n lo hi ⊆ I :=
  ⟨_, Or.inr rfl, fun x hx => by rw [mem_seg] at hx; rw [mem_compl, mem_inside]; omega⟩

/-- between the ranks `K` and `a` -/
theorem start_drift {a : ℕ} (ham : a ≤ m) (had : a ≤ d) (hKm : K ≤ m) (hKd : K ≤ d) (hd : d + m ≤ n) {c : Fin n → ℝ} (hc : Centred m c)
    {α : Finset (Fin n) → ℝ} (hα : ∀ X, |α X| ≤ 1) {G G' : ℝ → ℝ} {G₁ G₂ : ℝ} (h1 : 0 ≤ G₁) (h2 : 0 ≤ G₂) (g1 : ∀ x, |G' x| ≤ G₁)
    (g2 : ∀ x y, |G y - G x - G' x * (y - x)| ≤ G₂ * (y - x) ^ 2) {ϱ : ℝ}
    (hϱ : K ≤ a → ((a - K : ℕ) : ℝ) / a + ((a - K : ℕ) : ℝ) / (n - m - (d - a) : ℕ) ≤ ϱ)
    (hϱ' : a ≤ K → ((K - a : ℕ) : ℝ) / (d - a : ℕ) + ((K - a : ℕ) : ℝ) / (m - a : ℕ) ≤ ϱ) :
    |avg n m fun σ => α (σ • start n m d a) * (G (lin c (σ • start n m d K)) - G (lin c (σ • start n m d a)))| ≤
      ϱ * √(avg n m fun σ => |α (σ • start n m d a)|) * (2 * G₁ * √(normSq c) + 8 * G₂ * normSq c) := by
  have N0 := normSq_nonneg c
  have E0 : 0 ≤ √(avg n m fun σ => |α (σ • start n m d a)|) * (2 * G₁ * √(normSq c) + 8 * G₂ * normSq c) := by positivity
  rcases le_total K a with h | h
  · have key := rank_drift (m := m) (X := start n m d a) (Q := seg n 0 a) (Q' := seg n (m + (d - a)) n) (J := seg n K a)
      (J' := seg n (m + (d - a)) (m + (d - K)))
      ⟨fun x hx y hy => by rw [mem_seg] at hx hy; omega, fun x hx y hy => by rw [mem_seg] at hx hy; rw [mem_start, mem_start]; omega⟩
      ⟨fun x hx y hy => by rw [mem_seg] at hx hy; omega, fun x hx y hy => by rw [mem_seg] at hx hy; rw [mem_start, mem_start]; omega⟩
      (seg_in ham) (seg_out (by omega)) (fun x hx => by rw [mem_seg] at hx ⊢; omega) (fun x hx => by rw [mem_seg] at hx ⊢; omega)
      (fun x hx => by rw [mem_seg] at hx; rw [mem_start]; omega)
      (disjoint_left.mpr fun x hx hx' => by rw [mem_seg] at hx; rw [mem_start] at hx'; omega) hc hα h1 h2 g1 g2
    have e : start n m d a \ seg n K a ∪ seg n (m + (d - a)) (m + (d - K)) = start n m d K := by
      ext x; simp only [mem_union, mem_sdiff, mem_seg, mem_start]; omega
    rw [e, card_seg (by omega), card_seg (by omega), card_seg (by omega), card_seg le_rfl] at key
    refine key.trans ?_
    rw [mul_assoc, mul_assoc ϱ]
    refine mul_le_mul_of_nonneg_right ?_ E0
    have := hϱ h
    rwa [Nat.sub_zero, show m + (d - K) - (m + (d - a)) = a - K by omega, show n - (m + (d - a)) = n - m - (d - a) by omega]
  · have key := rank_drift (m := m) (X := start n m d a) (Q := seg n m (m + (d - a))) (Q' := seg n a m) (J := seg n (m + (d - K)) (m + (d - a)))
      (J' := seg n a K)
      ⟨fun x hx y hy => by rw [mem_seg] at hx hy; omega, fun x hx y hy => by rw [mem_seg] at hx hy; rw [mem_start, mem_start]; omega⟩
      ⟨fun x hx y hy => by rw [mem_seg] at hx hy; omega, fun x hx y hy => by rw [mem_seg] at hx hy; rw [mem_start, mem_start]; omega⟩
      (seg_out le_rfl) (seg_in le_rfl) (fun x hx => by rw [mem_seg] at hx ⊢; omega) (fun x hx => by rw [mem_seg] at hx ⊢; omega)
      (fun x hx => by rw [mem_seg] at hx; rw [mem_start]; omega)
      (disjoint_left.mpr fun x hx hx' => by rw [mem_seg] at hx; rw [mem_start] at hx'; omega) hc hα h1 h2 g1 g2
    have e : start n m d a \ seg n (m + (d - K)) (m + (d - a)) ∪ seg n a K = start n m d K := by
      ext x; simp only [mem_union, mem_sdiff, mem_seg, mem_start]; omega
    rw [e, card_seg (by omega), card_seg (by omega), card_seg (by omega), card_seg (by omega)] at key
    refine key.trans ?_
    rw [mul_assoc, mul_assoc ϱ]
    refine mul_le_mul_of_nonneg_right ?_ E0
    have := hϱ' h
    rwa [show m + (d - a) - (m + (d - K)) = K - a by omega, show m + (d - a) - m = d - a by omega]

end Last.Sc
