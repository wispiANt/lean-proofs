module

public import SarvateZhang.StarLayer
public import SarvateZhang.ReducedStarLayers

@[expose] public section

namespace SarvateZhang

/-- Write each halved deficit below 3 * lam using layers with values 0,
3, and 6 at index one, and values 1 and 4 at index two. -/
theorem starLow_deficit_decomposition {lam D : ℕ} (hl : 5 ≤ lam) (hD : D < 3 * lam) :
    ∃ a₀ a₃ a₆ b₁ b₄ : ℕ,
      a₀ + a₃ + a₆ + 2 * b₁ + 2 * b₄ = lam ∧ 3 * a₃ + 6 * a₆ + b₁ + 4 * b₄ = D := by
  let r := D % 3
  let q := D / 3
  let L := lam - 2 * r
  have hr : r ≤ 2 := by dsimp [r]; omega
  have hq : q ≤ lam - 1 := by dsimp [q]; omega
  have hL : L + 2 * r = lam := by dsimp [L]; omega
  have hcap : q ≤ 2 * L + r := by omega
  let b₄ := q - 2 * L
  have hb : b₄ ≤ r := by dsimp [b₄]; omega
  let b₁ := r - b₄
  let j := q - b₄
  have hj : j ≤ 2 * L := by dsimp [j, b₄]; omega
  let a₃ := j % 2
  let a₆ := j / 2
  have ha : a₃ + a₆ ≤ L := by dsimp [a₃, a₆]; omega
  let a₀ := L - (a₃ + a₆)
  refine ⟨a₀, a₃, a₆, b₁, b₄, ?_, ?_⟩
  · dsimp [a₀, b₁]; omega
  · dsimp [a₃, a₆, j, b₁, b₄, r, q] at *
    omega

/-- Compose the low-end star layers once the two index-two
constructions are available at the requested order. -/
theorem starPartition_low_of_two_layers {s lam m : ℕ} (hs : s % 2 = 0) (hs28 : 28 ≤ s) (hl : 5 ≤ lam)
    (hm : m ≤ lam * (s - 3)) (hlow : lam * (s - 9) < m)
    (hpar : m % 2 = (lam * (s - 3)) % 2)
    (h₁ : NewPairPartition 2 s (2 * (s - 4)) (· = .star))
    (h₄ : NewPairPartition 2 s (2 * (s - 7)) (· = .star)) :
    NewPairPartition lam s m (· = .star) := by
  let D := (lam * (s - 3) - m) / 2
  have hD : m + 2 * D = lam * (s - 3) := by dsimp [D]; omega
  have hdiff : lam * (s - 3) = lam * (s - 9) + 6 * lam := by
    rw [show s - 3 = (s - 9) + 6 by omega, Nat.mul_add, Nat.mul_comm lam 6]
  obtain ⟨a₀, a₃, a₆, b₁, b₄, hindex, hval⟩ := starLow_deficit_decomposition hl (by omega : D < 3 * lam)
  have hA := (starPartition_roundRobin hs (by omega)).nsmul a₀
  have hB := (starPartition_gap_six hs (by omega)).nsmul a₃
  have hC := (starPartition_gap_twelve hs hs28).nsmul a₆
  have hK := (((hA.add hB).add hC).add (h₁.nsmul b₁)).add (h₄.nsmul b₄)
  refine hK.cast (by simp; omega) ?_
  have hlinear (a b : ℕ) (h : a + b = s - 3) (j : ℕ) :
      j * a + j * b = j * (s - 3) := by rw [← Nat.mul_add, h]
  have ha₃ := hlinear (s - 9) 6 (by omega) a₃
  have ha₆ := hlinear (s - 15) 12 (by omega) a₆
  have hb₁ := hlinear (s - 4) 1 (by omega) (2 * b₁)
  have hb₄ := hlinear (s - 7) 4 (by omega) (2 * b₄)
  have hsums := congrArg (fun z : ℕ => z * (s - 3)) hindex
  simp only [Nat.add_mul] at hsums
  rw [show b₁ * (2 * (s - 4)) = (2 * b₁) * (s - 4) by ring,
    show b₄ * (2 * (s - 7)) = (2 * b₄) * (s - 7) by ring]
  omega

#print axioms starPartition_low_of_two_layers

end SarvateZhang
