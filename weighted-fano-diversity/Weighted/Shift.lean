module

public import Weighted.Definitions
public import Weighted.Families

@[expose] public section

open Finset UniformEMC
namespace Weighted
variable {n : ℕ} {A B : Family n} {i j : Fin n}

lemma Cross.symm (h : Cross A B) : Cross B A :=
  fun Y hy X hx d => h X hx Y hy d.symm

private lemma moved_cross (h : Cross A B) {X Y : PointSet n}
    (hx : X ∈ shift i j A) (hn : X ∉ A) (hy : Y ∈ shift i j B)
    (d : Disjoint X Y) : False := by
  obtain ⟨hi, -, hs⟩ := new_member hx hn
  have hiy := disjoint_left.mp d hi
  have old : Y ∈ B := by
    by_contra e
    exact hiy (new_member hy e).1
  apply h _ hs (swapSet i j Y) _ (disjoint_swapSet.mpr d)
  by_cases hj : j ∈ Y
  · rcases mem_shift.mp hy with h' | ⟨Z, -, hz, rfl⟩
    · rw [← shiftSet_of_pos hj hiy]; exact h'.2
    · exact (hz old).elim
  rwa [swapSet_of_notMem hiy hj]

theorem Cross.shiftBoth (h : Cross A B) (i j : Fin n) :
    Cross (shift i j A) (shift i j B) := by
  intro X hx Y hy d
  by_cases a : X ∈ A
  · by_cases b : Y ∈ B
    · exact h _ a _ b d
    exact moved_cross h.symm hy b hx d.symm
  exact moved_cross h hx a hy d

def Cap (A : Family n) := ∀ x, 10 * deg A x ≤ #A
def Light (A : Family n) (x : Fin n) := 20 * deg A x ≤ #A

lemma cap_shift (h : Cap A) (hi : Light A i) (hj : Light A j) :
    Cap (shift i j A) := by
  intro x
  rw [card_shift]
  have eq : deg (shift i j A) x =
      ∑ X ∈ A, if x ∈ (if shiftSet i j X ∈ A then X else shiftSet i j X)
        then 1 else 0 := by
    unfold deg
    rw [card_filter, sum_shift, sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro X _
    split_ifs <;> simp_all
  rw [eq]
  by_cases e : x = i
  · subst x
    apply le_trans _ (show 10 * (deg A i + deg A j) ≤ #A by unfold Light at *; omega)
    unfold deg
    rw [card_filter, card_filter, ← sum_add_distrib]
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro X _
    unfold shiftSet
    split_ifs <;> simp_all
  apply le_trans _ (h x)
  unfold deg
  rw [card_filter]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro X _
  unfold shiftSet
  split_ifs <;> simp_all

def OnLayer (U : PointSet n) (r : ℕ) (A : Family n) :=
  ∀ X ∈ A, X ⊆ U ∧ #X = r

lemma OnLayer.shifted {U : PointSet n} {r : ℕ} (h : OnLayer U r A)
    (hi : i ∈ U) (j : Fin n) : OnLayer U r (shift i j A) := by
  intro X hx
  refine ⟨?_, sized_shift (fun Z hz => (h Z hz).2) X hx⟩
  rcases mem_shift.mp hx with e | ⟨Z, hz, -, rfl⟩
  · exact (h X e.1).1
  unfold shiftSet
  split
  · exact insert_subset hi ((erase_subset _ _).trans (h Z hz).1)
  exact (h Z hz).1

theorem simultaneous {U : PointSet n} {r s : ℕ}
    (a : OnLayer U r A) (b : OnLayer U s B)
    (c : Cross A B) (ca : Cap A) (cb : Cap B) :
    ∃ F G : Family n, OnLayer U r F ∧ OnLayer U s G ∧ #F = #A ∧ #G = #B ∧
      Cross F G ∧ Cap F ∧ Cap G ∧ ∀ i ∈ U, ∀ j ∈ U, i < j →
        Light F i → Light F j → Light G i → Light G j →
        shift i j F = F ∧ shift i j G = G := by
  induction hw : weight A + weight B using Nat.strong_induction_on generalizing A B with
  | _ w ih =>
    subst w
    by_cases fix : ∀ i ∈ U, ∀ j ∈ U, i < j →
        Light A i → Light A j → Light B i → Light B j →
        shift i j A = A ∧ shift i j B = B
    · exact ⟨A,B,a,b,rfl,rfl,c,ca,cb,fix⟩
    simp only [not_forall, not_and] at fix
    obtain ⟨i, hi, j, _, ij, ai, aj, bi, bj, ne⟩ := fix
    have lt : weight (shift i j A) + weight (shift i j B) < weight A + weight B := by
      by_cases ha : shift i j A = A
      · rw [ha]
        exact Nat.add_lt_add_left (weight_shift_lt ij (ne ha)) _
      have := weight_shift_lt ij ha
      by_cases hb : shift i j B = B
      · rw [hb]; omega
      have := weight_shift_lt ij hb
      omega
    simpa only [card_shift] using ih _ lt (a.shifted hi j) (b.shifted hi j)
      (c.shiftBoth i j) (cap_shift ca ai aj) (cap_shift cb bi bj) rfl
end Weighted
