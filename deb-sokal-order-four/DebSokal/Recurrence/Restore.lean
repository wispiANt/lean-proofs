module

public import DebSokal.OrderFour.FillGaps
public import DebSokal.Recurrence.RowZero

/-!
# Restoring the initial unit row

Subtract one from every positive row index to apply the triangular support theorem. When
the selected rows include zero, expansion along the unit row reduces the minor size or
forces a zero determinant.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Join
open Triangles

def Supported (M : Array2) (n : ℕ) := ∀ (r c : Fin n → ℕ), StrictMono r → StrictMono c →
  0 ≤ Triangles.det M r c ∧
    (0 < Triangles.det M r c ↔ ∀ i, c i < r i ∨ (r i = 0 ∧ c i = 0))

lemma positive_rows {M A : Array2} (hs : ∀ n j, M (n+1) j = A n j)
    {n : ℕ} (h : Exact A n) (r c : Fin n → ℕ)
    (hr : StrictMono r) (hc : StrictMono c) (hz : ∀ i, r i ≠ 0) :
    0 ≤ Triangles.det M r c ∧ (0 < Triangles.det M r c ↔ ∀ i, c i < r i) := by
  have lt : StrictMono (fun i => r i - 1) := by
    intro i j u
    have := hr u
    have := hz i
    dsimp
    omega
  have e (i j) : M (r i) (c j) = A (r i - 1) (c j) := by
    rw [← hs,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hz i))]
  have f (i) : c i < r i ↔ c i ≤ r i-1 := by have := hz i;omega
  simpa only [Triangles.det,e,f] using h _ c lt hc

theorem restore {M A : Array2} (h0 : ∀ k, M 0 k = if k = 0 then 1 else 0)
    (hs : ∀ n j, M (n+1) j = A n j) {n : ℕ} (h : ∀ i, i ≤ n → Exact A i) :
    Supported M n := by
  intro r c hr hc
  cases n with
  | zero => simp [Triangles.det]
  | succ n =>
    by_cases er : r 0 = 0
    · have pos (i : Fin n) : r i.succ ≠ 0 := by
        have t := hr (Fin.succ_pos i)
        omega
      have off (j : Fin (n+1)) (hj : j ≠ 0) : c j ≠ 0 := by
        have t := hc (Fin.pos_of_ne_zero hj)
        omega
      rw [Triangles.det, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
      · by_cases ec : c 0 = 0
        · have tail := positive_rows hs (h n (by omega)) (fun i => r i.succ) (fun i => c i.succ)
            (fun _ _ hij => hr (Fin.succ_lt_succ_iff.mpr hij))
            (fun _ _ hij => hc (Fin.succ_lt_succ_iff.mpr hij)) pos
          simp only [Fin.val_zero,pow_zero,Matrix.of_apply,er,ec,h0,ite_true,one_mul,
            Fin.succAbove_zero,Matrix.submatrix,Fin.forall_fin_succ,pos,
            true_and, false_and, or_true, or_false]
          exact tail
        · simp [er,ec,h0,Fin.forall_fin_succ]
      · intro j _ hj
        simp [er,h0,off j hj]
      · simp
    · have pos (i : Fin (n+1)) : r i ≠ 0 := by
        have t := hr.monotone (Fin.zero_le i)
        omega
      simpa only [pos,false_and,or_false] using positive_rows hs (h _ le_rfl) r c hr hc pos

end DebSokal.Join
