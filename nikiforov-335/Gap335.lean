module

public import Low335

@[expose] public section
noncomputable section
open Classical Matrix Filter Topology
namespace Trees335

theorem sorted_threshold (P : List ℝ) (hp : P.Pairwise (· ≥ ·))
    {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    i+1 ≤ ((P : Multiset ℝ).filter (a < ·)).card ↔ a < P[i]?.getD 0 := by
  induction P generalizing i with
  | nil => simp [ha.not_gt]
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    rw [← Multiset.cons_coe]
    by_cases hx : a < x
    · rw [Multiset.filter_cons_of_pos _ hx, Multiset.card_cons]
      cases i with
      | zero => simp [hx]
      | succ i =>
        rw [Nat.succ_le_succ_iff, ih hp.2]
        simp
    · have z : ((x ::ₘ (t : Multiset ℝ)).filter (a < ·)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | h
        · exact hx
        · exact not_lt.mpr ((hp.1 _ h).trans (le_of_not_gt hx))
      rw [z, Multiset.card_zero]
      have bound : (x :: t)[i]?.getD 0 ≤ a := by
        by_cases hi : i < (x :: t).length
        · rw [List.getElem?_eq_getElem hi, Option.getD_some]
          have h := List.getElem_mem hi
          rcases List.mem_cons.mp h with h | h
          · rw [h]; exact le_of_not_gt hx
          · exact (hp.1 _ h).trans (le_of_not_gt hx)
        · rw [List.getElem?_eq_none (by omega)]
          exact ha
      simp [bound.not_gt]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem residual_getD (C : Set V) (cover : G.IsVertexCover C)
    {a : ℝ} (ha : 0 < a) (i : ℕ) :
    negDim (residual G C a) (i+1) ↔ a < (positives G)[i]?.getD 0 := by
  rw [residual_count C cover ha]
  exact sorted_threshold (positives G) (Multiset.pairwise_sort _ _) ha.le i

theorem positives_nonneg (G : SimpleGraph V) (i : ℕ) :
    0 ≤ (positives G)[i]?.getD 0 := by
  by_cases hi : i < (positives G).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp (List.getElem_mem hi))).2.le
  · simp [List.getElem?_eq_none (by omega : (positives G).length ≤ i)]

theorem positive_mass (tree : G.IsTree) {s : ℕ} (len : (positives G).length ≤ s+1) :
    ∑ i : Fin s, ((positives G)[i.val]?.getD 0)^2 + ((positives G)[s]?.getD 0)^2 =
      ((Fintype.card V - 1 : ℕ) : ℝ) := by
  simpa [sqLoss,tree_squares tree] using (sqLoss_of_length (positives G) s 0 0 len).symm

theorem residual_count_iff_getD (C : Set V) (cover : G.IsVertexCover C)
    {w z : ℝ} (hy : 0 < 4*w^2 + z) (i : ℕ) :
    negDim (residual G C (Real.sqrt (4*w^2+z))) (i+1) ↔
      z < ((positives G)[i]?.getD 0)^2 - (2*w)^2 := by
  rw [residual_getD C cover (Real.sqrt_pos.mpr hy),
    Real.sqrt_lt hy.le (positives_nonneg G i)]
  constructor <;> intro h <;> nlinarith

namespace Odd
/-- For each recurring hub pattern the shifted counts determine the scaled loss.
The high spectrum is reindexed rather than assumed to be simple. -/
theorem spectral_loss {α : Type} {l : Filter α} {P : α → List ℝ} {w : α → ℝ}
    {s : ℕ} {A : Matrix (Fin s) (Fin s) ℝ} (h : A.IsHermitian)
    (f g : Fin s → ℝ) (d : ℝ)
    (hw : Tendsto w l atTop)
    (len : ∀ᶠ a in l, (P a).length ≤ s+1)
    (nonneg : ∀ᶠ a in l, ∀ i : ℕ, 0 ≤ (P a)[i]?.getD 0)
    (mass : ∀ᶠ a in l, (∑ i : Fin s, ((P a)[i.val]?.getD 0)^2) + ((P a)[s]?.getD 0)^2 =
      ((s : ℝ)*4+1)*(w a)^2)
    (counts : ∀ i : Fin s, ∀ z : ℝ, ∀ᶠ a in l,
      z < ((P a)[i.val]?.getD 0)^2 - (2*w a)^2 ↔
        negDim (z • (1 : Matrix (Fin s) (Fin s) ℝ) - shifted A f g d z (w a)⁻¹) (i.val+1)) :
    let M := shifted A f g d 0 0
    Tendsto (fun a => 16*(w a)^2 * sqLoss (P a) s (2*w a) (w a)) l
      (𝓝 ((M^2).trace + 4*M.trace^2)) := by
  intro M
  let e : Fin s ≃ Fin (Fintype.card (Fin s)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let σ : Fin s ≃ Fin s := e.trans (finCongr (Fintype.card_fin s))
  let U (i : Fin s) (a : α) := (P a)[(σ i).val]?.getD 0
  let v (a : α) := (P a)[s]?.getD 0
  have hM : M.IsHermitian := shifted_hermitian h f g d 0 0
  have hi (i : Fin s) : Tendsto (fun a => (U i a)^2 - (2*w a)^2) l
      (𝓝 (hM.eigenvalues i)) :=
    high_limit h f g d (e i) (tendsto_inv_atTop_zero.comp hw) (counts (σ i))
  have hu (i : Fin s) : ∀ᶠ a in l, 0 ≤ U i a := nonneg.mono fun _ hn => hn _
  have hv : ∀ᶠ a in l, 0 ≤ v a := nonneg.mono fun _ hn => hn _
  have total : ∀ᶠ a in l, (∑ i, (U i a)^2) + (v a)^2 =
      (Fintype.card (Fin s) * 4 + 1 : ℝ) * (w a)^2 := by
    filter_upwards [mass] with a hm
    rw [Fintype.card_fin, ← hm]
    exact congrArg (· + (v a)^2) (Equiv.sum_comp σ
      (fun i : Fin s => ((P a)[i.val]?.getD 0)^2))
  apply (loss_limit hM hw hv hu total hi).congr'
  filter_upwards [len] with a hl
  rw [sqLoss_of_length _ _ _ _ hl]
  exact congrArg (fun t => 16*(w a)^2 * (t + (v a - w a)^2)) (Equiv.sum_comp σ
    (fun i : Fin s => ((P a)[i.val]?.getD 0 - 2*w a)^2))

end Odd
end Trees335
