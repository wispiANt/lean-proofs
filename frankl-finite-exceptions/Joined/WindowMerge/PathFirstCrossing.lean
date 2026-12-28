module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Joined.WindowMerge.PathMaximalMoment

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Averaging over each history fiber also gives the conditional-mean
identity against any observable that is constant on those fibers. -/
theorem finite_history_weighting {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (H : Ω → β) (w f g φ : Ω → ℝ)
    (hφ : ∀ x y, H x = H y → φ x = φ y)
    (hmean : ∀ h : β, (∑ x, if H x = h then w x*f x else 0) =
        ∑ x, if H x = h then w x*g x else 0) :
    (∑ x, φ x*(w x*f x)) = ∑ x, φ x*(w x*g x) := by
  classical
  let c (h : β) := if h' : ∃ x, H x = h then φ (Classical.choose h') else 0
  have hc (x : Ω) : c (H x) = φ x := by
    have hx : ∃ y, H y = H x := ⟨x,rfl⟩
    dsimp only [c]
    rw [dif_pos hx]
    exact hφ _ _ (Classical.choose_spec hx)
  have he (F : Ω → ℝ) :
      (∑ h, c h * (∑ x, if H x = h then w x*F x else 0)) =
        ∑ x, φ x*(w x*F x) := by
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (H x)]
    · simp [hc]
    · intro h _ hne
      simp [Ne.symm hne]
    · simp
  rw [← he f, ← he g]
  exact Finset.sum_congr rfl fun h _ => congrArg (c h * ·) (hmean h)

set_option maxHeartbeats 500000 in
/-- Weak maximal inequality for a finite martingale, expressed by conditional
means on history fibers of a finite grid. -/
theorem finite_first_crossing {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (n : ℕ) (H : Fin (n+1) → Ω → β) (w : Ω → ℝ) (F : Fin (n+1) → Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hadapt : ∀ j k, k ≤ j → ∀ x y, H j x = H j y → F k x = F k y)
    (hmean : ∀ j h, (∑ x, if H j x = h then w x*F (Fin.last n) x else 0) =
      ∑ x, if H j x = h then w x*F j x else 0)
    (t : ℝ) :
    let M (x : Ω) := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |F j x|)
    t*(∑ x, if t ≤ M x then w x else 0) ≤
      ∑ x, if t ≤ M x then w x*|F (Fin.last n) x| else 0 := by
  classical
  dsimp only
  let M (x : Ω) := (Finset.univ : Finset (Fin (n+1))).sup' Finset.univ_nonempty (fun j => |F j x|)
  change t*(∑ x, if t ≤ M x then w x else 0) ≤ _
  let hit (j : Fin (n+1)) (x : Ω) := t ≤ |F j x| ∧ ∀ k < j, |F k x| < t
  have huniq (x : Ω) {j k : Fin (n+1)} (hj : hit j x) (hk : hit k x) : j = k := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (not_lt_of_ge hk.1) (hj.2 k h)
    · exact le_of_not_gt fun h => (not_lt_of_ge hj.1) (hk.2 j h)
  have hex (x : Ω) : t ≤ M x ↔ ∃ j, hit j x := by
    constructor
    · intro hh
      let p (k : ℕ) := ∃ hk : k < n+1, t ≤ |F ⟨k,hk⟩ x|
      have he : ∃ k, p k := by
        obtain ⟨j, _, hj⟩ := (Finset.le_sup'_iff _).mp hh
        exact ⟨j.val, j.isLt, hj⟩
      obtain ⟨hk, hget⟩ := Nat.find_spec he
      refine ⟨⟨Nat.find he,hk⟩, hget, ?_⟩
      intro j hj
      exact lt_of_not_ge fun hg => Nat.find_min he (show j.val < Nat.find he from hj) ⟨j.isLt,hg⟩
    · rintro ⟨j,hj⟩
      exact (Finset.le_sup'_iff _).mpr ⟨j, Finset.mem_univ _, hj.1⟩
  have hsum (g : Ω → ℝ) :
      (∑ j : Fin (n+1), ∑ x, if hit j x then g x else 0) =
        ∑ x, if t ≤ M x then g x else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : t ≤ M x
    · obtain ⟨j,hj⟩ := (hex x).mp hx
      rw [if_pos hx, Finset.sum_eq_single j (fun k _ hk => if_neg (fun hh => hk (huniq x hh hj)))]
      · exact if_pos hj
      · simp
    · rw [if_neg hx]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hj => hx ((hex x).mpr ⟨j,hj⟩)
  have hbound (j : Fin (n+1)) :
      (∑ x, if hit j x then t*w x else 0) ≤
        ∑ x, if hit j x then w x*|F (Fin.last n) x| else 0 := by
    let φ (x : Ω) := if hit j x then if 0 ≤ F j x then (1 : ℝ) else -1 else 0
    have hφ (x y : Ω) (hxy : H j x = H j y) : φ x = φ y := by
      have hhit : hit j x ↔ hit j y := by
        dsimp only [hit]
        rw [hadapt j j le_rfl x y hxy]
        have hprev (k : Fin (n+1)) (hk : k < j) := hadapt j k hk.le x y hxy
        exact and_congr_right fun _ => forall₂_congr fun k hk => by rw [hprev k hk]
      simp only [φ, hhit, hadapt j j le_rfl x y hxy]
    have heq := finite_history_weighting (H j) w (F j) (F (Fin.last n)) φ hφ
      (fun h => (hmean j h).symm)
    calc
      _ ≤ ∑ x, φ x*(w x*F j x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : hit j x
        · rw [if_pos hx]
          have he : φ x*(w x*F j x) = w x*|F j x| := by
            simp only [φ, hx, ite_true]
            split
            · rw [abs_of_nonneg ‹0 ≤ F j x›, one_mul]
            · rw [abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ F j x›)]
              ring
          rw [he, mul_comm t]
          exact mul_le_mul_of_nonneg_left hx.1 (hw x)
        · simp [φ,hx]
      _ = _ := heq
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : hit j x
        · simp only [φ, hx, ite_true]
          split
          · rw [one_mul]
            exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw x)
          · rw [neg_one_mul, ← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hw x)
        · simp [φ,hx]
  rw [← hsum (fun x => w x*|F (Fin.last n) x|)]
  have ht : t*(∑ x, if t ≤ M x then w x else 0) =
      ∑ x, if t ≤ M x then t*w x else 0 := by simp [Finset.mul_sum, mul_ite]
  rw [ht, ← hsum (fun x => t*w x)]
  exact Finset.sum_le_sum fun j _ => hbound j

end
end WindowMerge
