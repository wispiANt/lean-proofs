module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.Recover.StarTracking

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- Dense branch of the removal argument. Tests are evaluated in the larger
residual population, while candidates are selected in the smaller one.
The candidate density is included in the tracked statistics. -/
theorem star_dense_tracking {V U : Finset ℕ} {b d r N m : ℕ}
    (hU : U ⊆ V) (hr : 2 ≤ r) (hd : 0 < d) (hb : b ≤ d)
    (hlarge : r*d + N*b ≤ U.card)
    (hgap : 2 * (V.card - U.card) * b ≤ r*d)
    (G : Finset ℕ → Prop) (a : Fin m → ℕ) (ha : ∀ j, a j ≤ d)
    (F : Fin m → Finset ℕ → ℝ)
    (hF0 : ∀ j A, 0 ≤ F j A) (hF1 : ∀ j A, F j A ≤ 1)
    (γ η : ℝ) (hη : 0 < η)
    (hγ : 2 * γ ≤ 1 - avg U b (ms (fun _ : Unit => G) ()))
    (hsteps : (N : ℝ) * η ≤ γ)
    (hcost : ((m : ℝ) + 1) * (2 / ((r : ℝ) - 1)^2 / η^2) < γ) :
    ∃ A : Fin N → Finset ℕ,
      (∀ i, A i ⊆ U ∧ (A i).card = b ∧ G (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ j, |avg (V \ univ.biUnion A) (a j) (F j) - avg V (a j) (F j)| ≤ N * η := by
  let miss := ms (fun _ : Unit => G) ()
  let T : Fin (m+1) → Finset ℕ → ℝ :=
    Fin.cons (fun R => avg (U \ R) b miss) (fun j R => avg (V \ R) (a j) (F j))
  have hr0 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hsteps' (i : ℕ) (hi : i ≤ N) : (i : ℝ) * η ≤ γ := by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hη.le).trans hsteps
  have hnext : ∀ i < N, ∀ R ⊆ U, R.card = i * b →
      (∀ j, |T j R - T j ∅| ≤ i * η) →
      ∃ B ⊆ U \ R, B.card = b ∧ G B ∧ ∀ j, |T j (B ∪ R) - T j R| ≤ η := by
    intro i hi R hRU hR ht
    have hRV := hRU.trans hU
    let U' := U \ R
    let V' := V \ R
    have hsub : U' ⊆ V' := sdiff_subset_sdiff_left R hU
    have hsizei : r*d ≤ U'.card := by
      dsimp [U']
      rw [card_sdiff_of_subset hRU, hR]
      have := Nat.mul_le_mul_right b hi.le
      omega
    have hsizev := hsizei.trans (card_le_card hsub)
    have hd_le : d ≤ U'.card :=
      (Nat.le_mul_of_pos_left d (by omega : 0 < r)).trans hsizei
    have hbu := hb.trans hd_le
    have hgap' : (V'.card - U'.card) = V.card - U.card := by
      dsimp [V', U']
      rw [card_sdiff_of_subset hRV, card_sdiff_of_subset hRU]
      have := card_le_card hRU
      have := card_le_card hU
      omega
    have hrate : (((V'.card - U'.card : ℕ) : ℝ) * b / V'.card) ≤ 1 / 2 := by
      have hp : (0 : ℝ) < V'.card := by
        exact_mod_cast (by have := hd_le.trans (card_le_card hsub); omega : 0 < V'.card)
      rw [hgap', div_le_iff₀ hp]
      have h : (2 : ℝ) * (V.card - U.card : ℕ) * b ≤ V'.card := by
        exact_mod_cast hgap.trans hsizev
      linarith only [h]
    have hmean : avg U' b miss ≤ 1 - γ := by
      have hh := le_abs_self (T 0 R - T 0 ∅)
      have hh' := hh.trans ((ht 0).trans (hsteps' i hi.le))
      change avg U' b miss - avg (U \ ∅) b miss ≤ γ at hh'
      simp only [sdiff_empty] at hh'
      linarith
    have hT (j : Fin (m+1)) :
        avg U' b (fun B => (T j (B ∪ R) - T j R)^2) ≤ 2 / ((r : ℝ) - 1)^2 := by
      refine Fin.cases ?_ (fun k => ?_) j
      · have hh := star_removal_variance hr hd hsizei hb hb
          (ms_nonneg (D := fun _ : Unit => G) ()) (ms_le (D := fun _ : Unit => G) ())
        have hm : avg U' b miss ≤ 1 := avg_le hbu (fun X _ _ => ms_le (D := fun _ : Unit => G) () X)
        change avg U' b (fun B => (avg (U \ (B ∪ R)) b miss - avg U' b miss)^2) ≤ _
        have hset (B : Finset ℕ) : U \ (B ∪ R) = U' \ B := by
          ext x; simp [U', and_assoc, and_comm]
        simp_rw [hset]
        rw [le_div_iff₀ (pow_pos hr0 2), mul_comm]
        exact (hh.trans hm).trans (by norm_num)
      · have hh := star_removal_variance hr hd hsizev (ha k) hb (hF0 k) (hF1 k)
        have hav : a k ≤ V'.card := (ha k).trans (hd_le.trans (card_le_card hsub))
        have hm : avg V' (a k) (F k) ≤ 1 := avg_le hav (fun X _ _ => hF1 k X)
        change avg U' b (fun B => (avg (V \ (B ∪ R)) (a k) (F k) - avg V' (a k) (F k))^2) ≤ _
        have hset (B : Finset ℕ) : V \ (B ∪ R) = V' \ B := by
          ext x; simp [V', and_assoc, and_comm]
        simp_rw [hset]
        refine (star_conditioning hsub hbu hrate (fun _ => sq_nonneg _)).trans ?_
        have hbnd : avg V' b (fun B => (avg (V' \ B) (a k) (F k) - avg V' (a k) (F k))^2) ≤
            1 / ((r : ℝ) - 1)^2 := by
          rw [le_div_iff₀ (pow_pos hr0 2), mul_comm]
          exact hh.trans hm
        calc
          _ ≤ 2 * (1 / ((r : ℝ) - 1)^2) :=
            mul_le_mul_of_nonneg_left hbnd (by norm_num)
          _ = _ := by ring
    refine star_select_tracked hbu G (fun j B => T j (B ∪ R) - T j R)
      (fun _ => η) (fun _ => hη) (fun _ => 2 / ((r : ℝ) - 1)^2) hT ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨A, hA, hpair, hstat⟩ :=
    star_iterate_removals G T (fun _ => η) hnext
  refine ⟨A, hA, hpair, fun j => ?_⟩
  simpa [T] using hstat j.succ

end Window.Recover
