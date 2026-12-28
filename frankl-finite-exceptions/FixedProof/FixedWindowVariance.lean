module

public import FixedProof.SegmentPrefixMoment
public import FixedProof.Scores.Bridge
public import FixedProof.Greedy.Point

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

private noncomputable def sideWindow {n : ℕ} {I : Finset (Fin n)} (c : Fin n → ℝ)
    (a J : ℕ) (w : Od I) : ℝ :=
  runMax (fun k (z : Od I) => |lin c (z.im (iv I.card a ((a + k : ℕ) : ℤ)))|) J w

private theorem sideWindow_nonneg {n : ℕ} {I : Finset (Fin n)} (c : Fin n → ℝ)
    (a J : ℕ) (w : Od I) : 0 ≤ sideWindow c a J w := by
  unfold sideWindow
  exact (abs_nonneg _).trans (le_runMax
    (fun k (z : Od I) => |lin c (z.im (iv I.card a ((a + k : ℕ) : ℤ)))|)
    (Nat.zero_le J) w)

private theorem prefix_diff_le_window {n : ℕ} {I : Finset (Fin n)} (c : Fin n → ℝ)
    (a J : ℕ) (w : Od I) {s t : ℤ}
    (hs : (a : ℤ) ≤ s ∧ s ≤ (a : ℤ) + J)
    (ht : (a : ℤ) ≤ t ∧ t ≤ (a : ℤ) + J) :
    |lin c (w.im (iv I.card 0 s)) - lin c (w.im (iv I.card 0 t))| ≤ 2 * sideWindow c a J w := by
  have split (x : ℤ) (hx : (a : ℤ) ≤ x) :
      lin c (w.im (iv I.card 0 x)) =
        lin c (w.im (iv I.card 0 a)) + lin c (w.im (iv I.card a x)) := by
    have eu : iv I.card 0 x = iv I.card 0 a ∪ iv I.card a x := by
      ext y
      simp only [mem_iv, mem_union]
      omega
    have dis : Disjoint (w.im (iv I.card 0 a)) (w.im (iv I.card a x)) := by
      rw [disjoint_iff_inter_eq_empty, ← w.im_inter]
      have empty : iv I.card 0 a ∩ iv I.card a x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j h
        simp only [mem_inter, mem_iv] at h
        omega
      rw [empty]
      rfl
    rw [eu, w.im_union]
    exact sum_union dis
  have bound (x : ℤ) (hx : (a : ℤ) ≤ x ∧ x ≤ (a : ℤ) + J) :
      |lin c (w.im (iv I.card a x))| ≤ sideWindow c a J w := by
    let k := (x - a).toNat
    have hk : (k : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
    have e : ((a + k : ℕ) : ℤ) = x := by omega
    have kl : k ≤ J := by omega
    rw [← e]
    exact le_runMax (fun k (z : Od I) => |lin c (z.im (iv I.card a ((a + k : ℕ) : ℤ)))|) kl w
  rw [split s hs.1, split t ht.1, add_sub_add_left_eq_sub]
  exact (abs_sub _ _).trans (by linarith only [bound s hs, bound t ht])

set_option maxHeartbeats 1500000 in
/-- A finite rank window around the central chain layer has a uniform
maximal second moment proportional to its length. -/
theorem chain_window_variance {n m d K J : ℕ}
    (hm : m ≤ n) (hKd : K ≤ d) (hK : J ≤ K) (hE : J ≤ d - K)
    (hI : K + J < m) (hO : d - K + J < n - m)
    (hI1 : 1 < m) (hO1 : 1 < n - m)
    (hJI : 4 * J ≤ m) (hJO : 4 * J ≤ n - m)
    {c : Fin n → ℝ} (hc : Centred m c) :
    ∃ V : Equiv.Perm (Fin n) → ℝ, (∀ σ, 0 ≤ V σ) ∧
      (∀ σ ∈ sides n m, ∀ j : ℤ, |j| ≤ (J : ℤ) →
        |lin c (chain m d σ (rank K j)) - lin c (chain m d σ K)| ≤ V σ) ∧
      avg n m (fun σ => V σ ^ 2) ≤
        256 * ((J : ℝ) / m * ∑ x ∈ IU n m, c x ^ 2 +
          (J : ℝ) / (n - m : ℕ) * ∑ x ∈ OV n m, c x ^ 2) := by
  let I := IU n m
  let O := OV n m
  let A := K - J
  let B := d - K - J
  let X := fun w : Od I => sideWindow c A (2 * J) w
  let Y := fun w : Od O => sideWindow c B (2 * J) w
  let vx := fun σ : Equiv.Perm (Fin n) => if hs : σ ∈ sides n m then X (wU hm ⟨σ, hs⟩) else 0
  let vy := fun σ : Equiv.Perm (Fin n) => if hs : σ ∈ sides n m then Y (wV hm ⟨σ, hs⟩) else 0
  let V := fun σ => 2 * (vx σ + vy σ)
  have vx0 (σ : Equiv.Perm (Fin n)) : 0 ≤ vx σ := by
    dsimp only [vx]
    split_ifs
    · exact sideWindow_nonneg _ _ _ _
    · exact le_rfl
  have vy0 (σ : Equiv.Perm (Fin n)) : 0 ≤ vy σ := by
    dsimp only [vy]
    split_ifs
    · exact sideWindow_nonneg _ _ _ _
    · exact le_rfl
  have cardI : I.card = m := card_IU hm
  have cardO : O.card = n - m := card_OV hm
  refine ⟨V, fun σ => mul_nonneg (by norm_num) (add_nonneg (vx0 σ) (vy0 σ)), ?_, ?_⟩
  · intro σ hσ j hj
    have bounds := abs_le.mp hj
    have h₀ : 0 ≤ (K : ℤ) + j := by omega
    have h₁ : (K : ℤ) + j ≤ d := by omega
    have e₀ := chain_parts (K := K) (d := d) hm ⟨σ, hσ⟩ (l := 0) (by positivity) (by omega)
    have ej := chain_parts (K := K) (d := d) hm ⟨σ, hσ⟩ h₀ h₁
    have rank0 : rank K 0 = K := by simp [rank]
    have every (k : ℤ) : Disjoint ((wU hm ⟨σ, hσ⟩).im (pI I K k))
        ((wV hm ⟨σ, hσ⟩).im (pO O ((d : ℤ) - K) k)) :=
      disjoint_of_subset_left (Od.im_sub _ _) (disjoint_of_subset_right (Od.im_sub _ _) disjoint_compl_right)
    have l₀ : lin c (chain m d σ K) =
        lin c ((wU hm ⟨σ, hσ⟩).im (pI I K 0)) +
          lin c ((wV hm ⟨σ, hσ⟩).im (pO O ((d : ℤ) - K) 0)) := by
      rw [rank0] at e₀
      rw [e₀]
      exact sum_union (every 0)
    rw [ej, show lin c (_ ∪ _) = _ from sum_union (every j), l₀]
    have x := prefix_diff_le_window c A (2 * J) (wU hm ⟨σ, hσ⟩)
      (s := (K : ℤ) + j) (t := K) (by dsimp [A]; omega) (by dsimp [A]; omega)
    have y := prefix_diff_le_window c B (2 * J) (wV hm ⟨σ, hσ⟩)
      (s := (d : ℤ) - K - j) (t := (d : ℤ) - K) (by dsimp [B]; omega) (by dsimp [B]; omega)
    simp only [pI, pO, add_zero, sub_zero, V, vx, vy, dite_eq_left hσ, X, Y]
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    have h := add_le_add x y
    exact h.trans_eq (by ring)
  · have Iroom : A + 2 * J ≤ I.card := by dsimp [A]; omega
    have Oroom : B + 2 * J ≤ O.card := by dsimp [B]; omega
    have Istart : A < I.card := by dsimp [A]; omega
    have Ostart : B < O.card := by dsimp [B]; omega
    have hx := order_max_forward_segment_sq hc.1 Istart Iroom (q := 1 / 2)
      (by norm_num) (by rw [cardI]; push_cast; linarith only [(show (4 : ℝ) * J ≤ m by exact_mod_cast hJI)])
      (by omega : 1 < I.card)
    have hy := order_max_forward_segment_sq hc.2 Ostart Oroom (q := 1 / 2)
      (by norm_num) (by rw [cardO]; push_cast; linarith only [(show (4 : ℝ) * J ≤ (n - m : ℕ) by exact_mod_cast hJO)])
      (by omega : 1 < O.card)
    have ex : avg n m (fun σ => vx σ ^ 2) = 𝔼 w : Od I, X w ^ 2 := by
      rw [avg_E2 hm _ (fun w _ => X w ^ 2) (fun σ => by simp [vx, σ.2])]
      simp only [E2, Fintype.expect_const]
      exact Fintype.expect_equiv (Equiv.refl (Od I)) _ _ (fun _ => rfl)
    have ey : avg n m (fun σ => vy σ ^ 2) = 𝔼 w : Od O, Y w ^ 2 := by
      rw [avg_E2 hm _ (fun _ w => Y w ^ 2) (fun σ => by simp [vy, σ.2])]
      simp only [E2, Fintype.expect_const]
      exact Fintype.expect_equiv (Equiv.refl (Od O)) _ _ (fun _ => rfl)
    calc
      _ ≤ avg n m (fun σ => 8 * (vx σ ^ 2 + vy σ ^ 2)) := by
        exact avg_mono fun σ _ => by dsimp [V]; nlinarith only [sq_nonneg (vx σ - vy σ)]
      _ = 8 * ((𝔼 w : Od I, X w ^ 2) + (𝔼 w : Od O, Y w ^ 2)) := by rw [avg_mul, avg_add, ex, ey]
      _ ≤ _ := by
        change (𝔼 w : Od I, X w ^ 2) ≤ _ at hx
        change (𝔼 w : Od O, Y w ^ 2) ≤ _ at hy
        refine (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
        change 8 * ((2 / (1 / 2 : ℝ)) ^ 2 * (((2 * J : ℕ) : ℝ) / (I.card : ℝ) * ∑ x ∈ I, c x ^ 2) +
          (2 / (1 / 2 : ℝ)) ^ 2 * (((2 * J : ℕ) : ℝ) / (O.card : ℝ) * ∑ x ∈ O, c x ^ 2)) = _
        rw [cardI, cardO]
        push_cast
        ring

end Last
