module

public import Brualdi.Extract

@[expose] public section

namespace BipartiteFeedback

open scoped Fin.NatCast

/-- Each class in a product of finite ordinals has the same size. -/
private theorem class_size {k a : ℕ} (j : Fin k) :
    (Finset.univ.filter (fun i : Fin (k * a) =>
      (finProdFinEquiv.symm i : Fin k × Fin a).1 = j)).card = a := by
  let f := fun t : Fin a => finProdFinEquiv (j, t)
  have hi : Function.Injective f := by
    intro t u h
    exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
  have h : Finset.univ.filter (fun i : Fin (k * a) =>
      (finProdFinEquiv.symm i : Fin k × Fin a).1 = j) =
      Finset.univ.image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro he
      refine ⟨(finProdFinEquiv.symm i : Fin k × Fin a).2, ?_⟩
      unfold f
      rw [← he, Prod.mk.eta, Equiv.apply_symm_apply]
    · rintro ⟨t, rfl⟩
      simp [f]
  rw [h, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- Uniform blow-ups of a directed cycle of length 2k attain the girth
bound for arbitrary positive class sizes a and b. For k ≥ 2 these are
orientations. For k = 1 the construction allows digons. -/
theorem girth_sharp (k a b : ℕ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) :
    ∃ P N : Fin (k * b) → Finset (Fin (k * a)),
      (∀ i, rowCount P i = rowCount N i) ∧ (∀ x, (P x).card = (N x).card) ∧
      (2 ≤ k → ∀ x, Disjoint (P x) (N x)) ∧
      (∀ (n : ℕ) (v : ℕ → (Fin (k * a) ⊕ Fin (k * b))),
        2 ≤ n → v n = v 0 → Set.InjOn v (Set.Iio n) →
        (∀ t < n, Arc P N (v t) (v (t + 1))) → 2 * k ≤ n) ∧
      0 < (∑ x, ((P x).card + (N x).card)) ∧
      2 * k * (∑ x, ((P x).card + (N x).card)) = 4 * (k * a) * (k * b) := by
  let : NeZero k := ⟨hk.ne'⟩
  let row := fun i : Fin (k * a) => (finProdFinEquiv.symm i : Fin k × Fin a).1
  let col := fun x : Fin (k * b) => (finProdFinEquiv.symm x : Fin k × Fin b).1
  let P := fun x => Finset.univ.filter (fun i => row i = col x)
  let N := fun x => Finset.univ.filter (fun i => row i = col x + 1)
  have hP (x) : (P x).card = a := class_size (col x)
  have hN (x) : (N x).card = a := class_size (col x + 1)
  have hdis (hk' : 2 ≤ k) (x) : Disjoint (P x) (N x) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2
    have h1 : (1 : Fin k) = 0 := add_left_cancel (by rw [add_zero]; exact h.symm :
      col x + 1 = col x + 0)
    have hd : k ∣ 1 := Fin.natCast_eq_zero.mp (by simpa using h1)
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have he : (∑ x, ((P x).card + (N x).card)) = k * b * (a + a) := by
    simp [hP, hN]
  refine ⟨P, N, ?_, fun x => (hP x).trans (hN x).symm, hdis, ?_, ?_, ?_⟩
  · intro i
    have hp : Finset.univ.filter (fun x => i ∈ P x) =
        Finset.univ.filter (fun x => col x = row i) := by
      ext x
      simp [P, eq_comm]
    have hn : Finset.univ.filter (fun x => i ∈ N x) =
        Finset.univ.filter (fun x => col x = row i - 1) := by
      ext x
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, eq_sub_iff_add_eq]
      exact eq_comm
    unfold rowCount
    rw [hp, hn, show (Finset.univ.filter (fun x => col x = row i)).card = b
        from class_size (row i),
      show (Finset.univ.filter (fun x => col x = row i - 1)).card = b
        from class_size (row i - 1)]
  · intro n v hn hv hi harc
    by_cases hk' : 2 ≤ k
    · obtain ⟨m, u, w, hm, hm', _, _, hu, hedge⟩ :=
        extract_cycle P N (hdis hk') n v hn hv hi harc
      have hstep (t : ℕ) (ht : t < m) : row (u (t + 1)) = row (u t) + 1 := by
        obtain ⟨hp, hq⟩ := hedge t ht
        rw [(Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq).2]
      have hphase (t : ℕ) (ht : t ≤ m) : row (u t) = row (u 0) + (t : Fin k) := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [hstep t ht, ih (by omega), Nat.cast_succ, add_assoc]
      have h := hphase m le_rfl
      rw [hu] at h
      have h0 : (m : Fin k) = 0 := add_left_cancel (by rw [add_zero]; exact h.symm :
        row (u 0) + (m : Fin k) = row (u 0) + 0)
      have := Nat.le_of_dvd (by omega : 0 < m) (Fin.natCast_eq_zero.mp h0)
      omega
    · omega
  · rw [he]
    positivity
  · rw [he]
    ring

end BipartiteFeedback
