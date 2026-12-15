module

public import Brualdi.Basic

@[expose] public section

namespace BipartiteFeedback

variable {r c : ℕ}

/-- Rotate the cyclic list by one place if necessary, so that the first
vertex is a row. The repeated endpoint is outside the injectivity range. -/
private theorem start_at_row (P N : Fin c → Finset (Fin r))
    (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c))
    (hn : 2 ≤ n) (hv : v n = v 0) (hi : Set.InjOn v (Set.Iio n))
    (ha : ∀ t < n, Arc P N (v t) (v (t + 1))) :
    ∃ (w : ℕ → (Fin r ⊕ Fin c)) (i : Fin r), w 0 = .inl i ∧
      w n = w 0 ∧ Set.InjOn w (Set.Iio n) ∧
      (∀ t < n, Arc P N (w t) (w (t + 1))) := by
  cases h0 : v 0 with
  | inl i => exact ⟨v, i, h0, hv, hi, ha⟩
  | inr x =>
    have hlast := ha (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega, hv] at hlast
    have hrow : ∃ i, v (n - 1) = .inl i := by
      cases hend : v (n - 1) with
      | inl i => exact ⟨i, rfl⟩
      | inr y => rw [hend, h0] at hlast; exact False.elim hlast
    obtain ⟨i, hend⟩ := hrow
    let f (t : ℕ) := if t = 0 then n - 1 else t - 1
    refine ⟨fun t => v (f t), i, hend, ?_, ?_, ?_⟩
    · simp [f]
    · intro a ha' b hb' heq
      change a < n at ha'
      change b < n at hb'
      have hlt : ∀ t < n, f t < n := by
        intro t ht
        unfold f
        split <;> omega
      have he := hi (hlt a ha') (hlt b hb') heq
      unfold f at he
      split_ifs at he <;> omega
    · intro t ht
      cases t with
      | zero => exact hlast
      | succ t => simpa [f] using ha t (by omega)

/-- Read a simple directed cycle in an orientation as alternating row and
column indices. No balance or degree hypotheses are needed. -/
theorem extract_cycle (P N : Fin c → Finset (Fin r))
    (hdis : ∀ x, Disjoint (P x) (N x))
    (n : ℕ) (v : ℕ → (Fin r ⊕ Fin c))
    (hn : 2 ≤ n) (hv : v n = v 0) (hi : Set.InjOn v (Set.Iio n))
    (ha : ∀ t < n, Arc P N (v t) (v (t + 1))) :
    ∃ (k : ℕ) (a : ℕ → Fin r) (b : ℕ → Fin c),
      n = 2 * k ∧ 2 ≤ k ∧ Set.InjOn a (Set.Iio k) ∧
      Set.InjOn b (Set.Iio k) ∧ a k = a 0 ∧
      (∀ t < k, a t ∈ P (b t) ∧ a (t + 1) ∈ N (b t)) := by
  obtain ⟨w, i, h0, hw, hwi, hwa⟩ := start_at_row P N n v hn hv hi ha
  have next_col : ∀ t < n, (∃ j, w t = .inl j) → ∃ x, w (t + 1) = .inr x := by
    rintro t ht ⟨j, hj⟩
    have h := hwa t ht
    cases h' : w (t + 1) with
    | inr x => exact ⟨x, rfl⟩
    | inl l => rw [hj, h'] at h; exact False.elim h
  have even_row : ∀ t, 2 * t ≤ n → ∃ j, w (2 * t) = .inl j := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨i, h0⟩
    | succ t ih =>
      intro ht
      obtain ⟨y, hy⟩ := next_col (2 * t) (by omega) (ih (by omega))
      have h := hwa (2 * t + 1) (by omega)
      rw [hy] at h
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega]
      cases h' : w (2 * t + 1 + 1) with
      | inl j => exact ⟨j, rfl⟩
      | inr z => rw [h'] at h; exact False.elim h
  have odd_col : ∀ t, 2 * t < n → ∃ x, w (2 * t + 1) = .inr x :=
    fun t ht => next_col (2 * t) ht (even_row t ht.le)
  let k := n / 2
  have hk : n = 2 * k := by
    by_contra h
    have ho : n = 2 * k + 1 := by unfold k at *; omega
    obtain ⟨x, hx⟩ := odd_col k (by omega)
    rw [← ho, hw, h0] at hx
    contradiction
  obtain ⟨x, _⟩ := odd_col 0 (by omega)
  let a := fun t => (w (2 * t)).elim id (fun _ => i)
  let b := fun t => (w (2 * t + 1)).elim (fun _ => x) id
  have ha' : ∀ t ≤ k, w (2 * t) = .inl (a t) := by
    intro t ht
    obtain ⟨j, hj⟩ := even_row t (by omega)
    simp [a, hj]
  have hb' : ∀ t < k, w (2 * t + 1) = .inr (b t) := by
    intro t ht
    obtain ⟨y, hy⟩ := odd_col t (by omega)
    simp [b, hy]
  have hclose : a k = a 0 := by simp [a, ← hk, hw]
  have hedges : ∀ t < k, a t ∈ P (b t) ∧ a (t + 1) ∈ N (b t) := by
    intro t ht
    have h1 := hwa (2 * t) (by omega)
    have h2 := hwa (2 * t + 1) (by omega)
    rw [ha' t ht.le, hb' t ht] at h1
    rw [hb' t ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega,
      ha' (t + 1) ht] at h2
    exact ⟨h1, h2⟩
  refine ⟨k, a, b, hk, ?_, ?_, ?_, hclose, hedges⟩
  · by_contra h
    obtain ⟨hp, hq⟩ := hedges 0 (by omega)
    rw [show 0 + 1 = k by omega, hclose] at hq
    exact Finset.disjoint_left.mp (hdis _) hp hq
  · intro s hs t ht heq
    change s < k at hs
    change t < k at ht
    have h := hwi (show 2 * s < n by omega) (show 2 * t < n by omega)
      (by rw [ha' s hs.le, ha' t ht.le, heq])
    omega
  · intro s hs t ht heq
    change s < k at hs
    change t < k at ht
    have h := hwi (show 2 * s + 1 < n by omega) (show 2 * t + 1 < n by omega)
      (by rw [hb' s hs, hb' t ht, heq])
    omega

end BipartiteFeedback
