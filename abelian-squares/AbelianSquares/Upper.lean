module

public import AbelianSquares.KatzTao
public import AbelianSquares.Defs

@[expose] public section

/-! The upper bound: the argument of Kociumaka, Radoszewski, Rytter and Waleń, Theorem 3.3, with an
arbitrary admissible exponent in place of `11/6`. -/

namespace AbelianSquares
open Real
variable {σ : ℕ}

/-- Parikh vector of the prefix of length `k`, over the integers. -/
def pref (w : List (Fin σ)) (k : ℕ) : Fin σ → ℤ := fun a => (w.take k).count a

lemma IsSquareVector.exists_pref {w : List (Fin σ)} {P : Fin σ → ℕ} (h : IsSquareVector w P) :
    ∃ i p, 1 ≤ p ∧ i + 2 * p ≤ w.length ∧ (pref w (i + p) = pref w i + fun a => (P a : ℤ)) ∧
      pref w (i + 2 * p) = pref w i + (fun a => (P a : ℤ)) + fun a => (P a : ℤ) := by
  obtain ⟨u, v, hu, hv, ⟨s, t, rfl⟩, h1, h2⟩ := h
  have hlen : v.length = u.length :=
    (List.perm_iff_count.2 fun a => congrFun (h2.trans h1.symm) a).length_eq
  have c1 : ∀ a, u.count a = P a := fun a => congrFun h1 a
  have c2 : ∀ a, v.count a = P a := fun a => congrFun h2 a
  have e0 : (s ++ (u ++ v) ++ t).take s.length = s := by simp
  have e1 : (s ++ (u ++ v) ++ t).take (s.length + u.length) = s ++ u := by
    rw [← List.length_append, ← List.append_assoc s u v, List.append_assoc (s ++ u)]
    exact List.take_left
  have e2 : (s ++ (u ++ v) ++ t).take (s.length + 2 * u.length) = s ++ (u ++ v) := by
    rw [show s.length + 2 * u.length = (s ++ (u ++ v)).length by simp; omega]
    exact List.take_left
  refine ⟨s.length, u.length, List.length_pos_of_ne_nil hu, by simp; omega, ?_, ?_⟩
  · funext a; simp only [pref, e0, e1, Pi.add_apply, List.count_append, c1]; push_cast; rfl
  · funext a; simp only [pref, e0, e2, Pi.add_apply, List.count_append, c1, c2]; push_cast; ring

/-- The abelian squares of a word of length `n` form an example with `N ≤ n - 1`. -/
theorem exists_example (w : List (Fin σ)) : ∃ G : Finset (ℝ × ℝ),
    Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) G ∧ G.card = numSquares w ∧
      sumsBound G ≤ w.length - 1 := by
  classical
  set Q : Finset (Fin σ → ℕ) := (squareVectors_finite w).toFinset with hQ
  have hQm : ∀ P ∈ Q, IsSquareVector w P := fun P hP => by simpa [hQ] using hP
  have hcard : numSquares w = Q.card := Set.ncard_eq_toFinset_card _ (squareVectors_finite w)
  have hex : ∀ P : Fin σ → ℕ, ∃ x : ℕ × ℕ, P ∈ Q → 1 ≤ x.2 ∧ x.1 + 2 * x.2 ≤ w.length ∧
      (pref w (x.1 + x.2) = pref w x.1 + fun a => (P a : ℤ)) ∧
      pref w (x.1 + 2 * x.2) = pref w x.1 + (fun a => (P a : ℤ)) + fun a => (P a : ℤ) := by
    intro P
    by_cases hP : P ∈ Q
    · obtain ⟨i, p, h⟩ := (hQm P hP).exists_pref
      exact ⟨(i, p), fun _ => h⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose x hx using hex
  obtain ⟨φ, hφ⟩ := exists_hom ((Q ×ˢ Q).image fun z : (Fin σ → ℕ) × (Fin σ → ℕ) =>
    ((fun a => (z.1 a : ℤ)) - fun a => (z.2 a : ℤ) : Fin σ → ℤ))
  let g : ℕ → ℝ := fun k => (φ (pref w k) : ℤ)
  let T : (Fin σ → ℕ) → ℝ × ℝ := fun P => (g ((x P).1 + 2 * (x P).2), g (x P).1)
  have hd : ∀ P ∈ Q, (T P).1 - (T P).2 = 2 * ((φ fun a => (P a : ℤ) : ℤ) : ℝ) := by
    intro P hP
    obtain ⟨-, -, -, h2⟩ := hx P hP
    simp only [T, g, h2, map_add]; push_cast; ring
  have hs : ∀ P ∈ Q, (T P).1 + (T P).2 = 2 * g ((x P).1 + (x P).2) := by
    intro P hP
    obtain ⟨-, -, h1, h2⟩ := hx P hP
    simp only [T, g, h1, h2, map_add]; push_cast; ring
  have hinj : ∀ P ∈ Q, ∀ P' ∈ Q, (T P).1 - (T P).2 = (T P').1 - (T P').2 → P = P' := by
    intro P hP P' hP' e
    rw [hd P hP, hd P' hP'] at e
    have e1 : φ (fun a => (P a : ℤ)) = φ fun a => (P' a : ℤ) := by
      have : ((φ fun a => (P a : ℤ) : ℤ) : ℝ) = (φ fun a => (P' a : ℤ) : ℤ) := by linarith
      exact_mod_cast this
    have e2 := hφ _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hP hP')) (by
      simp only [map_sub]; exact sub_eq_zero.2 e1)
    funext a
    have := congrFun e2 a
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    omega
  have hG : (Q.image T).card = Q.card :=
    Finset.card_image_of_injOn fun P hP P' hP' e => hinj P hP P' hP' (by rw [e])
  have hI : Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) (Q.image T) := by
    intro y hy z hz e
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    rw [hinj P hP P' hP' e]
  have key : ∀ (f : ℝ × ℝ → ℝ) (r : ℕ → ℝ), (∀ P ∈ Q, ∃ k < w.length - 1, f (T P) = r k) →
      ((Q.image T).image f).card ≤ w.length - 1 := by
    intro f r hr
    have : (Q.image T).image f ⊆ (Finset.range (w.length - 1)).image r := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨k, hk, e⟩ := hr P hP
      rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  refine ⟨Q.image T, hI, hG.trans hcard.symm, ?_⟩
  · refine max_le (max_le (key _ (fun k => g (k + 2)) ?_) (key _ g ?_))
      (key _ (fun k => 2 * g (k + 1)) ?_)
    · intro P hP
      obtain ⟨h1, h2, -⟩ := hx P hP
      exact ⟨(x P).1 + 2 * (x P).2 - 2, by omega, by
        simp only [T]; congr 1; omega⟩
    · intro P hP
      obtain ⟨h1, h2, -⟩ := hx P hP
      exact ⟨(x P).1, by omega, rfl⟩
    · intro P hP
      obtain ⟨h1, h2, -⟩ := hx P hP
      refine ⟨(x P).1 + (x P).2 - 1, by omega, ?_⟩
      rw [hs P hP]; congr 2; omega

theorem numSquares_le {α : ℝ} (h : SD α) (w : List (Fin σ)) :
    (numSquares w : ℝ) ≤ ((w.length - 1 : ℕ) : ℝ) ^ α := by
  obtain ⟨G, h1, h2, h3⟩ := exists_example w
  rw [← h2]
  exact (h G h1).trans (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h3)
    (by linarith [h.one_le]))

/-- Theorem 3.3 of arXiv:1604.02238 for every admissible exponent. -/
theorem SQ_le {α : ℝ} (h : SD α) {n : ℕ} (hσ : 1 ≤ σ) :
    (SQ n σ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ α := by
  obtain ⟨w, hw, e⟩ := SQ_attained n hσ
  rw [← e, ← hw]; exact numSquares_le h w

end AbelianSquares
