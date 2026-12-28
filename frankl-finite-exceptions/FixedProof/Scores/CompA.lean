module

public import FixedProof.Scores.Step
public import FixedProof.Scores.Smooth

@[expose] public section

/-!
# Completing a row label by label

`cup ψ` is the mean of `ψ` after one more uniform inside label is added and a uniform outside label is removed. The mean of `ψ` over a partner of
offset `n` disjoint from a row, and the mean over a partner of offset `0` disjoint from the row that is then completed, differ by `C n / m`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α}

noncomputable def cup (U : Finset α) (ψ : Finset α → Finset α → ℝ) (A A' : Finset α) : ℝ := 𝔼 x ∈ U \ A, 𝔼 y ∈ A', ψ (insert x A) (A'.erase y)

theorem up_im (ψ : Finset α → Finset α → ℝ) (w : Od U) (w' : Od V) (Q : Finset (Fin U.card)) (T : Finset (Fin V.card)) :
    cup U ψ (w.im Q) (w'.im T) = 𝔼 i ∈ Qᶜ, 𝔼 k ∈ T, ψ (w.im (insert i Q)) (w'.im (T.erase k)) := by
  unfold cup
  have e : U \ w.im Q = w.im Qᶜ := by
    have := w.im_sdiff univ Q; rw [w.im_univ] at this; rw [← this, compl_eq_univ_sdiff]
  have ex : ∀ (W : Finset α) (v : Od W) (S : Finset (Fin W.card)) (g : α → ℝ), 𝔼 x ∈ v.im S, g x = 𝔼 i ∈ S, g (v i) := by
    intro W v S g
    simp only [expect_eq_sum_div_card]
    rw [v.card_im, Od.im, sum_image fun a _ b _ h => v.inj h]
  rw [e, ex]
  refine expect_congr rfl fun i _ => ?_
  rw [ex]
  refine expect_congr rfl fun k _ => ?_
  have a1 : w.im (insert i Q) = insert (w i : α) (w.im Q) := image_insert _ _ _
  have a2 : w'.im (T.erase k) = (w'.im T).erase (w' k : α) := image_erase w'.inj _ _
  rw [a1, a2]

theorem expect_le_of {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {g : ι → ℝ} {a : ℝ} (h : ∀ i ∈ s, g i ≤ a) : 𝔼 i ∈ s, g i ≤ a := by
  rw [← expect_const hs a]; exact expect_le_expect h

theorem up_sq {ψ : Finset α → Finset α → ℝ} {Q Q₀ : Finset (Fin U.card)} {T T₀ : Finset (Fin V.card)} (h1 : Q₀.card = Q.card + 1)
    (h2 : T₀.card + 1 = T.card) : E2 U V (fun w w' => cup U ψ (w.im Q) (w'.im T) ^ 2) ≤ E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2 := by
  have cQ : Qᶜ.Nonempty := by
    rw [← card_pos, card_compl]; have := card_le_univ Q₀; omega
  have cT : T.Nonempty := by rw [← card_pos]; omega
  calc _ ≤ E2 U V (fun w w' => 𝔼 i ∈ Qᶜ, 𝔼 k ∈ T, ψ (w.im (insert i Q)) (w'.im (T.erase k)) ^ 2) := by
        refine E2_mono fun w w' => ?_
        rw [up_im]
        exact (expect_sq_le cQ _).trans (expect_le_expect fun i _ => expect_sq_le cT _)
    _ = 𝔼 i ∈ Qᶜ, 𝔼 k ∈ T, E2 U V fun w w' => ψ (w.im (insert i Q)) (w'.im (T.erase k)) ^ 2 := by
        unfold E2
        rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
        refine expect_congr rfl fun Q _ => ?_
        rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
    _ = _ := by
        rw [← expect_const cQ (E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2)]
        refine expect_congr rfl fun i hi => ?_
        rw [← expect_const cT (E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2)]
        refine expect_congr rfl fun k hk => ?_
        exact E2_row (by rw [card_insert_of_notMem (mem_compl.1 hi), h1]) (by rw [card_erase_of_mem hk]; omega) fun A A' => ψ A A' ^ 2

theorem mul_up (φ ψ : Finset α → Finset α → ℝ) (P Q : Finset (Fin U.card)) (S T : Finset (Fin V.card)) :
    E2 U V (fun w w' => φ (w.im P) (w'.im S) * cup U ψ (w.im Q) (w'.im T)) =
      𝔼 i ∈ Qᶜ, 𝔼 k ∈ T, E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im (insert i Q)) (w'.im (T.erase k)) := by
  simp only [up_im, mul_expect, E2]
  rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
  refine expect_congr rfl fun Q _ => ?_
  rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]

/-- one step of the completion -/
theorem comp_step {p₁ : ℝ} (hp : 0 < p₁) (hU : 0 < U.card) {P Q Q₀ : Finset (Fin U.card)} {S T T₀ : Finset (Fin V.card)} (dQ : Disjoint P Q)
    (dT : Disjoint S T) (dQ₀ : Disjoint P Q₀) (dT₀ : Disjoint S T₀) (h1 : Q₀.card = Q.card + 1) (h2 : T₀.card + 1 = T.card)
    (hP1 : p₁ * U.card ≤ P.card) (hQ1 : p₁ * U.card ≤ Q₀.card) (hPQ : (P.card : ℝ) + Q₀.card + p₁ * U.card ≤ U.card)
    (φ ψ : Finset α → Finset α → ℝ) :
    |E2 U V (fun w w' => φ (w.im P) (w'.im S) * (dis2 U V Q.card T.card (cup U ψ) (w.im P) (w'.im S) - dis2 U V Q₀.card T₀.card ψ (w.im P) (w'.im S)))| ≤
      1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2)) := by
  have cQ : Qᶜ.Nonempty := by
    rw [← card_pos, card_compl]; have := card_le_univ Q₀; omega
  have cT : T.Nonempty := by rw [← card_pos]; omega
  simp only [mul_sub]
  rw [E2_sub, dis2_exact dQ dT, dis2_exact dQ₀ dT₀, mul_up]
  set Z := E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im Q₀) (w'.im T₀)
  set R := 1 / (p₁ ^ 4 * U.card) * (√(E2 U V fun w w' => φ (w.im P) (w'.im S) ^ 2) * √(E2 U V fun w w' => ψ (w.im Q₀) (w'.im T₀) ^ 2))
  rw [← expect_const cQ Z, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_of cQ fun i hi => ?_)
  rw [← expect_const cT Z, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le_of cT fun k hk => ?_)
  refine pair_change hp hU (by rw [card_insert_of_notMem (mem_compl.1 hi), h1]) (by rw [card_erase_of_mem hk]; omega)
    (disjoint_of_subset_right (erase_subset _ _) dT) dT₀ dQ₀ ?_ hP1 hQ1 hPQ φ ψ
  refine (card_le_card (t := {i}) fun x hx => ?_).trans (card_singleton i).le
  rw [mem_inter, mem_insert] at hx
  rcases hx.2 with h | h
  · exact mem_singleton.2 h
  · exact absurd h (disjoint_left.1 dQ hx.1)

/-- the completed rows of a row that contains `P` inside, and is contained in `S` outside -/
theorem cond_step {P Q : Finset (Fin U.card)} {S T : Finset (Fin V.card)} (hP : P ⊆ Q) (hT : T ⊆ S) {i : Fin U.card} (hi : i ∉ Q)
    {k : Fin V.card} (hk : k ∈ T) (φ ψ : Finset α → Finset α → ℝ) :
    E2 U V (fun w w' => φ (w.im P) (w'.im S) * cup U ψ (w.im Q) (w'.im T)) =
      E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im (insert i Q)) (w'.im (T.erase k)) := by
  rw [mul_up]
  set Z := E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im (insert i Q)) (w'.im (T.erase k))
  rw [← expect_const ⟨i, mem_compl.2 hi⟩ Z]
  refine expect_congr rfl fun i' hi' => ?_
  rw [← expect_const ⟨k, hk⟩ Z]
  refine expect_congr rfl fun k' hk' => ?_
  have hi1 := mem_compl.1 hi'
  -- the two swaps
  have s1 : ∀ x, Equiv.swap i i' x ∈ P ↔ x ∈ P := fun x => by
    by_cases a : x = i
    · subst a; rw [Equiv.swap_apply_left]; exact iff_of_false (fun h => hi1 (hP h)) fun h => hi (hP h)
    · by_cases b : x = i'
      · subst b; rw [Equiv.swap_apply_right]; exact iff_of_false (fun h => hi (hP h)) fun h => hi1 (hP h)
      · rw [Equiv.swap_apply_of_ne_of_ne a b]
  have s2 : ∀ x, Equiv.swap k k' x ∈ S ↔ x ∈ S := fun x => by
    by_cases a : x = k
    · subst a; rw [Equiv.swap_apply_left]; exact iff_of_true (hT hk') (hT hk)
    · by_cases b : x = k'
      · subst b; rw [Equiv.swap_apply_right]; exact iff_of_true (hT hk) (hT hk')
      · rw [Equiv.swap_apply_of_ne_of_ne a b]
  have im1 : ∀ w : Od U, Od.im ((Equiv.swap i i').trans w) (insert i Q) = w.im (insert i' Q) := by
    intro w
    have : (insert i Q).image (Equiv.swap i i') = insert i' Q := by
      rw [image_insert, Equiv.swap_apply_left]
      congr 1
      refine (image_congr fun x hx => ?_).trans image_id
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ hx)) fun h => hi1 (h ▸ hx)
    rw [← this, Od.im, Od.im, image_image]; rfl
  have im2 : ∀ w : Od V, Od.im ((Equiv.swap k k').trans w) (T.erase k) = w.im (T.erase k') := by
    intro w
    have : (T.erase k).image (Equiv.swap k k') = T.erase k' := by
      rw [image_erase (Equiv.injective _), Equiv.swap_apply_left]
      congr 1
      ext x
      rw [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases a : y = k
        · subst a; rwa [Equiv.swap_apply_left]
        · by_cases b : y = k'
          · subst b; rwa [Equiv.swap_apply_right]
          · rwa [Equiv.swap_apply_of_ne_of_ne a b]
      · intro hx
        refine ⟨Equiv.swap k k' x, ?_, Equiv.swap_apply_self _ _ _⟩
        by_cases a : x = k
        · subst a; rwa [Equiv.swap_apply_left]
        · by_cases b : x = k'
          · subst b; rwa [Equiv.swap_apply_right]
          · rwa [Equiv.swap_apply_of_ne_of_ne a b]
    rw [← this, Od.im, Od.im, image_image]; rfl
  show _ = E2 U V fun w w' => φ (w.im P) (w'.im S) * ψ (w.im (insert i Q)) (w'.im (T.erase k))
  unfold E2
  rw [← perm_inv (Equiv.swap i i') fun w => 𝔼 w' : Od V, φ (w.im P) (w'.im S) * ψ (w.im (insert i Q)) (w'.im (T.erase k))]
  refine expect_congr rfl fun w _ => ?_
  rw [← perm_inv (Equiv.swap k k') fun w' => φ (Od.im ((Equiv.swap i i').trans w) P) (w'.im S) * ψ (Od.im ((Equiv.swap i i').trans w) (insert i Q)) (w'.im (T.erase k))]
  refine expect_congr rfl fun w' _ => ?_
  rw [im_perm w _ s1, im_perm w' _ s2, im1, im2]

end Last
