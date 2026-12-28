module

public import FixedProof.RowGeometry

@[expose] public section

open Finset
open scoped Pointwise

namespace Last.Signs

variable {n m d K L r t u : ℕ}
/-- the offsets of the clip -/
abbrev Clip (r L : ℕ) := {l : ℤ // l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ)}

/-- the sets of a row with `D` repeats and a fixed start, through the clip -/
def rowSets (n m d K L r D : ℕ) (σ : Equiv.Perm (Fin n)) : Clip r L → Finset (Fin n) := fun l => σ • rowPos n m d D (rank K l)
/-- the sets of the uniform chain through the clip -/
def chainSets (n m d K L r : ℕ) (σ : Equiv.Perm (Fin n)) : Clip r L → Finset (Fin n) := fun l => chain m d σ (rank K l)

theorem rank_mono (K : ℕ) {i j : ℤ} (h : i ≤ j) : rank K i ≤ rank K j := by unfold rank; omega
theorem rank_nat (K j : ℕ) : rank K (j : ℤ) = K + j := by unfold rank; omega
theorem rank_neg (K j : ℕ) : rank K (-(j : ℤ)) = K - j := by unfold rank; omega

theorem smul_sdiff'' (σ : Equiv.Perm (Fin n)) (X Y : Finset (Fin n)) : σ • (X \ Y) = σ • X \ σ • Y := image_sdiff _ _ σ.injective

/-! ## The positions that a row does not see -/

/-- the inside positions outside all sets of the clip -/
def Zin (n m d K L : ℕ) : Finset (Fin n) := inside n m \ start n m d (rank K L)
/-- the outside positions outside all sets (rows without repeats) or inside all sets (rows with repeats) -/
def Zout (n m d K L r D : ℕ) : Finset (Fin n) :=
  if D = 0 then (inside n m)ᶜ \ start n m d (rank K (-(((r - 1) * L : ℕ) : ℤ) + 1)) else start n m d (rank K L) ∩ (inside n m)ᶜ

theorem zin_sub : Zin n m d K L ⊆ inside n m := sdiff_subset
theorem zout_sub {D : ℕ} : Zout n m d K L r D ⊆ (inside n m)ᶜ := by unfold Zout; split <;> [exact sdiff_subset; exact inter_subset_right]

theorem sdiff_card_aux {I P : Finset (Fin n)} (hP : P ⊆ I) {c : ℝ} (h1 : P.card < I.card)
    (q : (I.card : ℝ) * (1 / P.card + 1 / (I.card - P.card)) ≤ c) : (I.card : ℝ) ≤ c * (I \ P).card := by
  have c' := card_sdiff_of_subset hP
  rw [c', Nat.cast_sub h1.le]
  have a1 : (0 : ℝ) < I.card - P.card := by rw [sub_pos]; exact_mod_cast h1
  rw [mul_add] at q
  have : (I.card : ℝ) * (1 / (I.card - P.card)) ≤ c := le_trans (le_add_of_nonneg_left (by positivity)) q
  rwa [mul_one_div, div_le_iff₀ a1] at this

theorem zin_card (s : Frame r n t u d m K L) : 0 < (Zin n m d K L).card ∧ (Zin n m d K L).card < (inside n m).card ∧
    t - 1 ≤ (Zin n m d K L).card ∧ ((inside n m).card : ℝ) ≤ 5 * r * (Zin n m d K L).card := by
  have b1 := s.B5; have b3 := s.LB; have b4 := s.K3; have b8 := s.ht
  have e : Zin n m d K L = inside n m \ pos n m d K (inside n m) L := by ext x; simp only [Zin, pos, mem_sdiff, mem_inter]; tauto
  have ph := s.ratio (.inl rfl) (l := L) (by omega) le_rfl
  have ci := s.card_in (l := L) (by omega) le_rfl
  have cI := card_inside s.mln
  have sub : pos n m d K (inside n m) L ⊆ inside n m := inter_subset_right
  rw [e]
  have c := card_sdiff_of_subset sub
  exact ⟨by omega, by omega, by omega, sdiff_card_aux sub ph.2.1 ph.2.2⟩

theorem zout_card (s : Frame r n t u d m K L) (D : ℕ) : 0 < (Zout n m d K L r D).card ∧ (Zout n m d K L r D).card < (inside n m)ᶜ.card ∧
    u + t - 1 ≤ (Zout n m d K L r D).card ∧ ((inside n m)ᶜ.card : ℝ) ≤ 5 * r * (Zout n m d K L r D).card := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have b8 := s.ht; have b7 := s.hL
  have cO := card_outside s.mln
  have sub : ∀ l, pos n m d K (inside n m)ᶜ l ⊆ (inside n m)ᶜ := fun l => inter_subset_right
  unfold Zout
  split
  · have pl := s.ratio (.inr rfl) (l := -(((r - 1) * L : ℕ) : ℤ) + 1) (by omega) (by omega)
    have cl := s.card_ou (l := -(((r - 1) * L : ℕ) : ℤ) + 1) (by omega) (by omega)
    have e : (inside n m)ᶜ \ start n m d (rank K (-(((r - 1) * L : ℕ) : ℤ) + 1)) = (inside n m)ᶜ \ pos n m d K (inside n m)ᶜ (-(((r - 1) * L : ℕ) : ℤ) + 1) := by
      ext x; simp only [pos, mem_sdiff, mem_inter]; tauto
    rw [e]
    have c := card_sdiff_of_subset (sub (-(((r - 1) * L : ℕ) : ℤ) + 1))
    exact ⟨by omega, by omega, by omega, sdiff_card_aux (sub _) pl.2.1 pl.2.2⟩
  · have ph := s.ratio (.inr rfl) (l := L) (by omega) le_rfl
    have co := s.card_ou (l := L) (by omega) le_rfl
    change 0 < (pos n m d K (inside n m)ᶜ L).card ∧ (pos n m d K (inside n m)ᶜ L).card < _ ∧ _ ≤ (pos n m d K (inside n m)ᶜ L).card ∧ _ ≤ 5 * (r : ℝ) * (pos n m d K (inside n m)ᶜ L).card
    refine ⟨ph.1, ph.2.1, by omega, ?_⟩
    have q := ph.2.2
    have a0 : (0 : ℝ) < (pos n m d K (inside n m)ᶜ L).card := by exact_mod_cast ph.1
    have a1 : (0 : ℝ) < (inside n m)ᶜ.card - (pos n m d K (inside n m)ᶜ L).card := by rw [sub_pos]; exact_mod_cast ph.2.1
    rw [mul_add] at q
    have : ((inside n m)ᶜ.card : ℝ) * (1 / (pos n m d K (inside n m)ᶜ L).card) ≤ 5 * r :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr a1.le))) q
    rwa [mul_one_div, div_le_iff₀ a0] at this

/-- a permutation of unseen inside positions fixes all sets of the clip -/
theorem blind_in (s : Frame r n t u d m K L) {π : Equiv.Perm (Fin n)} (h : ∀ x, x ∉ Zin n m d K L → π x = x) (l : Clip r L) :
    π • start n m d (rank K l.1) = start n m d (rank K l.1) := by
  have hl := mem_Ioc.mp l.2
  have b1 := s.B5; have b2 := s.Bd
  have r1 := rank_mono K hl.2
  have e1 : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
  have b3 := s.LB
  refine smul_disj h (disjoint_left.mpr fun x hx hz => ?_)
  rw [Zin, mem_sdiff, mem_inside, mem_startS (by omega)] at hz
  rw [mem_startS (by omega)] at hx; omega

theorem blind_out (s : Frame r n t u d m K L) {D : ℕ} {π : Equiv.Perm (Fin n)} (h : ∀ x, x ∉ Zout n m d K L r D → π x = x) (l : Clip r L) :
    π • start n m d (rank K l.1) = start n m d (rank K l.1) := by
  have hl := mem_Ioc.mp l.2
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b7 := s.hL
  have r1 := rank_mono K hl.2
  have r2 := rank_mono K (show -(((r - 1) * L : ℕ) : ℤ) + 1 ≤ l.1 by omega)
  have e1 : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
  have r3 := rank_mono K (show -(((r - 1) * L : ℕ) : ℤ) + 1 ≤ L by omega)
  unfold Zout at h
  by_cases hD : D = 0
  · simp only [hD, ite_true] at h
    refine smul_disj h (disjoint_left.mpr fun x hx hz => ?_)
    rw [mem_sdiff, mem_compl, mem_inside, mem_startS (by omega)] at hz
    rw [mem_startS (by omega)] at hx; omega
  · simp only [hD, ite_false] at h
    refine smul_super h fun x hx => ?_
    rw [mem_inter, mem_compl, mem_inside, mem_startS (by omega)] at hx
    rw [mem_startS (by omega)]; omega

/-- the positions of the repeats after the rotation -/
theorem reps_turn {D : ℕ} (hD : D = u + t - 1 ∨ D = 0) (s : Frame r n t u d m K L) {τ : Equiv.Perm (Fin n)}
    (h2 : ∀ x, (τ x).val = if x.val < m then x.val else if x.val < m + D then x.val + (n - D - m) else x.val - D) :
    τ⁻¹ • holes n m t = holes n m t ∧ τ⁻¹ • reps n (u + t - 1) ⊆ Zout n m d K L r D := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have b6 := s.mn; have b7 := s.hL; have b8 := s.ht
  constructor
  · rw [inv_smul_eq_iff]
    ext x; obtain ⟨x, rfl⟩ := τ.surjective x
    rw [mem_smul']; simp only [holes, mem_filter, mem_univ, true_and, h2]
    by_cases h : x.val < m
    · simp only [h, ite_true]
    · have h' : ¬ (τ x).val < m := by rw [h2, ite_eq_right h]; clear h2; split <;> omega
      rw [← h2]; exact iff_of_false (fun q => h' q.2) fun q => h q.2
  · intro x hx
    have := x.2
    rw [← mem_smul' (σ := τ), smul_inv_smul] at hx
    have hx : n - (u + t - 1) ≤ (τ x).val := by simpa [reps] using hx
    rw [h2] at hx
    have e1 : ((rank K L : ℕ) : ℤ) = K + L := by unfold rank; omega
    have e2 : ((rank K (-(((r - 1) * L : ℕ) : ℤ) + 1) : ℕ) : ℤ) = K + (-(((r - 1) * L : ℕ) : ℤ) + 1) := by unfold rank; omega
    unfold Zout
    by_cases hD0 : D = 0
    · rw [ite_eq_left hD0, mem_sdiff, mem_compl, mem_inside, mem_startS (by omega)]
      split_ifs at hx <;> omega
    · rw [ite_eq_right hD0, mem_inter, mem_compl, mem_inside, mem_startS (by omega)]
      split_ifs at hx <;> omega

end Last.Signs
