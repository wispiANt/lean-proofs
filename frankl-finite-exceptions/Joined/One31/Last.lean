module

public import Joined.One31.Linear

@[expose] public section

open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {V U P W : Finset ℕ} {F : Finset ℕ → ℝ} {u l a b v w : ℕ} {q : ℝ}

/-- some set in the support of a weight is at most the weighted mean -/
theorem pick {W Z : Finset ℕ → ℝ} {c : ℝ} (hW : ∀ A ⊆ V, A.card = a → 0 ≤ W A) (h0 : 0 < avg V a W)
    (h : avg V a (fun A => W A * Z A) ≤ c * avg V a W) : ∃ A ⊆ V, A.card = a ∧ 0 < W A ∧ Z A ≤ c := by
  by_contra hn
  push Not at hn
  obtain ⟨A, hA, hAc, hA0⟩ := exists_pos h0
  have h1 : 0 < ∑ A ∈ V.powersetCard a, W A * (Z A - c) := by
    refine sum_pos' (fun B hB => ?_) ⟨A, mem_powersetCard.mpr ⟨hA, hAc⟩, mul_pos hA0 (sub_pos.mpr (hn A hA hAc hA0))⟩
    obtain ⟨b1, b2⟩ := mem_powersetCard.mp hB
    rcases (hW B b1 b2).eq_or_lt with e | e
    · rw [← e, zero_mul]
    · exact (mul_pos e (sub_pos.mpr (hn B b1 b2 e))).le
  have h2 : 0 < avg V a (fun A => W A * (Z A - c)) :=
    div_pos h1 (choose_pos' (hAc ▸ card_le_card hA))
  rw [avg_congr (g := fun A => W A * Z A - W A * c) fun _ _ _ => by ring, avg_sub, avg_mul_right] at h2
  linarith

/-- Let `m` be the mean missing degree of the last remaining point, under the conditions of the induction. If `φ` is at most
a multiple `A (y - m)²` with `A` times the variance bound at most `C`, then the mean of `φ` is at most `C`. -/
theorem last_quad (r : Rate l q) (hu : 1 ≤ u) (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1) {x C : ℝ} {φ : ℝ → ℝ}
    (hC : ∀ m, 0 ≤ m → m ≤ x → m ≤ 1 →
      ∃ A, 0 ≤ A ∧ (∀ y, 0 ≤ y → y ≤ 1 → φ y ≤ A * (y - m)^2) ∧ A * (q^2 * (m - m^2)) ≤ C) :
    ∀ b ≤ u, ∀ V : Finset ℕ, V.card = l * u + b → Inc V F → ld V u F ≤ x →
      avg V b (fun P => φ (ld (V \ P) u F)) ≤ C := by
  have hl := r.hl
  have hlu : 13 * u ≤ l * u := Nat.mul_le_mul_right _ hl
  intro b
  induction b with
  | zero =>
    intro _ V _ _ hx
    have h0 : 0 ≤ ld V u F := ld_nonneg hF0
    have h01 : ld V u F ≤ 1 := avg_le (by
      have := card_erase_of_mem (top_mem (V := V) (card_pos.mp (by omega))); omega) fun _ _ _ => hF1 _
    obtain ⟨A, hA, h1, h2⟩ := hC _ h0 hx h01
    rw [avg_zero, sdiff_empty]
    have h3 := h1 _ h0 h01
    rw [sub_self] at h3
    have : 0 ≤ ld V u F - ld V u F ^ 2 := by nlinarith
    have : 0 ≤ A * (q^2 * (ld V u F - ld V u F ^ 2)) := by positivity
    linarith
  | succ b ih =>
    intro hb V hV hinc hx
    have hne : V.Nonempty := card_pos.mp (by omega)
    set v := top V with hv
    have hvV : v ∈ V := top_mem hne
    set U := V.erase v with hU
    have hUc : U.card = l * u + b := by rw [hU, card_erase_of_mem hvV]; omega
    have h1 : avg U b (fun P => φ (ld (V \ insert v P) u F)) ≤ C := by
      have h2 := ih (by omega) U hUc (hinc.mono (erase_subset _ _)) ((ld_step hu (by omega) hinc).trans hx)
      refine le_trans (le_of_eq (avg_congr fun P _ _ => ?_)) h2
      congr 2
      ext z; simp only [mem_sdiff, mem_insert, hU, mem_erase]; tauto
    have h2 : avg U (b+1) (fun P => φ (ld (V \ P) u F)) ≤ C := by
      set G : Finset ℕ → ℝ := fun A => F (insert v A) with hG
      have e : ∀ P ⊆ U, ld (V \ P) u F = avg (U \ P) (u-1) G := by
        intro P hP
        have hvP : v ∉ P := fun e => (mem_erase.mp (hP e)).1 rfl
        have : top (V \ P) = v := top_eq (mem_sdiff.mpr ⟨hvV, hvP⟩) fun x hx => le_top (mem_sdiff.mp hx).1
        unfold ld
        rw [this, ← erase_sdiff_comm]
      have h0 : 0 ≤ ld V u F := ld_nonneg hF0
      have h01 : ld V u F ≤ 1 := avg_le (V := U) (a := u-1) (by omega) fun _ _ _ => hF1 _
      obtain ⟨A, hA, a1, a2⟩ := hC _ h0 hx h01
      refine le_trans ?_ a2
      have hd := dev (V := U) (F := G) (a := u-1) (b := b+1) (by omega) (by omega) (c := l) ?_ (fun _ => hF0 _) (fun _ => hF1 _)
      · rw [show (l:ℝ) = ((l+1:ℕ):ℝ) - 1 by push_cast; ring] at hd
        have hd' := r.of_dev hd
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' hA)
        rw [← avg_mul_left]
        refine avg_mono fun P hP hPc => ?_
        rw [e P hP]
        exact a1 _ (avg_nonneg fun _ _ _ => hF0 _)
          (avg_le (by rw [card_sdiff_of_subset hP]; omega) fun _ _ _ => hF1 _)
      · rw [hUc, Nat.cast_sub hu]; push_cast
        have b1 : (b:ℝ) + 1 ≤ u := by exact_mod_cast hb
        have b0 : (0:ℝ) ≤ b := Nat.cast_nonneg _
        have l1 := r.lR
        have a1 : (l:ℝ) * (b+1) ≤ l * u + b - (u - 1) := by nlinarith
        have a2 : (l:ℝ) * (u - 1) ≤ l * u + b - (b + 1) := by nlinarith
        calc (l:ℝ)^2 * ((u-1)*(b+1)) = (l * (b+1)) * (l * (u-1)) := by ring
          _ ≤ _ := mul_le_mul a1 a2 (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    rw [avg_split hvV (by omega)]
    have q0 : 0 ≤ ((b:ℝ)+1) / V.card := by positivity
    have q1 : ((b:ℝ)+1) / V.card ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < V.card))]
      exact_mod_cast (by omega : b + 1 ≤ V.card)
    have := mul_le_mul_of_nonneg_left h1 q0
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - ((b:ℝ)+1) / V.card)
    linarith

/-- the same for a block through the last point -/
theorem last_quad_through (r : Rate l q) (g : Gr V (l+1) u v w) (hF0 : ∀ A, 0 ≤ F A) (hF1 : ∀ A, F A ≤ 1)
    (hF : Inc V F) {C : ℝ} {φ : ℝ → ℝ}
    (hC : ∀ m, 0 ≤ m → m ≤ ld V u F → m ≤ 1 →
      ∃ A, 0 ≤ A ∧ (∀ y, 0 ≤ y → y ≤ 1 → φ y ≤ A * (y - m)^2) ∧ A * (q^2 * (m - m^2)) ≤ C) :
    avg (V.erase v) (u-1) (fun P => φ (ld (V \ insert v P) u F)) ≤ C := by
  have h1 := g.card1; have h2 := g.hu; have h3 := g.hV; have h4 := g.big
  have h5 : (l+1) * u = l * u + u := by ring
  simp only [g.sd]
  refine last_quad r g.hu hF0 hF1 hC (u-1) (by omega) _ (by omega) (hF.mono (erase_subset _ _)) ?_
  have := ld_step (V := V) g.hu (by omega) hF
  rwa [g.v_top] at this

end One31
