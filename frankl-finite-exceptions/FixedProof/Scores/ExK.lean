module

public import FixedProof.Scores.ExJ

@[expose] public section

/-! # Lemma 45, steps (1) and (2), inside and outside -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {c : Fin n → ℝ} {Q β : ℝ}

/-- the positions `t, t + 1, ...` -/
def at' (N k : ℕ) (t : ℕ) (h : t + k ≤ N) (s : Fin k) : Fin N := ⟨t + s, by have := s.2; omega⟩

theorem at_dis {N k t t' : ℕ} (h : t + k ≤ N) (h' : t' + k ≤ N) (ht : t + k ≤ t') : Dis (at' N k t h) (at' N k t' h') := by
  refine ⟨fun a b q => ?_, fun a b q => ?_, fun a b q => ?_⟩
  · have := congrArg Fin.val q; simp only [at'] at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val q; simp only [at'] at this; exact Fin.ext (by omega)
  · have := congrArg Fin.val q; simp only [at'] at this; have := a.2; omega

/-- the sum over the single swaps -/
theorem single_sum {k : ℕ} {p x : ℝ} (p0 : 0 ≤ p) {g : Fin k → ℝ} (h : ∀ s, g s ≤ x) : p * ∑ s, g s ≤ p * (k * x) := by
  refine mul_le_mul_of_nonneg_left ?_ p0
  have := sum_le_sum fun s (_ : s ∈ univ) => h s
  simpa using this

/-- the common hypotheses -/
structure Hyp (U V : Finset (Fin n)) (f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop) (r : ℕ) (B L κ e : ℤ) (p₁ : ℝ) (R : ℤ) (c : Fin n → ℝ) (Q β D : ℝ) : Prop where
  h : Nest V B L f
  hn : NumO r U.card V.card B L κ e p₁ R
  hUV : U.card ≤ 2 * V.card
  hU : 0 < U.card
  hD1 : 1 ≤ D
  hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12
  hc : Score U V c Q
  hz : Siz U.card V.card B κ e β
  B1 : 1 ≤ B

/-- step bounds for `F` -/
noncomputable def aF (r : ℕ) (D p₁ : ℝ) (M : ℕ) : ℝ := 64 * r * D / (p₁ ^ 4 * M)
noncomputable def sF (r : ℕ) (D p₁ : ℝ) (M : ℕ) : ℝ := 6144 * r ^ 2 * D ^ 2 / (p₁ ^ 4 * M)
/-- step bounds for `F - Z` -/
noncomputable def aH (r : ℕ) (D p₁ β Q : ℝ) (M : ℕ) : ℝ := aF r D p₁ M + β * (5 * √Q)
noncomputable def sH (r : ℕ) (D p₁ β Q : ℝ) (M : ℕ) : ℝ := 2 * (sF r D p₁ M + 4 * β * Q)

/-- `E min(|T - F(X_T)|, 1)` -/
noncomputable def mis (U V : Finset (Fin n)) (f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop) (r : ℕ) (B L κ e : ℤ) : ℝ :=
  E2 U V fun w w' => min |(co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')| 1

/-- `‖T - Z₀‖²` -/
noncomputable def dev (U V : Finset (Fin n)) (f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop) (B L κ e : ℤ) (c : Fin n → ℝ) : ℝ :=
  E2 U V fun w w' => ((co f κ e B L w w' : ℝ) - rw' κ e 0 (zs c) w w') ^ 2

variable {D : ℝ}

theorem inside45 (H : Hyp U V f r B L κ e p₁ R c Q β D) {k t : ℕ} (hk : 0 < k) (k1 : (2 * k : ℤ) + 1 + B ≤ κ) (k3 : (k : ℤ) + e + B + 1 ≤ V.card) (ht : (t : ℤ) = κ + B)
    (h1 : 0 + k ≤ U.card) (h2 : t + k ≤ U.card) {ρ p : ℝ} (hρ : 0 < ρ) (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) :
    1 - err45 (mis U V f r B L κ e) (p * (k * (16 * r ^ 2 * dev U V f B L κ e c / (p₁ * U.card) + 8 * th r κ B U.card ^ 2 * Q / U.card))) (aF r D p₁ U.card) (sF r D p₁ U.card)
        (aH r D p₁ β Q U.card) (sH r D p₁ β Q U.card) (p * (k * (4 * (Q / U.card)))) ρ B k ≤
      E2 U V fun w _ => ∑ S : Finset (Fin k), Sc.wt p S * Real.cos (2 * Real.pi * ∑ s ∈ S, (c (w (at' _ k t h2 s)) - c (w (at' _ k 0 h1 s)))) := by
  obtain ⟨h, hn, hUV, hU, hD1, hD, hc, hz, B1⟩ := H
  have dis : Dis (at' U.card k 0 h1) (at' U.card k t h2) := at_dis h1 h2 (by omega)
  have sF := ste_F h hn hUV hU hD1 hD
  have sH := sF.sub (ste_Z hn.toNum hc hz.hβ hz.b1 hz.b4)
  have hr := hn.toNum.room
  have hB := hn.LB.1
  have hiv : ∀ s, ((at' U.card k 0 h1 s : Fin _) : ℤ) = s := fun s => by simp [at']
  have hjv : ∀ s, ((at' U.card k t h2 s : Fin _) : ℤ) = κ + B + s := fun s => by simp only [at']; push_cast; rw [ht]
  have sk : ∀ s : Fin k, ((s : ℕ) : ℤ) < k := fun s => by exact_mod_cast s.2
  have sk0 : ∀ s : Fin k, (0 : ℤ) ≤ ((s : ℕ) : ℤ) := fun s => by positivity
  have e1 : B + 1 ≤ e := by
    have := hn.e1; have := hn.hR
    have r3' : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
    have := mul_le_mul_of_nonneg_right r3' hB
    linarith
  set A := iv U.card k (κ - B - 1) with hA
  set A' := iv V.card (e + B + 1) V.card with hA'
  have kU : (t : ℤ) + k ≤ U.card := by exact_mod_cast h2
  have cA : (A.card : ℤ) = κ - B - 1 - k := card_iv (by positivity) (by linarith) (by linarith)
  have cA' : (A'.card : ℤ) = V.card - (e + B + 1) := card_iv (by linarith) (by linarith) le_rfl
  have kr : (0 : ℤ) < k := by exact_mod_cast hk
  have hf : ∀ S : Finset (Fin k), Fre U V κ e B (swp (at' U.card k 0 h1) (at' U.card k t h2) S) (Equiv.refl _) A A' := by
    intro S
    refine ⟨hB, by linarith, by zify at h2; linarith, e1, by linarith, fun x x1 x2 => swp_fix dis (fun s q => ?_) fun s q => ?_, fun _ _ _ => rfl, fun x hx => ?_, fun x hx => ⟨(mem_iv.1 hx).1, rfl⟩,
      card_pos.1 (by zify; linarith), card_pos.1 (by zify; linarith)⟩
    · have := hiv s; rw [← q] at this; have := sk s; linarith
    · have := hjv s; rw [← q] at this; have := sk0 s; linarith
    · obtain ⟨x1, x2⟩ := mem_iv.1 hx
      refine ⟨x2, swp_fix dis (fun s q => ?_) fun s q => ?_⟩
      · have := hiv s; rw [← q] at this; have := sk s; linarith
      · have := hjv s; rw [← q] at this; have := sk0 s; linarith
  have score : ∀ (S : Finset (Fin k)) (j : ℤ), -B ≤ j → j ≤ B → ∀ (w : Od U) (w' : Od V),
      atR κ e j (zs c) ((swp (at' U.card k 0 h1) (at' U.card k t h2) S).trans w) ((Equiv.refl _ : Equiv.Perm (Fin V.card)).trans w') - atR κ e j (zs c) w w' =
        ∑ s ∈ S, (c (w (at' _ k t h2 s)) - c (w (at' _ k 0 h1 s))) := by
    intro S j j1 j2 w w'
    simp only [atR, zs]
    rw [swp_sum dis w (fun s => by rw [mem_pI, hiv]; have := sk s; linarith) (fun s => by rw [mem_pI, hjv]; have := sk0 s; linarith) S, Equiv.refl_trans]
    ring
  have base := swaps_sq (V := V) dis p0 (by linarith) (atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y))
  have base' := base.trans (single_sum p0 fun s => swap_in h hn hU hc (by rw [hiv]; have := sk s; linarith) (by rw [hjv]; have := sk0 s; linarith))
  have lin := swaps_sq (V := V) dis p0 (by linarith) (atR κ e 0 (zs c))
  have single : ∀ s, E2 U V (fun w w' => (atR κ e 0 (zs c) ((Equiv.swap (at' U.card k 0 h1 s) (at' U.card k t h2 s)).trans w) w' - atR κ e 0 (zs c) w w') ^ 2) ≤ 4 * (Q / U.card) := by
    intro s
    have e : ∀ (w : Od U) (w' : Od V), atR κ e 0 (zs c) ((Equiv.swap (at' U.card k 0 h1 s) (at' U.card k t h2 s)).trans w) w' - atR κ e 0 (zs c) w w' =
        c (w (at' _ k t h2 s)) - c (w (at' _ k 0 h1 s)) := by
      intro w w'
      simp only [atR, zs]
      rw [swap_sum w (by rw [mem_pI, hiv]; have := sk s; linarith) (by rw [mem_pI, hjv]; have := sk0 s; linarith)]; ring
    simp only [e]
    unfold E2; simp only [expect_const univ_nonempty]; exact two_labels hc.qU _ _
  have lin' := lin.trans (single_sum p0 single)
  refine avg_swaps sF sH h hr B1 hk hf (by zify; linarith) (by zify; linarith) score hρ p0 p1 base' (le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) lin')
  congr 2; funext w w'
  rw [← score S 0 (by linarith) hB w w', Equiv.refl_trans]

/-- swaps on the outside, from `swaps_sq` with the sides exchanged -/
theorem swaps_sq' {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι → Fin V.card} (h : Dis i j) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (φ : Od U → Od V → ℝ) :
    ∑ A : Finset ι, Sc.wt p A * E2 U V (fun w w' => (φ w ((swp i j A).trans w') - φ w w') ^ 2) ≤
      p * ∑ s, E2 U V fun w w' => (φ w ((Equiv.swap (i s) (j s)).trans w') - φ w w') ^ 2 := by
  have := swaps_sq (U := V) (V := U) h p0 p1 fun w' w => φ w w'
  have e1 : ∀ A : Finset ι, E2 V U (fun w' w => (φ w ((swp i j A).trans w') - φ w w') ^ 2) = E2 U V fun w w' => (φ w ((swp i j A).trans w') - φ w w') ^ 2 := fun A =>
    E2_swap fun w w' => (φ w ((swp i j A).trans w') - φ w w') ^ 2
  have e2 : ∀ s, E2 V U (fun w' w => (φ w ((Equiv.swap (i s) (j s)).trans w') - φ w w') ^ 2) = E2 U V fun w w' => (φ w ((Equiv.swap (i s) (j s)).trans w') - φ w w') ^ 2 := fun s =>
    E2_swap fun w w' => (φ w ((Equiv.swap (i s) (j s)).trans w') - φ w w') ^ 2
  simp only [e1, e2] at this
  exact this

theorem outside45 (H : Hyp U V f r B L κ e p₁ R c Q β D) (hV : 0 < V.card) {k k₀ t : ℕ} (hk : 0 < k) (hk₀ : 0 < k₀) (k1 : (k₀ : ℤ) + 1 + B ≤ κ) (k2 : (k : ℤ) + B ≤ e)
    (k3 : (k + k₀ : ℤ) + e + B + 1 ≤ V.card) (ht : (t : ℤ) = e + B + 1) (h1 : 0 + k ≤ V.card) (h2 : t + k ≤ V.card) {ρ p : ℝ} (hρ : 0 < ρ) (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2) :
    1 - err45 (mis U V f r B L κ e) (p * (k * (16 * r ^ 2 * dev U V f B L κ e c / (p₁ * V.card) + 8 * ((r - 1) * ((e : ℝ) / (V.card - (e + B))) - 1) ^ 2 * Q / V.card)))
        (aF r D p₁ U.card) (sF r D p₁ U.card) (aH r D p₁ β Q U.card) (sH r D p₁ β Q U.card) (p * (k * (4 * (Q / V.card)))) ρ B k₀ ≤
      E2 U V fun _ w' => ∑ S : Finset (Fin k), Sc.wt p S * Real.cos (2 * Real.pi * ∑ s ∈ S, (c (w' (at' _ k t h2 s)) - c (w' (at' _ k 0 h1 s)))) := by
  obtain ⟨h, hn, hUV, hU, hD1, hD, hc, hz, B1⟩ := H
  have dis : Dis (at' V.card k 0 h1) (at' V.card k t h2) := at_dis h1 h2 (by omega)
  have sF := ste_F h hn hUV hU hD1 hD
  have sH := sF.sub (ste_Z hn.toNum hc hz.hβ hz.b1 hz.b4)
  have hr := hn.toNum.room
  have hB := hn.LB.1
  have hiv : ∀ s, ((at' V.card k 0 h1 s : Fin _) : ℤ) = s := fun s => by simp [at']
  have hjv : ∀ s, ((at' V.card k t h2 s : Fin _) : ℤ) = e + B + 1 + s := fun s => by simp only [at']; push_cast; rw [ht]
  have sk : ∀ s : Fin k, ((s : ℕ) : ℤ) < k := fun s => by exact_mod_cast s.2
  have sk0 : ∀ s : Fin k, (0 : ℤ) ≤ ((s : ℕ) : ℤ) := fun s => by positivity
  have kr : (0 : ℤ) < k := by exact_mod_cast hk
  have kr' : (0 : ℤ) < k₀ := by exact_mod_cast hk₀
  have κU : κ + B ≤ (U.card : ℤ) := by
    have := hn.k2
    have r3' : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
    have := mul_le_mul_of_nonneg_right r3' (by linarith : 0 ≤ κ)
    linarith
  set A := iv U.card 0 (κ - B - 1) with hA
  set A' := iv V.card (e + B + 1 + k) V.card with hA'
  have cA : (A.card : ℤ) = κ - B - 1 - 0 := card_iv le_rfl (by linarith) (by linarith)
  have cA' : (A'.card : ℤ) = V.card - (e + B + 1 + k) := card_iv (by linarith) (by linarith) le_rfl
  have hA2 : (k₀ : ℤ) ≤ A.card := by rw [cA]; linarith
  have hf : ∀ S : Finset (Fin k), Fre U V κ e B (Equiv.refl _) (swp (at' V.card k 0 h1) (at' V.card k t h2) S) A A' := by
    intro S
    refine ⟨hB, by linarith, κU, by linarith, by linarith, fun _ _ _ => rfl, fun x x1 x2 => swp_fix dis (fun s q => ?_) fun s q => ?_, fun x hx => ⟨(mem_iv.1 hx).2, rfl⟩, fun x hx => ?_,
      card_pos.1 (by zify; linarith), card_pos.1 (by zify; linarith)⟩
    · have := hiv s; rw [← q] at this; have := sk s; linarith
    · have := hjv s; rw [← q] at this; have := sk0 s; linarith
    · obtain ⟨x1, x2⟩ := mem_iv.1 hx
      refine ⟨by linarith, swp_fix dis (fun s q => ?_) fun s q => ?_⟩
      · have := hiv s; rw [← q] at this; have := sk s; linarith
      · have := hjv s; rw [← q] at this; have := sk s; linarith
  have score : ∀ (S : Finset (Fin k)) (j : ℤ), -B ≤ j → j ≤ B → ∀ (w : Od U) (w' : Od V),
      atR κ e j (zs c) ((Equiv.refl _ : Equiv.Perm (Fin U.card)).trans w) ((swp (at' V.card k 0 h1) (at' V.card k t h2) S).trans w') - atR κ e j (zs c) w w' =
        ∑ s ∈ S, (c (w' (at' _ k t h2 s)) - c (w' (at' _ k 0 h1 s))) := by
    intro S j j1 j2 w w'
    simp only [atR, zs]
    rw [swp_sum dis w' (fun s => by rw [mem_pO, hiv]; have := sk s; linarith) (fun s => by rw [mem_pO, hjv]; have := sk0 s; linarith) S, Equiv.refl_trans]
    ring
  have base := swaps_sq' (U := U) dis p0 (by linarith) (atR κ e (-B) (fun X Y => FF r U V f κ e B L X Y - zs c X Y))
  have base' := base.trans (single_sum p0 fun s => swap_out h hn hV hc (by rw [hiv]; have := sk s; linarith) (by rw [hjv]; have := sk0 s; linarith))
  have lin := swaps_sq' (U := U) dis p0 (by linarith) (atR κ e 0 (zs c))
  have single : ∀ s, E2 U V (fun w w' => (atR κ e 0 (zs c) w ((Equiv.swap (at' V.card k 0 h1 s) (at' V.card k t h2 s)).trans w') - atR κ e 0 (zs c) w w') ^ 2) ≤ 4 * (Q / V.card) := by
    intro s
    have e : ∀ (w : Od U) (w' : Od V), atR κ e 0 (zs c) w ((Equiv.swap (at' V.card k 0 h1 s) (at' V.card k t h2 s)).trans w') - atR κ e 0 (zs c) w w' =
        c (w' (at' _ k t h2 s)) - c (w' (at' _ k 0 h1 s)) := by
      intro w w'
      simp only [atR, zs]
      rw [swap_sum w' (by rw [mem_pO, hiv]; have := sk s; linarith) (by rw [mem_pO, hjv]; have := sk0 s; linarith)]; ring
    simp only [e]
    unfold E2; rw [expect_const univ_nonempty]; exact two_labels hc.qV _ _
  have lin' := lin.trans (single_sum p0 single)
  refine avg_swaps sF sH h hr B1 hk₀ hf (by exact_mod_cast hA2) (by zify; linarith) score hρ p0 p1 base' (le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) lin')
  congr 2; funext w w'
  rw [← score S 0 (by linarith) hB w w', Equiv.refl_trans]

end Last
