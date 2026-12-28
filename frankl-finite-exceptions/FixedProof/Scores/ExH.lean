module

public import FixedProof.Scores.ExA
public import FixedProof.Scores.CompB

@[expose] public section

/-!
# One exchange changes a mean over disjoint partners very little

`G k` is the mean of `ψ` over a partner disjoint from the row `P' + k`. A Bessel inequality for the labels that a partner does not use gives
`E (G k - G l)² ≤ 8 ‖ψ‖² / |J|`, if `ψ` does not use the positions `J`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α}

theorem exists_move {ι : Type*} [DecidableEq ι] {C : Finset ι} : ∀ (n : ℕ) (Q₀ Q : Finset ι), (Q₀ \ Q).card = n → Q₀ ⊆ C → Q ⊆ C → Q₀.card = Q.card →
    ∃ g : Equiv.Perm ι, Q₀.image g = Q ∧ ∀ x ∉ C, g x = x := by
  intro n
  induction n with
  | zero =>
    intro Q₀ Q h _ _ hc
    have : Q₀ = Q := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h)) hc.ge
    exact ⟨1, by rw [this]; ext x; simp, fun _ _ => rfl⟩
  | succ n ih =>
    intro Q₀ Q h h1 h2 hc
    obtain ⟨x, hx⟩ : (Q₀ \ Q).Nonempty := card_pos.1 (by omega)
    obtain ⟨y, hy⟩ : (Q \ Q₀).Nonempty := card_pos.1 (by rw [← card_sdiff_comm hc]; omega)
    obtain ⟨x1, x2⟩ := mem_sdiff.1 hx
    obtain ⟨y1, y2⟩ := mem_sdiff.1 hy
    have im : Q₀.image (Equiv.swap x y) = insert y (Q₀.erase x) := by
      ext z
      rw [mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases e : u = x
        · subst e; left; exact Equiv.swap_apply_left _ _
        · have e' : u ≠ y := fun e' => y2 (e' ▸ hu)
          rw [Equiv.swap_apply_of_ne_of_ne e e']; exact .inr ⟨e, hu⟩
      · rintro (rfl | ⟨e, hz⟩)
        · exact ⟨x, x1, Equiv.swap_apply_left _ _⟩
        · exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne e fun e' => y2 (e' ▸ hz)⟩
    have hyx : y ∉ Q₀.erase x := fun h => y2 (mem_of_mem_erase h)
    have s1 : insert y (Q₀.erase x) \ Q = (Q₀ \ Q).erase x := by
      ext z; simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨a, b⟩, c⟩
        · exact absurd y1 c
        · exact ⟨a, b, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨.inr ⟨a, b⟩, c⟩
    have q0 : 0 < Q₀.card := card_pos.2 ⟨x, x1⟩
    obtain ⟨g, g1, g2⟩ := ih (insert y (Q₀.erase x)) Q (by rw [s1, card_erase_of_mem hx, h]; rfl)
      (insert_subset (h2 y1) ((erase_subset _ _).trans h1)) h2 (by rw [card_insert_of_notMem hyx, card_erase_of_mem x1, ← hc]; omega)
    refine ⟨(Equiv.swap x y).trans g, ?_, fun z hz => ?_⟩
    · rw [← g1, ← im, image_image]; rfl
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (fun e => hz (by rw [e]; exact h1 x1)) (fun e => hz (by rw [e]; exact h2 y1)), g2 z hz]

theorem two_sided {x y s j a : ℝ} (hj : 0 < j) (hs : 2 ≤ s) (a0 : 0 ≤ a) (x0 : 0 ≤ x) (h : j * (s - 1) * a ≤ x * y) (hy : y ^ 2 ≤ a * (j * s ^ 2)) : a ≤ 4 * x ^ 2 / j := by
  rcases a0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  rw [le_div_iff₀ hj]
  have p : 0 ≤ j * (s - 1) * a := by have : 0 ≤ s - 1 := by linarith
                                     positivity
  have h2 := pow_le_pow_left₀ p h 2
  have h3 : (x * y) ^ 2 ≤ x ^ 2 * (a * (j * s ^ 2)) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hy (sq_nonneg x)
  have h4 : j * a * (j * (s - 1) ^ 2 * a) ≤ j * a * (x ^ 2 * s ^ 2) := by nlinarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have h6 : s ^ 2 ≤ 4 * (s - 1) ^ 2 := by nlinarith
  have h7 : j * (s - 1) ^ 2 * a ≤ x ^ 2 * (4 * (s - 1) ^ 2) := h5.trans (mul_le_mul_of_nonneg_left h6 (sq_nonneg x))
  have h8 : (s - 1) ^ 2 * (a * j) ≤ (s - 1) ^ 2 * (4 * x ^ 2) := by linarith
  exact le_of_mul_le_mul_left h8 (by have : 0 < s - 1 := by linarith
                                     positivity)

/-- the mean over a partner disjoint from the row `P' + k`, summed over the parts `φ l` -/
noncomputable def Gk {ι : Type*} (I : Finset ι) (φ : ι → Finset α → Finset α → ℝ) (Q : ι → Finset (Fin U.card)) (T : ι → Finset (Fin V.card)) (P' : Finset (Fin U.card))
    (S : Finset (Fin V.card)) (k : Fin U.card) (w : Od U) (w' : Od V) : ℝ :=
  ∑ l ∈ I, dis2 U V (Q l).card (T l).card (φ l) (w.im (insert k P')) (w'.im S)

set_option maxHeartbeats 800000 in
theorem bessel_swap {ι : Type*} (I : Finset ι) (φ : ι → Finset α → Finset α → ℝ) (Q : ι → Finset (Fin U.card)) (T : ι → Finset (Fin V.card)) {P' J : Finset (Fin U.card)}
    {S : Finset (Fin V.card)} (dJ : ∀ j ∈ J, j ∉ P') (hJ : J.Nonempty) (hQ : ∀ l ∈ I, ∀ x ∈ Q l, x ∉ P' ∧ x ∉ J) (hT : ∀ l ∈ I, ∀ x ∈ T l, x ∉ S)
    {k₀ l₀ : Fin U.card} (hk : k₀ ∉ P') (hl : l₀ ∉ P') :
    E2 U V (fun w w' => (Gk I φ Q T P' S k₀ w w' - Gk I φ Q T P' S l₀ w w') ^ 2) ≤
      8 * E2 U V (fun w w' => (∑ l ∈ I, φ l (w.im (Q l)) (w'.im (T l))) ^ 2) / J.card := by
  set G := Gk I φ Q T P' S with hG
  set ψ : Od U → Od V → ℝ := fun w w' => ∑ l ∈ I, φ l (w.im (Q l)) (w'.im (T l)) with hψ
  have J0 : (0 : ℝ) < J.card := by exact_mod_cast card_pos.2 hJ
  have ψ0 : 0 ≤ E2 U V fun w w' => ψ w w' ^ 2 := E2_nonneg fun _ _ => sq_nonneg _
  by_cases hkl : k₀ = l₀
  · subst hkl
    have : (fun (w : Od U) (w' : Od V) => (G k₀ w w' - G k₀ w w') ^ 2) = fun _ _ => 0 := by funext w w'; ring
    rw [this, E2_const]; positivity
  set N := P'ᶜ with hN
  have mN : ∀ {x}, x ∈ N ↔ x ∉ P' := by intro x; rw [hN, mem_compl]
  -- the action of the permutations that fix `P'` and `S`
  have act : ∀ (g : Equiv.Perm (Fin U.card)) (g' : Equiv.Perm (Fin V.card)), P'.image g = P' → S.image g' = S → ∀ k w w', G k (g.trans w) (g'.trans w') = G (g k) w w' := by
    intro g g' h1 h2 k w w'
    simp only [hG, Gk]
    rw [im_act, im_act, image_insert, h1, h2]
  have swP : ∀ {x y}, x ∈ N → y ∈ N → P'.image (Equiv.swap x y) = P' := fun hx hy => swap_image (iff_of_false (mN.1 hx) (mN.1 hy))
  have idS : S.image (Equiv.refl (Fin V.card)) = S := by simp
  set F : Fin U.card → Fin U.card → ℝ := fun x y => E2 U V fun w w' => G x w w' * G y w w' with hF
  have Fs : ∀ x y k l, x ∈ N → y ∈ N → F k l = F (Equiv.swap x y k) (Equiv.swap x y l) := by
    intro x y k l hx hy
    simp only [hF]
    rw [← E2_act (Equiv.swap x y) (Equiv.refl _)]
    simp only [act _ _ (swP hx hy) idS]
  have hk' := mN.2 hk
  have hl' := mN.2 hl
  have Fd : ∀ x ∈ N, F x x = F k₀ k₀ := fun x hx => by rw [Fs x k₀ x x hx hk', Equiv.swap_apply_left]
  have Fo : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → F x y = F k₀ l₀ := by
    intro x hx y hy hxy
    rw [Fs x k₀ x y hx hk', Equiv.swap_apply_left]
    set y1 := Equiv.swap x k₀ y
    have h1 : k₀ ≠ y1 := fun h => hxy ((Equiv.swap x k₀).injective (by rw [Equiv.swap_apply_left]; exact h))
    have h2 : y1 ∈ N := by
      simp only [y1, Equiv.swap_apply_def]; split_ifs
      · exact hk'
      · exact hx
      · exact hy
    rw [Fs y1 l₀ k₀ y1 h2 hl', Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hkl]
  set a := F k₀ k₀ - F k₀ l₀ with ha
  have Ff : ∀ x ∈ N, ∀ y ∈ N, F x y = F k₀ l₀ + if x = y then a else 0 := by
    intro x hx y hy
    split_ifs with h
    · subst h; rw [Fd x hx, ha]; ring
    · rw [Fo x hx y hy h, add_zero]
  have goal : E2 U V (fun w w' => (G k₀ w w' - G l₀ w w') ^ 2) = 2 * a := by
    have e : (fun (w : Od U) (w' : Od V) => (G k₀ w w' - G l₀ w w') ^ 2) = fun w w' => (G k₀ w w' * G k₀ w w' + G l₀ w w' * G l₀ w w') - 2 * (G k₀ w w' * G l₀ w w') := by
      funext w w'; ring
    rw [e, E2_sub, E2_add, E2_mul]
    have := Fd l₀ hl'
    simp only [hF] at this ha
    rw [this, ha]; ring
  have a0 : 0 ≤ a := by have := E2_nonneg (U := U) (V := V) (F := fun w w' => (G k₀ w w' - G l₀ w w') ^ 2) fun _ _ => sq_nonneg _; linarith
  -- the test function
  set Δ : Fin U.card → Od U → Od V → ℝ := fun j w w' => ∑ k ∈ N, (G k w w' - G j w w') with hΔ
  have key : ∀ j ∈ J, E2 U V (fun w w' => Δ j w w' * G j w w') = E2 U V fun w w' => Δ j w w' * ψ w w' := by
    intro j hj
    have hj' := dJ j hj
    -- every partner gives the same
    have one : ∀ l ∈ I, ∀ q ∈ powersetCard (Q l).card (insert j P')ᶜ, ∀ t ∈ powersetCard (T l).card Sᶜ,
        E2 U V (fun w w' => Δ j w w' * φ l (w.im q) (w'.im t)) = E2 U V fun w w' => Δ j w w' * φ l (w.im (Q l)) (w'.im (T l)) := by
      intro l hl q hq t ht
      obtain ⟨q1, q2⟩ := mem_powersetCard.1 hq
      obtain ⟨t1, t2⟩ := mem_powersetCard.1 ht
      obtain ⟨g, g1, g2⟩ := exists_move _ (Q l) q rfl (C := (insert j P')ᶜ) (fun x hx => by
        rw [mem_compl, mem_insert]; rintro (rfl | h)
        · exact (hQ l hl x hx).2 hj
        · exact (hQ l hl x hx).1 h) q1 q2.symm
      obtain ⟨g', g1', g2'⟩ := exists_move _ (T l) t rfl (C := Sᶜ) (fun x hx => mem_compl.2 (hT l hl x hx)) t1 t2.symm
      have hP : P'.image g = P' := by
        have : ∀ x ∈ P', g x = x := fun x hx => g2 x (by rw [mem_compl, not_not]; exact mem_insert_of_mem hx)
        rw [image_congr (g := id) fun x hx => this x hx, image_id]
      have hS : S.image g' = S := by
        rw [image_congr (g := id) fun x hx => g2' x (by rw [mem_compl, not_not]; exact hx), image_id]
      have gj : g j = j := g2 j (by rw [mem_compl, not_not]; exact mem_insert_self _ _)
      rw [← E2_act g g' fun w w' => Δ j w w' * φ l (w.im (Q l)) (w'.im (T l))]
      congr 1; funext w w'
      rw [im_act, im_act, g1, g1']
      congr 1
      simp only [hΔ, act g g' hP hS, gj]
      have gN : ∀ x, x ∈ N ↔ g x ∈ N := by
        intro x
        rw [mN, mN, not_iff_not]
        constructor
        · intro h; rw [← hP]; exact mem_image_of_mem _ h
        · intro h; rw [← hP] at h; obtain ⟨y, hy, e⟩ := mem_image.1 h; rwa [← g.injective e]
      exact (sum_equiv g gN fun x _ => rfl).symm
    have c1 : ((insert j P')ᶜ ).card ≥ 0 := Nat.zero_le _
    have eG : ∀ w w', Δ j w w' * G j w w' = ∑ l ∈ I, 𝔼 q ∈ powersetCard (Q l).card (insert j P')ᶜ, 𝔼 t ∈ powersetCard (T l).card Sᶜ, Δ j w w' * φ l (w.im q) (w'.im t) := by
      intro w w'
      rw [hG]; unfold Gk; rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [dis2_im, mul_expect]
      exact expect_congr rfl fun q _ => mul_expect _ _ _
    simp only [eG, hψ, mul_sum]
    rw [E2_sum, E2_sum]
    refine sum_congr rfl fun l hl => ?_
    have n1 : (powersetCard (Q l).card (insert j P')ᶜ).Nonempty := ⟨Q l, mem_powersetCard.2 ⟨fun x hx => by
        rw [mem_compl, mem_insert]; rintro (rfl | h)
        · exact (hQ l hl x hx).2 hj
        · exact (hQ l hl x hx).1 h, rfl⟩⟩
    have n2 : (powersetCard (T l).card Sᶜ).Nonempty := ⟨T l, mem_powersetCard.2 ⟨fun x hx => mem_compl.2 (hT l hl x hx), rfl⟩⟩
    have pull : E2 U V (fun w w' => 𝔼 q ∈ powersetCard (Q l).card (insert j P')ᶜ, 𝔼 t ∈ powersetCard (T l).card Sᶜ, Δ j w w' * φ l (w.im q) (w'.im t)) =
        𝔼 q ∈ powersetCard (Q l).card (insert j P')ᶜ, 𝔼 t ∈ powersetCard (T l).card Sᶜ, E2 U V fun w w' => Δ j w w' * φ l (w.im q) (w'.im t) := by
      unfold E2
      rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
      refine expect_congr rfl fun q _ => ?_
      rw [expect_congr rfl fun w _ => expect_comm _ _ _, expect_comm]
    rw [pull, expect_congr rfl fun q hq => expect_congr rfl fun t ht => one l hl q hq t ht, expect_congr rfl fun q _ => expect_const n2 _, expect_const n1]
  set s : ℝ := (N.card : ℝ) with hs
  have s2 : 2 ≤ s := by
    have : ({k₀, l₀} : Finset _) ⊆ N := by intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    have := card_le_card this
    rw [card_pair hkl] at this
    rw [hs]; exact_mod_cast this
  have JN : J ⊆ N := fun j hj => mN.2 (dJ j hj)
  have left : ∀ j ∈ J, E2 U V (fun w w' => Δ j w w' * G j w w') = -((s - 1) * a) := by
    intro j hj
    have e : ∀ w w', Δ j w w' * G j w w' = ∑ k ∈ N, (G k w w' * G j w w' - G j w w' * G j w w') := fun w w' => by
      simp only [hΔ]; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [E2_sum]
    have : ∀ k ∈ N, E2 U V (fun w w' => G k w w' * G j w w' - G j w w' * G j w w') = (if k = j then a else 0) - a := by
      intro k hk
      have h1 := Ff k hk j (JN hj)
      have h2 := Ff j (JN hj) j (JN hj)
      rw [if_pos rfl] at h2
      rw [E2_sub]; simp only [hF] at h1 h2; rw [h1, h2]; ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq' N j, if_pos (JN hj), sum_const, nsmul_eq_mul]; ring
  set D : Od U → Od V → ℝ := fun w w' => ∑ j ∈ J, Δ j w w' with hD
  set c : Fin U.card → ℝ := fun k => J.card - if k ∈ J then s else 0 with hc
  have D2 : ∀ w w', D w w' = ∑ k ∈ N, c k * G k w w' := by
    intro w w'
    simp only [hD, hΔ, hc]
    rw [sum_congr rfl fun j _ => sum_sub_distrib _ _, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, sub_mul]
    rw [sum_sub_distrib, mul_sum]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 JN]
  have c0 : ∑ k ∈ N, c k = 0 := by
    simp only [hc]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 JN, sum_const, nsmul_eq_mul]; ring
  have c2 : ∑ k ∈ N, c k ^ 2 ≤ J.card * s ^ 2 := by
    have : ∀ k, c k ^ 2 = (J.card : ℝ) ^ 2 + if k ∈ J then s ^ 2 - 2 * J.card * s else 0 := by intro k; simp only [hc]; split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 JN, sum_const, nsmul_eq_mul]
    have : 0 ≤ s := by linarith
    nlinarith [mul_nonneg (mul_nonneg J0.le J0.le) this]
  have normD : E2 U V (fun w w' => D w w' ^ 2) ≤ a * (J.card * s ^ 2) := by
    have e : ∀ w w', D w w' ^ 2 = ∑ k ∈ N, ∑ l ∈ N, c k * c l * (G k w w' * G l w w') := by
      intro w w'
      rw [sq, D2, sum_mul_sum]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    simp only [e]
    rw [E2_sum]
    have t : ∀ k ∈ N, E2 U V (fun w w' => ∑ l ∈ N, c k * c l * (G k w w' * G l w w')) = c k ^ 2 * a := by
      intro k hk
      rw [E2_sum]
      have : ∀ l ∈ N, E2 U V (fun w w' => c k * c l * (G k w w' * G l w w')) = c k * F k₀ l₀ * c l + if k = l then c k ^ 2 * a else 0 := by
        intro l hl
        have h1 := Ff k hk l hl
        rw [E2_mul]; simp only [hF] at h1; rw [h1]
        split_ifs with h
        · subst h; ring
        · ring
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, c0, sum_ite_eq, if_pos hk]; ring
    rw [sum_congr rfl t, ← sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left c2 a0
  have tot : E2 U V (fun w w' => D w w' * ψ w w') = -(J.card * ((s - 1) * a)) := by
    have : ∀ w w', D w w' * ψ w w' = ∑ j ∈ J, Δ j w w' * ψ w w' := fun w w' => sum_mul _ _ _
    simp only [this]
    rw [E2_sum, sum_congr rfl fun j hj => (key j hj).symm.trans (left j hj), sum_const, nsmul_eq_mul]; ring
  have cs := (abs_le.1 (n2_cs (U := U) (V := V) ψ D)).1
  have cm : (fun (w : Od U) (w' : Od V) => ψ w w' * D w w') = fun w w' => D w w' * ψ w w' := by funext w w'; ring
  rw [cm, tot] at cs
  have fin := two_sided J0 s2 a0 (n2_nonneg ψ) (by linarith) (by rw [n2_sq]; exact normD : n2 U V D ^ 2 ≤ _)
  rw [n2_sq] at fin
  rw [goal]
  calc 2 * a ≤ 2 * (4 * E2 U V (fun w w' => ψ w w' ^ 2) / J.card) := by linarith
    _ = _ := by ring

end Last
