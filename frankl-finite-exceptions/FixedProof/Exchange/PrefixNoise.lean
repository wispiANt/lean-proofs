module

public import FixedProof.Exchange.FieldProjection
public import FixedProof.Exchange.PairNoise

@[expose] public section

/-! Mean energy of an arbitrary partner residual on the terminal rectangle. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {m N : ℕ}

private theorem orderPrefix_mul {M : ℕ} (w u : Equiv.Perm (Fin M)) (a : ℤ) :
    orderPrefix (w * u) a = ((orderPrefix 1 a).image u).image w := by
  rw [orderPrefix_image (w * u), image_perm_mul]

private theorem del_at {M : ℕ} (w : Equiv.Perm (Fin M)) {a : ℤ} (i : Fin M)
    (hi : (i.val : ℤ) = a - 1) :
    (orderPrefix w a).erase (w i) = orderPrefix w (a - 1) := by
  have h0 := orderPrefix_notMem w i
  have h1 := orderPrefix_insert w i
  rw [hi] at h0 h1
  rw [show a - 1 + 1 = a by omega] at h1
  rw [h1, erase_insert h0]

set_option maxHeartbeats 700000 in
theorem prefix_energy_from_deletion (a b : ℤ) (i₀ : Fin m) (hi₀ : (i₀.val : ℤ) = a - 1)
    (F : Finset (Fin m) → Finset (Fin N) → ℝ) :
    EE (swapGam (inLabel m N) (valueAt F a b)) ≤
      4 * EE (fun w : Orders m N => (valueAt F a b w - valueAt F (a - 1) b w) ^ 2) := by
  let P : Finset (Fin m) := orderPrefix 1 a
  let W := valueAt F a b
  let V := fun i (w : Orders m N) => F ((orderPrefix w.1 a).erase (w.1 i)) (orderPrefix w.2 b)
  let E := EE (fun w => (W w - valueAt F (a - 1) b w) ^ 2)
  have E0 : 0 ≤ E := EE_nonneg fun _ => sq_nonneg _
  have inv_order (i : Fin m) (hi : i ∈ P) : EE (fun w => (W w - V i w) ^ 2) = E := by
    let π : Equiv.Perm (Orders m N) := Equiv.mulRight (Equiv.swap i i₀, 1)
    have h₀ : i₀ ∈ P := by
      simpa [P, orderPrefix] using (show (i₀.val : ℤ) < a by omega)
    have eq := EΩ_perm π (fun w => (W w - V i w) ^ 2)
    have hs (w : Orders m N) : (π w).1 = w.1 * Equiv.swap i i₀ ∧ (π w).2 = w.2 := by
      change _ ∧ w.2 * 1 = w.2
      simp [π]
    have ep (w : Orders m N) : orderPrefix (π w).1 a = orderPrefix w.1 a := by
      rw [(hs w).1, orderPrefix_mul, swap_image_same _ (iff_of_true hi h₀), ← orderPrefix_image]
    have ei (w : Orders m N) : (π w).1 i = w.1 i₀ := by rw [(hs w).1]; simp
    have e : (fun w => (W (π w) - V i (π w)) ^ 2) =
        (fun w => (W w - valueAt F (a - 1) b w) ^ 2) := by
      funext w
      simp only [W, V, valueAt, ep, (hs w).2, ei, del_at _ _ hi₀]
    change EE (fun w => (W (π w) - V i (π w)) ^ 2) = _ at eq
    rw [e] at eq
    exact eq.symm
  let step := fun i j (w : Orders m N) =>
    (W (Equiv.mulRight (Equiv.swap i j, 1) w) - W w) ^ 2
  have crossed (i j : Fin m) (hi : i ∈ P) (hj : j ∉ P) : EE (step i j) ≤ 4 * E := by
    let π : Equiv.Perm (Orders m N) := Equiv.mulRight (Equiv.swap i j, 1)
    have hs (w : Orders m N) : (π w).1 = w.1 * Equiv.swap i j ∧ (π w).2 = w.2 := by
      change _ ∧ w.2 * 1 = w.2
      simp [π]
    have same (w : Orders m N) : V i (π w) = V i w := by
      have hX : orderPrefix (π w).1 a = insert (w.1 j) ((orderPrefix w.1 a).erase (w.1 i)) := by
        rw [(hs w).1, orderPrefix_mul, swap_image_cross _ hi hj, image_insert, image_erase w.1.injective,
          ← orderPrefix_image]
      have ei : (π w).1 i = w.1 j := by rw [(hs w).1]; simp
      have hnot : w.1 j ∉ (orderPrefix w.1 a).erase (w.1 i) :=
        fun hh => hj (by simpa only [orderPrefix_image w.1, mem_image,
          EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using (mem_erase.1 hh).2)
      change F ((orderPrefix (π w).1 a).erase ((π w).1 i)) (orderPrefix (π w).2 b) = _
      rw [hX, (hs w).2, ei, erase_insert hnot]
    let f := fun w => (W w - V i w) ^ 2
    have h := EE_mono (f := step i j) (f' := fun w => 2 * (f (π w) + f w)) fun w => by
      change (W (π w) - W w) ^ 2 ≤ 2 * ((W (π w) - V i (π w)) ^ 2 + (W w - V i w) ^ 2)
      rw [same]
      nlinarith [sq_nonneg (W (π w) + W w - 2 * V i w)]
    rw [EE_mul, EE_add] at h
    have ht : EE (fun w => f (π w)) = EE f := EΩ_perm π f
    rw [ht, inv_order i hi] at h
    linarith
  have bound (i j : Fin m) : EE (step i j) ≤ 4 * E := by
    rcases em (i ∈ P) with hi | hi <;> rcases em (j ∈ P) with hj | hj
    · have zero : step i j = fun _ => 0 := by
        funext w
        change (F (orderPrefix (w.1 * Equiv.swap i j) a) (orderPrefix (w.2 * 1) b) - W w)^2 = 0
        rw [mul_one, orderPrefix_mul, swap_image_same _ (iff_of_true hi hj), ← orderPrefix_image]
        simp [W, valueAt]
      rw [zero, EE_const]
      positivity
    · exact crossed i j hi hj
    · simpa only [step, Equiv.swap_comm i j] using crossed j i hj hi
    · have zero : step i j = fun _ => 0 := by
        funext w
        change (F (orderPrefix (w.1 * Equiv.swap i j) a) (orderPrefix (w.2 * 1) b) - W w)^2 = 0
        rw [mul_one, orderPrefix_mul, swap_image_same _ (iff_of_false hi hj), ← orderPrefix_image]
        simp [W, valueAt]
      rw [zero, EE_const]
      positivity
  have e (w : Orders m N) : swapGam (inLabel m N) W w = 𝔼 i, 𝔼 j, step i j w := by
    unfold swapGam
    refine (Fintype.expect_equiv w.1 _ _ ?_).symm
    intro i
    refine Fintype.expect_equiv w.1 _ _ ?_
    intro j
    unfold step
    rw [inLabel_apply]
    change (W (w.1 * Equiv.swap i j, w.2 * 1) - W w)^2 =
      (W (Equiv.swap (w.1 i) (w.1 j) * w.1, w.2) - W w)^2
    rw [Equiv.mul_swap_eq_swap_mul, mul_one]
  change EE (swapGam (inLabel m N) W) ≤ 4 * E
  simp only [e, EE]
  rw [expect_comm]
  have ex (i : Fin m) : (𝔼 w : Orders m N, 𝔼 j : Fin m, step i j w) =
      (𝔼 j : Fin m, 𝔼 w : Orders m N, step i j w) := expect_comm _ _ _
  simp_rw [ex]
  have : Nonempty (Fin m) := ⟨i₀⟩
  exact (expect_le_expect fun i _ => (expect_le_expect fun j _ => bound i j).trans_eq
    (Fintype.expect_const _)).trans_eq (Fintype.expect_const _)

set_option maxHeartbeats 700000 in
theorem terminal_residual_energy {B L : ℕ} {K E : ℤ}
    (ha : 0 < K + (L : ℤ)) (hb : 0 ≤ E + (B : ℤ))
    (ha' : (K + (L : ℤ) : ℝ) ≤ (9 / 20 : ℝ) * m)
    (hB : 2 * (E + (B : ℤ)) < N) (T : Orders m N → ℝ) :
    EE (swapGam (inLabel m N) (valueAt (partnerAverage B L K E T) (K + L) (E + B))) ≤
      (1024 / (m : ℝ)) * EE (fun w => T w ^ 2) := by
  let a := K + (L : ℤ)
  let b := E + (B : ℤ)
  have ha'' : (a : ℝ) ≤ (9 / 20 : ℝ) * m := by simpa only [a, Int.cast_add, Int.cast_natCast] using ha'
  have m0 : 0 < (m : ℝ) := by
    have hv : (0 : ℝ) < a := by exact_mod_cast ha
    linarith
  have hA : 2 * a < m := by exact_mod_cast (show (2 : ℝ) * a < m by linarith)
  let i : Fin m := ⟨(a - 1).toNat, by omega⟩
  have hi : (i.val : ℤ) = a - 1 := Int.toNat_of_nonneg (by omega)
  let j : Fin N := ⟨b.toNat, by omega⟩
  have hj : (j.val : ℤ) = b := Int.toNat_of_nonneg hb
  let F := partnerAverage B L K E T
  let H := prefixH m N (a - 1) b
  let U := fun w => (valueAt F a b w - valueAt F (a - 1) b w) ^ 2
  let P := valueAt (partnerAverage B L K E (fun w => T w ^ 2)) a b
  have est (w : Orders m N) : ce H U w ≤ (256 / (m : ℝ)) * ce H P w := by
    let X := orderPrefix w.1 (a - 1)
    let Y := orderPrefix w.2 b
    let S := admissibleOrders B L K E X Y
    have room := rectangle_room (B := B) (L := L) (K := K) (E := E) w
      (show 0 ≤ a - 1 by omega) hb (show a - 1 ≤ a by omega) le_rfl hA hB
    have ne := admissible_nonempty room.1.le room.2.le
    let q : ℝ := ((Xᶜ.card : ℝ) - (orderPrefix (1 : Equiv.Perm (Fin m)) a).card) / Xᶜ.card
    have swap_ne : (admissibleOrders L B E K Y X).Nonempty := by
      have h₁ : (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card ≤ Yᶜ.card := room.2.le
      have h₂ : (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card ≤ Xᶜ.card := room.1.le
      exact admissible_nonempty h₁ h₂
    have hh := (partner_addition swap_ne room.1 (fun w : Orders N m => T w.swap)).2
    dsimp only at hh
    have xavg (x : Fin m) := expect_admissible_swap (B := B) (L := L) (K := K) (E := E) (insert x X) Y T
    have xbase := expect_admissible_swap (B := B) (L := L) (K := K) (E := E) X Y T
    have xsecond := expect_admissible_swap (B := B) (L := L) (K := K) (E := E) X Y (fun v => T v ^ 2)
    simp only [xavg, xbase, xsecond] at hh
    have hq1 : ((orderPrefix (1 : Equiv.Perm (Fin m)) a).card : ℝ) = a := by
      exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin m)) (by omega : 0 ≤ a) (by omega : a ≤ m)
    have hq2 : (X.card : ℝ) = (a - 1 : ℤ) := by
      exact_mod_cast card_orderPrefix w.1 (by omega : 0 ≤ a - 1) (by omega : a - 1 ≤ m)
    have hq3 : (Xᶜ.card : ℝ) = m - (a : ℝ) + 1 := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub (show X.card ≤ m by simpa using card_le_univ X), hq2]
      push_cast
      ring
    have qbig : 1 / 10 ≤ q := by
      dsimp [q]
      rw [hq1, hq3, le_div_iff₀ (by linarith)]
      linarith
    have hden : (m : ℝ) / 256 ≤ (Xᶜ.card : ℝ) * q ^ 2 := by
      rw [hq3]
      have hm' : (m : ℝ) / 2 ≤ m - (a : ℝ) + 1 := by linarith
      have qs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 10) qbig 2
      exact (show (m : ℝ) / 256 ≤ (m / 2) * (1 / 10 : ℝ) ^ 2 by linarith).trans
        (mul_le_mul hm' qs (sq_nonneg _) (by linarith))
    have e := prefix_next_inside (a - 1) b w i j hi
      (by rw [← hj]; exact orderPrefix_notMem _ _)
      (fun U V => (F U V - F X Y) ^ 2)
    have f₀ (s : H) : valueAt F (a - 1) b ((s : PositionGroup m N) • w) = F X Y :=
      prefix_meas (a - 1) b F (s : PositionGroup m N) s.property w
    have e1 : ce H U w = 𝔼 x ∈ Xᶜ, (F (insert x X) Y - F X Y) ^ 2 := by
      change (𝔼 s : H, (valueAt F a b ((s : PositionGroup m N) • w) -
          valueAt F (a - 1) b ((s : PositionGroup m N) • w)) ^ 2) = _
      simp only [f₀]
      simpa only [sub_add_cancel, ce, valueAt, X, Y, H] using e
    rw [e1]
    have hh' : (𝔼 x : ↥Xᶜ, (F (insert (x : Fin m) X) Y - F X Y) ^ 2) ≤
        (𝔼 v ∈ S, T v ^ 2) / ((Xᶜ.card : ℝ) * q ^ 2) := by
      exact hh
    rw [expect_subtype_value Xᶜ (fun x => (F (insert x X) Y - F X Y) ^ 2)] at hh'
    have ec : (𝔼 v ∈ S, T v ^ 2) = ce H P w :=
      congrFun (terminal_projection (B := B) (L := L) (K := K) (E := E)
        (show 0 ≤ a - 1 by omega) hb (show a - 1 ≤ a by omega) le_rfl hA hB _) w |>.symm
    exact hh'.trans ((div_le_div_of_nonneg_left
      (expect_nonneg fun _ _ => sq_nonneg _) (by positivity : 0 < (m : ℝ) / 256) hden).trans_eq
      (by rw [ec]; ring))
  have mp : EE P = EE (fun w => T w ^ 2) := by
    have e := terminal_projection (a := 0) (b := 0) le_rfl le_rfl (by omega : 0 ≤ a) hb hA hB
      (fun w => T w ^ 2)
    have zero {M : ℕ} (w : Equiv.Perm (Fin M)) : orderPrefix w 0 = ∅ := by
      apply card_eq_zero.1
      exact_mod_cast card_orderPrefix w (by omega : (0 : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ M)
    change ce (prefixH m N 0 0) P = _ at e
    simp only [zero, partnerAverage, admissibleOrders, disjoint_empty_left, and_self, filter_true] at e
    change ce (prefixH m N 0 0) P = (fun _ => EE (fun w => T w ^ 2)) at e
    rw [← EE_ce (H := prefixH m N 0 0), e, EE_const]
  have q := EE_mono est
  rw [EE_ce, EE_mul, EE_ce, mp] at q
  refine (prefix_energy_from_deletion a b i hi F).trans ?_
  exact (mul_le_mul_of_nonneg_left q (by norm_num : 0 ≤ (4 : ℝ))).trans_eq (by ring)

end Exchange
