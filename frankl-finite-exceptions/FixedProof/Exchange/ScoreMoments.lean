module

public import FixedProof.Exchange.FieldProjection
public import FixedProof.Exchange.PairNoise

@[expose] public section

/-! First and second moments of a centred score sampled without replacement. -/

open Finset
open scoped BigOperators Classical
open Last.Sc Last.Lev

namespace Exchange
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def subScore (c : α → ℝ) (S : Finset α) : ℝ := ∑ x ∈ S, c x

theorem slice_score (c : α → ℝ) (S : Finset α) {k : ℕ} (hk : k ≤ S.card) :
    (𝔼 X ∈ powersetCard k S, subScore c X) = (k / (S.card : ℝ)) * subScore c S := by
  have e (X : Finset α) (hX : X ∈ powersetCard k S) :
      subScore c X = ∑ x ∈ S, (c x * sub {x} X) := by
    unfold subScore
    rw [← sum_subset (mem_powersetCard.1 hX).1 (fun x _ hx => by simp [sub, hx])]
    exact sum_congr rfl fun x hx => by simp [sub, hx]
  rw [expect_congr rfl e, expect_sum_comm, subScore, mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_expect, contain (singleton_subset_iff.2 hx) hk, card_singleton,
    Nat.descFactorial_one, Nat.descFactorial_one, mul_comm]

theorem dis_score (c : α → ℝ) (hc : ∑ x, c x = 0)
    (X : Finset α) {k : ℕ} (hk : k ≤ Xᶜ.card) :
    dis (univ : Finset α) k (subScore c) X = -(k / (Xᶜ.card : ℝ)) * subScore c X := by
  rw [dis_apply, ← compl_eq_univ_sdiff, slice_score c _ hk]
  have sum : subScore c X + subScore c Xᶜ = 0 := by
    unfold subScore
    rwa [← sum_union disjoint_compl_right, union_compl]
  rw [show subScore c Xᶜ = -subScore c X by linarith]
  ring

theorem perm_score {M : ℕ} (P : Finset (Fin M)) (c : Fin M → ℝ)
    (hc : ∑ x, c x = 0) (hM : 1 < M) :
    EE (fun w : Equiv.Perm (Fin M) => (subScore c (P.image w)) ^ 2) =
      ((P.card : ℝ) * (M - P.card) / (M * (M - 1))) * (∑ x, c x ^ 2) := by
  have m0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have m1 : (1 : ℝ) < M := by exact_mod_cast hM
  let Q := ∑ x, c x ^ 2
  have one (i : Fin M) : EE (fun w : Equiv.Perm (Fin M) => c (w i) ^ 2) = Q / M := by
    have e := uniform_label_sum i (fun x => c x ^ 2)
    rw [Fintype.card_fin] at e
    apply (eq_div_iff m0.ne').2
    linarith
  have two (i j : Fin M) (hij : i ≠ j) :
      EE (fun w : Equiv.Perm (Fin M) => c (w i) * c (w j)) = -Q / (M * (M - 1)) := by
    have e := uniform_pair_sum hij (fun x y => if x = y then 0 else c x * c y) (by simp)
    simp only [Fintype.card_fin, show ∀ s : Equiv.Perm (Fin M), s i ≠ s j from fun s => s.injective.ne hij, ite_false] at e
    have S (x : Fin M) : (∑ y, if x = y then 0 else c x * c y) = -(c x ^ 2) := by
      have tf (y : Fin M) : (if x = y then 0 else c x * c y) =
          c x * c y - if y = x then c x ^ 2 else 0 := by
        by_cases h : y = x
        · subst y; simp [pow_two]
        · simp [h, show x ≠ y from fun e => h e.symm]
      simp only [tf, sum_sub_distrib, ← mul_sum, hc, mul_zero, sum_ite_eq', mem_univ, ite_true, zero_sub]
    simp_rw [S, sum_neg_distrib] at e
    apply (eq_div_iff (by positivity : (M : ℝ) * (M - 1) ≠ 0)).2
    rw [mul_comm]
    exact e
  have first (w : Equiv.Perm (Fin M)) : subScore c (P.image w) = ∑ i ∈ P, c (w i) :=
    sum_image w.injective.injOn
  simp_rw [first, pow_two, sum_mul, mul_sum, EE_sum]
  have take i (hi : i ∈ P) :
      ∑ j ∈ P, EE (fun w : Equiv.Perm (Fin M) => c (w i) * c (w j)) =
        Q / M + ((P.card : ℝ) - 1) * (-Q / (M * (M - 1))) := by
    rw [← sum_erase_add P _ hi, show (fun w : Equiv.Perm (Fin M) => c (w i) * c (w i)) =
      (fun w => c (w i)^2) from funext fun _ => (pow_two _).symm, one, add_comm]
    have hcard : (((P.erase i).card : ℕ) : ℝ) = P.card - 1 := by
      rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.2 ⟨i, hi⟩)]
      norm_num
    simp_rw [sum_congr rfl (fun j hj => two i j (mem_erase.1 hj).1.symm), sum_const, nsmul_eq_mul, hcard]
  rw [sum_congr rfl take, sum_const, nsmul_eq_mul]
  rw [← mul_sum]
  simp_rw [← pow_two]
  change (P.card : ℝ) * _ = _ * Q
  field_simp
  ring

theorem partner_central_score {m N B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hX : (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card ≤ Xᶜ.card)
    (hY : (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card ≤ Yᶜ.card)
    (c : Fin m → ℝ) (d : Fin N → ℝ) (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0) :
    let q := (orderPrefix (1 : Equiv.Perm (Fin m)) K).card
    let t := (orderPrefix (1 : Equiv.Perm (Fin N)) E).card
    partnerAverage B L K E (fun w => score c d (inside K 0 w) (outside E 0 w)) X Y =
      -(q / (Xᶜ.card : ℝ)) * subScore c X - (t / (Yᶜ.card : ℝ)) * subScore d Y := by
  intro q t
  have qle : q ≤ Xᶜ.card := (card_le_card (orderPrefix_mono _ (by omega : K ≤ K + (L : ℤ)))).trans hX
  have tle : t ≤ Yᶜ.card := (card_le_card (orderPrefix_mono _ (by omega : E ≤ E + (B : ℤ)))).trans hY
  have eq := partner_layer (l := 0) (by omega : -(B : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ L) hX hY (score c d)
  simp only [add_zero, sub_zero] at eq
  rw [eq]
  have ny : (powersetCard t (univ \ Y)).Nonempty := by simpa only [powersetCard_nonempty, ← compl_eq_univ_sdiff] using tle
  have nx : (powersetCard q (univ \ X)).Nonempty := by simpa only [powersetCard_nonempty, ← compl_eq_univ_sdiff] using qle
  change (𝔼 U ∈ powersetCard q (univ \ X), 𝔼 V ∈ powersetCard t (univ \ Y),
    (subScore c U + subScore d V)) = _
  simp only [expect_add_distrib, expect_const ny, expect_const nx]
  change dis univ q (subScore c) X + dis univ t (subScore d) Y = _
  rw [dis_score c hc X qle, dis_score d hd Y tle]
  ring

end Exchange
