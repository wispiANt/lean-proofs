module

public import FixedProof.Exchange.PartnerLayer
public import FixedProof.Exchange.SliceSwap
public import FixedProof.Exchange.EnergySum

@[expose] public section

/-! Terminal disjoint averages have small transposition differences in L². -/

open Finset
open scoped BigOperators Classical
open Last.Sc Last.Lev

namespace Exchange

noncomputable def inLabel (m N : ℕ) : Equiv.Perm (Fin m) →* Equiv.Perm (Orders m N) :=
  (mulLeftHom (Orders m N)).comp (MonoidHom.inl _ _)

theorem inLabel_inj (m N : ℕ) : Function.Injective (inLabel m N) :=
  mulLeftHom_inj.comp fun _ _ h => congrArg Prod.fst h

theorem inLabel_apply {m N : ℕ} (s : Equiv.Perm (Fin m)) (w : Orders m N) :
    inLabel m N s w = (s * w.1, w.2) := by
  change (s * w.1, 1 * w.2) = _
  rw [one_mul]

private theorem expect_slice {α : Type*} [Fintype α] [DecidableEq α] (P : Finset α)
    (f : Finset α → ℝ) :
    (𝔼 w : Equiv.Perm α, f (P.image w)) = 𝔼 X ∈ powersetCard P.card (univ : Finset α), f X := by
  simpa [avoidOrders, Last.Lev.dis_apply] using
    expect_avoidOrders ∅ P P (le_refl _) (by simpa using card_le_univ P) f

theorem expect_prefix_slice {M : ℕ} (a : ℤ) (f : Finset (Fin M) → ℝ) :
    (𝔼 w : Equiv.Perm (Fin M), f (orderPrefix w a)) =
      𝔼 X ∈ powersetCard (orderPrefix 1 a : Finset (Fin M)).card univ, f X := by
  change (𝔼 w, f (orderPrefix w a)) = _
  let P := orderPrefix (1 : Equiv.Perm (Fin M)) a
  calc
    _ = 𝔼 w : Equiv.Perm (Fin M), f (P.image w) :=
      expect_congr rfl fun w _ => congrArg f (orderPrefix_image w a)
    _ = _ := expect_slice P f

theorem expect_prefix_pair {m N : ℕ} (a b : ℤ)
    (f : Finset (Fin m) → Finset (Fin N) → ℝ) :
    EE (fun w : Orders m N => f (orderPrefix w.1 a) (orderPrefix w.2 b)) =
      𝔼 X ∈ powersetCard (orderPrefix 1 a : Finset (Fin m)).card univ,
        𝔼 Y ∈ powersetCard (orderPrefix 1 b : Finset (Fin N)).card univ, f X Y := by
  unfold EE
  rw [← univ_product_univ, expect_product]
  calc
    _ = 𝔼 u : Equiv.Perm (Fin m), 𝔼 Y ∈ powersetCard
        (orderPrefix 1 b : Finset (Fin N)).card univ, f (orderPrefix u a) Y :=
      expect_congr rfl fun u _ => expect_prefix_slice b (f (orderPrefix u a))
    _ = _ := expect_prefix_slice (M := m) a (fun X => 𝔼 Y ∈ powersetCard (orderPrefix 1 b : Finset (Fin N)).card univ, f X Y)

theorem ms_dis_le {α : Type*} [Fintype α] [DecidableEq α] {I : Finset α} {A B : ℕ}
    (hAB : A + B ≤ I.card) (g : Finset α → ℝ) :
    ms I A (dis I B g) ≤ ms I B g := by
  have jensen (X : Finset α) (hX : X ∈ powersetCard A I) :
      (dis I B g X) ^ 2 ≤ 𝔼 Y ∈ powersetCard B (I \ X), g Y ^ 2 := by
    have ne : (powersetCard B (I \ X)).Nonempty := by
      rw [powersetCard_nonempty, card_sdiff_of_subset (mem_powersetCard.1 hX).1,
        (mem_powersetCard.1 hX).2]
      omega
    have h := expect_mul_sq_le_sq_mul_sq (powersetCard B (I \ X)) g (fun _ => (1 : ℝ))
    simpa only [mul_one, one_pow, expect_const ne, dis_apply] using h
  obtain ⟨P, _, hP⟩ := exists_subset_card_eq (s := (univ : Finset (Fin I.card))) (n := A) (by simpa using (show A ≤ I.card by omega))
  have hremain : B ≤ (Pᶜ).card := by
    rw [card_compl, Fintype.card_fin, hP]
    omega
  obtain ⟨Q, hQ, hqc⟩ := exists_subset_card_eq hremain
  have hd : Disjoint P Q := disjoint_left.2 fun x hx h => (mem_compl.1 (hQ h)) hx
  have e := Last.expect_dis hd (fun _ Y => g Y ^ 2)
  rw [Last.expect_im Q (fun Y => g Y ^ 2), hP, hqc] at e
  exact (expect_le_expect jensen).trans_eq e.symm

set_option maxHeartbeats 450000 in
theorem terminal_layer_l2 {m N B L : ℕ} {K E l : ℤ} {p : ℝ}
    (hp : 0 < p) (hl : -(B : ℤ) ≤ l) (hl' : l ≤ L)
    (f : Finset (Fin m) → Finset (Fin N) → ℝ)
    (hM : 0 < m) :
    let a := (orderPrefix (1 : Equiv.Perm (Fin m)) (K + L)).card
    let b := (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card
    let q := (orderPrefix (1 : Equiv.Perm (Fin m)) (K + l)).card
    let t := (orderPrefix (1 : Equiv.Perm (Fin N)) (E - l)).card
    p * m ≤ a → p * m ≤ q →
    (a : ℝ) + q + p * m ≤ m → 2 * a ≤ m → 2 * b ≤ N →
    let F := fun w : Orders m N => partnerAverage B L K E
      (fun v => f (inside K l v) (outside E l v)) (inside K L w) (outside E (-(B : ℤ)) w)
    EE (fun w => swapDir (inLabel m N) F w ^ 2) ≤
      (2 / (p ^ 4 * m)) ^ 2 * EE (fun w => f (inside K l w) (outside E l w) ^ 2) := by
  intro a b q t hA hQ hm hroom₁ hroom₂ F
  let g := fun Y X => dis (univ : Finset (Fin N)) t (f X) Y
  have H (w : Orders m N) : F w =
      dis (univ : Finset (Fin m)) q (g (outside E (-(B : ℤ)) w)) (inside K L w) := by
    have e₁ : (inside K L w).card = a := by
      rw [inside, orderPrefix_image, card_image_of_injective _ w.1.injective]
    have e₂ : (outside E (-(B : ℤ)) w).card = b := by
      rw [outside, orderPrefix_image, card_image_of_injective _ w.2.injective, sub_neg_eq_add]
    have hx : a ≤ (inside K L w)ᶜ.card := by
      rw [card_compl, Fintype.card_fin, e₁]
      omega
    have hy : b ≤ (outside E (-(B : ℤ)) w)ᶜ.card := by
      rw [card_compl, Fintype.card_fin, e₂]
      omega
    exact partner_layer hl hl' hx hy f
  have qpos : 0 < q := by
    have mr : (0 : ℝ) < m := by exact_mod_cast hM
    have := (mul_pos hp mr).trans_le hQ
    exact_mod_cast this
  have roomAQ : a + q < m := by
    have mr : (0 : ℝ) < m := by exact_mod_cast hM
    have : (a : ℝ) + q < m := by linarith [mul_pos hp mr]
    exact_mod_cast this
  have roomBT : b + t ≤ N := by
    have hsub : t ≤ b := card_le_card (orderPrefix_mono (1 : Equiv.Perm (Fin N))
      (show E - l ≤ E + B by omega))
    omega
  let k : ℝ := 2 * a * q / (m : ℝ) ^ 2
  let diff := fun Y X => dis (univ : Finset (Fin m)) q (g Y) X -
    one (univ : Finset (Fin m)) q (g Y) X
  have hd (w : Orders m N) :
      swapDir (inLabel m N) F w = k * diff (outside E (-(B : ℤ)) w) (inside K L w) := by
    unfold swapDir
    have ca : (inside K L w).card = a := by
      rw [inside, orderPrefix_image, card_image_of_injective _ w.1.injective]
    have e (s : Equiv.Perm (Fin m)) : F (inLabel m N s w) =
        dis (univ : Finset (Fin m)) q (g (outside E (-(B : ℤ)) w)) ((inside K L w).image s) := by
      rw [H, inLabel_apply]
      change dis (univ : Finset (Fin m)) q (g (outside E (-(B : ℤ)) w))
        (orderPrefix (s * w.1) (K + L)) = _
      rw [show inside K L w = orderPrefix w.1 (K + L) from rfl,
        orderPrefix_image (s * w.1), orderPrefix_image w.1, image_perm_mul]
    have d := terminal_slice_dir (X := inside K L w) ca qpos
      (by simpa only [Fintype.card_fin] using roomAQ) (g (outside E (-(B : ℤ)) w))
    have ee : (𝔼 x : Fin m, 𝔼 y : Fin m,
        (dis (univ : Finset (Fin m)) q (g (outside E (-(B : ℤ)) w)) (inside K L w) -
          dis (univ : Finset (Fin m)) q (g (outside E (-(B : ℤ)) w))
            ((inside K L w).image (Equiv.swap x y)))) =
          k * diff (outside E (-(B : ℤ)) w) (inside K L w) := by
      simpa only [Fintype.card_fin, k, diff] using d
    refine Eq.trans ?_ ee
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by rw [H w, e] <;> rfl
  have k0 : 0 ≤ k := by positivity
  have km : k ≤ 2 := by
    have ma : (a : ℝ) ≤ m := by exact_mod_cast (show a ≤ m by omega)
    have mq : (q : ℝ) ≤ m := by exact_mod_cast (show q ≤ m by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hM
    rw [show k = 2 * a * q / (m : ℝ)^2 from rfl, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul ma mq (by positivity : (0 : ℝ) ≤ q) hm0.le]
  have side (Y : Finset (Fin N)) :
      ms (univ : Finset (Fin m)) a (diff Y) ≤
        (1 / (p ^ 4 * m)) ^ 2 * ms (univ : Finset (Fin m)) q (g Y) := by
    have th := one_sub_dis (I := (univ : Finset (Fin m))) (A := a) (B := q) hp
      (by simpa only [card_univ, Fintype.card_fin] using hA)
      (by simpa only [card_univ, Fintype.card_fin] using hQ)
      (by simpa only [card_univ, Fintype.card_fin] using hM)
      (by simpa only [card_univ, Fintype.card_fin] using hm) (g Y)
    simp only [card_univ, Fintype.card_fin] at th
    have eqms : ms (univ : Finset (Fin m)) a (diff Y) =
        ms (univ : Finset (Fin m)) a
          (fun X => one univ q (g Y) X - dis univ q (g Y) X) := by
      unfold ms
      exact expect_congr rfl fun _ _ => by dsimp [diff]; ring
    exact eqms.trans_le th
  have e₁ : EE (fun w => diff (outside E (-(B : ℤ)) w) (inside K L w) ^ 2) =
      𝔼 Y ∈ powersetCard b (univ : Finset (Fin N)), ms (univ : Finset (Fin m)) a (diff Y) := by
    have law := expect_prefix_pair (K + L) (E + B) (fun X Y => diff Y X ^ 2)
    rw [expect_comm (powersetCard a (univ : Finset (Fin m)))] at law
    simpa only [outside, inside, sub_neg_eq_add, ms] using law
  have e₂ : (𝔼 Y ∈ powersetCard b (univ : Finset (Fin N)), ms (univ : Finset (Fin m)) q (g Y)) ≤
      EE (fun w => f (inside K l w) (outside E l w) ^ 2) := by
    change _ ≤ EE (fun w : Orders m N => f (orderPrefix w.1 (K + l)) (orderPrefix w.2 (E - l)) ^ 2)
    rw [expect_prefix_pair (K + l) (E - l) (fun X Y => f X Y ^ 2)]
    calc
      _ = 𝔼 X ∈ powersetCard q (univ : Finset (Fin m)), ms (univ : Finset (Fin N)) b
          (dis (univ : Finset (Fin N)) t (f X)) := expect_comm _ _ _
      _ ≤ _ := expect_le_expect fun X _ =>
        ms_dis_le (I := (univ : Finset (Fin N))) (by simpa only [card_univ, Fintype.card_fin] using roomBT) (f X)
  have bound : (𝔼 Y ∈ powersetCard b (univ : Finset (Fin N)), ms (univ : Finset (Fin m)) a (diff Y)) ≤
      (1 / (p ^ 4 * m)) ^ 2 * EE (fun w => f (inside K l w) (outside E l w) ^ 2) := by
    refine (expect_le_expect (s := powersetCard b (univ : Finset (Fin N))) (fun Y _ => side Y)).trans ?_
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left e₂ (sq_nonneg _)
  simp_rw [hd, mul_pow]
  rw [EE_mul, e₁]
  have e0 : 0 ≤ EE (fun w => f (inside K l w) (outside E l w) ^ 2) := EE_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ k ^ 2 * ((1 / (p ^ 4 * m)) ^ 2 *
        EE (fun w => f (inside K l w) (outside E l w) ^ 2)) :=
      mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ ≤ _ := by
      rw [show 2 / (p ^ 4 * m) = 2 * (1 / (p ^ 4 * m)) by ring, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k0 km 2) (by positivity)

end Exchange
