module

public import FixedProof.Exchange.InsidePartner
public import FixedProof.Exchange.SliceSwap
public import FixedProof.Exchange.PrefixPartner

@[expose] public section

/-! Local downward moments from the one-label partner identities. -/

open Finset
open scoped BigOperators Classical
open Last.Lev

namespace Exchange
variable {m N : ℕ}

noncomputable def localDir (g : Finset (Fin m) → ℝ) (X : Finset (Fin m)) : ℝ :=
  𝔼 x : Fin m, 𝔼 z : Fin m, (g X - g (X.image (Equiv.swap x z)))

noncomputable def localGam (g : Finset (Fin m) → ℝ) (X : Finset (Fin m)) : ℝ :=
  𝔼 x : Fin m, 𝔼 z : Fin m, (g (X.image (Equiv.swap x z)) - g X) ^ 2

theorem local_dir_eq (g : Finset (Fin m) → ℝ) (X : Finset (Fin m)) :
    localDir g X = (2 * X.card * Xᶜ.card / (m : ℝ) ^ 2) * (g X - exc univ g X) := by
  unfold localDir
  simp_rw [show ∀ (x z : Fin m), g X - g (X.image (Equiv.swap x z)) =
    -(g (X.image (Equiv.swap x z)) - g X) from fun _ _ => by ring, expect_neg_distrib]
  rw [swap_diff_slice, Fintype.card_fin]
  ring

theorem local_gam_eq (g : Finset (Fin m) → ℝ) (X : Finset (Fin m)) :
    localGam g X = (2 * X.card * Xᶜ.card / (m : ℝ) ^ 2) *
      (𝔼 x ∈ X, 𝔼 z ∈ Xᶜ, (g (insert z (X.erase x)) - g X) ^ 2) := by
  have e := swap_diff_slice X (fun Y => (g Y - g X) ^ 2)
  simpa only [localGam, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero, exc_apply,
    ← compl_eq_univ_sdiff, Fintype.card_fin] using e

theorem deletion_local {r B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hX : X.Nonempty) (hU : Xᶜ.Nonempty)
    (hI : (orderPrefix 1 (K + L) : Finset (Fin m)).card < Xᶜ.card)
    (hO : (orderPrefix 1 (E + B) : Finset (Fin N)).card ≤ Yᶜ.card)
    (f : Test m N) :
    let g := fun W => partner r B L K E f W Y
    let a : ℝ := Xᶜ.card / (Xᶜ.card + 1)
    let rate : ℝ := 2 * X.card * Xᶜ.card / (m : ℝ) ^ 2
    rate * (𝔼 x ∈ X, (g (X.erase x) - g X)) = -(a * localDir g X) ∧
      rate * (𝔼 x ∈ X, (g (X.erase x) - g X) ^ 2) ≤ localGam g X := by
  let g := fun W => partner r B L K E f W Y
  let a : ℝ := Xᶜ.card / (Xᶜ.card + 1)
  let rate : ℝ := 2 * X.card * Xᶜ.card / (m : ℝ) ^ 2
  have rate0 : 0 ≤ rate := by dsimp [rate]; positivity
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have a1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_iff₀ (by positivity)]
    simp
  have ident (x : Fin m) (hx : x ∈ X) :
      g (X.erase x) - g X =
        a * (𝔼 z ∈ Xᶜ, (g (insert z (X.erase x)) - g X)) := by
    have c : Xᶜ ⊆ (X.erase x)ᶜ := compl_subset_compl.2 (erase_subset _ _)
    have hi : (orderPrefix 1 (K + L) : Finset (Fin m)).card < ((X.erase x)ᶜ).card :=
      hI.trans_le (card_le_card c)
    have ne := admissible_nonempty hi.le hO
    have e := partner_deletion (r := r) hx hU ne hi f
    change g (X.erase x) - g X =
        a * ((𝔼 z ∈ Xᶜ, g (insert z (X.erase x))) - g X) at e
    simpa only [expect_sub_distrib, expect_const hU] using e
  constructor
  · rw [expect_congr rfl ident, ← mul_expect, local_dir_eq, exc_apply, ← compl_eq_univ_sdiff]
    simp only [expect_sub_distrib, expect_const hX, expect_const hU]
    ring
  · rw [local_gam_eq]
    apply mul_le_mul_of_nonneg_left _ rate0
    apply expect_le_expect
    intro x hx
    let v := fun z => g (insert z (X.erase x)) - g X
    have j := expect_mul_sq_le_sq_mul_sq Xᶜ v (fun _ => (1 : ℝ))
    have j' : (𝔼 z ∈ Xᶜ, v z) ^ 2 ≤ 𝔼 z ∈ Xᶜ, v z ^ 2 := by
      simpa only [mul_one, one_pow, expect_const hU] using j
    rw [ident x hx, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith : a ^ 2 ≤ 1)).trans j'

theorem drift_downward {r B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hX : X.Nonempty) (hU : Xᶜ.Nonempty) (hV : Yᶜ.Nonempty)
    (hI : (orderPrefix 1 (K + L) : Finset (Fin m)).card < Xᶜ.card)
    (hO : (orderPrefix 1 (E + B) : Finset (Fin N)).card < Yᶜ.card)
    (f : Test m N) :
    let F := partner r B L K E f
    let a : ℝ := Xᶜ.card / (Xᶜ.card + 1)
    let rate : ℝ := 2 * X.card * Xᶜ.card / (m : ℝ) ^ 2
    rate * (𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, (F (X.erase x) (insert y Y) - F X Y)) =
      -(a * localDir (fun W => F W Y) X) := by
  intro F a rate
  have avg (W : Finset (Fin m)) (hW : W ⊆ X) :
      (𝔼 y ∈ Yᶜ, F W (insert y Y)) = F W Y := by
    have sizes := hI.le.trans (card_le_card (compl_subset_compl.2 hW))
    have h := (partner_addition_field (r := r) (admissible_nonempty sizes hO.le) hO f).1
    dsimp only at h
    obtain ⟨y, hy⟩ := hV
    have : Nonempty ↥Yᶜ := ⟨⟨y, hy⟩⟩
    rw [expect_sub_distrib, Fintype.expect_const, sub_eq_zero] at h
    exact (expect_subtype_value Yᶜ (fun y => F W (insert y Y))).symm.trans h
  have e (x : Fin m) :
      (𝔼 y ∈ Yᶜ, (F (X.erase x) (insert y Y) - F X Y)) = F (X.erase x) Y - F X Y := by
    rw [expect_sub_distrib, expect_const hV, avg _ (erase_subset _ _)]
  change rate * (𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, (F (X.erase x) (insert y Y) - F X Y)) = _
  simp_rw [e]
  exact (deletion_local hX hU hI hO.le f).1

theorem variance_downward {r B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hX : X.Nonempty) (hU : Xᶜ.Nonempty) (hV : Yᶜ.Nonempty)
    (hI : (orderPrefix 1 (K + L) : Finset (Fin m)).card < Xᶜ.card)
    (hO : (orderPrefix 1 (E + B) : Finset (Fin N)).card < Yᶜ.card)
    (f : Test m N) :
    let F := partner r B L K E f
    let rate : ℝ := 2 * X.card * Xᶜ.card / (m : ℝ) ^ 2
    let A2 := 𝔼 y ∈ Yᶜ, (F X (insert y Y) - F X Y) ^ 2
    let G := 𝔼 y ∈ Yᶜ, localGam (fun W => F W (insert y Y)) X
    rate * (𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, (F (X.erase x) (insert y Y) - F X Y) ^ 2) ≤
      2 * (rate * A2 + G) := by
  intro F rate A2 G
  let af := fun y => F X (insert y Y) - F X Y
  let df := fun y x => F (X.erase x) (insert y Y) - F X (insert y Y)
  have split : (𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, (F (X.erase x) (insert y Y) - F X Y) ^ 2) ≤
      2 * A2 + 2 * (𝔼 y ∈ Yᶜ, 𝔼 x ∈ X, df y x ^ 2) := by
    rw [expect_comm]
    calc
      _ ≤ 𝔼 y ∈ Yᶜ, 𝔼 x ∈ X, (2 * af y ^ 2 + 2 * df y x ^ 2) := by
        refine expect_le_expect fun y _ => expect_le_expect fun x _ => ?_
        dsimp [af, df]
        nlinarith [sq_nonneg (F X (insert y Y) - F X Y -
          (F (X.erase x) (insert y Y) - F X (insert y Y)))]
      _ = _ := by
        simp only [expect_add_distrib, expect_const hX, ← mul_expect, A2, af]
  have r0 : 0 ≤ rate := by dsimp [rate]; positivity
  have e (y : Fin N) (hy : y ∈ Yᶜ) :
      rate * (𝔼 x ∈ X, df y x ^ 2) ≤ localGam (fun W => F W (insert y Y)) X := by
    have cy : (insert y Y)ᶜ = Yᶜ.erase y := by
      ext u
      simp only [mem_compl, mem_insert, not_or, mem_erase]
    have hO' : (orderPrefix 1 (E + B) : Finset (Fin N)).card ≤ (insert y Y)ᶜ.card := by
      rw [cy, card_erase_of_mem hy]
      omega
    exact (deletion_local hX hU hI hO' f).2
  have g := expect_le_expect e
  rw [← mul_expect] at g
  change rate * (𝔼 y ∈ Yᶜ, 𝔼 x ∈ X, df y x ^ 2) ≤ G at g
  nlinarith [mul_le_mul_of_nonneg_left split r0]

end Exchange
