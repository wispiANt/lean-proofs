module

public import FixedProof.Exchange.Model
public import FixedProof.Exchange.Addition
public import Mathlib.Algebra.Group.End

@[expose] public section

/-! Avoiding a prescribed row leaves a partner experiment symmetric under
permutations of the still available outside labels. -/

open Finset
open scoped BigOperators Classical

namespace Exchange

variable {m N : ℕ}

def admissibleOrders (B L : ℕ) (K E : ℤ) (X : Finset (Fin m))
    (Y : Finset (Fin N)) : Finset (Orders m N) :=
  (univ : Finset (Orders m N)).filter fun w =>
    Disjoint X (inside K L w) ∧ Disjoint Y (outside E (-(B : ℤ)) w)

private theorem prefix_left {M : ℕ} (s w : Equiv.Perm (Fin M)) (j : ℤ) :
    orderPrefix (s * w) j = (orderPrefix w j).image s := by
  unfold orderPrefix
  rw [image_image]
  rfl

private theorem outside_left (s : Equiv.Perm (Fin N)) (w : Orders m N) (E j : ℤ) :
    outside E j (((1 : Equiv.Perm (Fin m)), s) * w) = (outside E j w).image s :=
  prefix_left s w.2 (E - j)

private theorem admissible_relabel {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)}
    {Y : Finset (Fin N)} (s : Equiv.Perm ↥Yᶜ) (w : Orders m N) :
    w ∈ admissibleOrders B L K E X Y ↔
      (((1 : Equiv.Perm (Fin m)), Equiv.Perm.ofSubtype s) * w) ∈
        admissibleOrders B L K E X Y := by
  have hy (y : Fin N) : Equiv.Perm.ofSubtype s y ∈ Y ↔ y ∈ Y := by
    simpa only [mem_compl, not_iff_not] using Equiv.Perm.ofSubtype_apply_mem_iff_mem s y
  simp only [admissibleOrders, mem_filter, mem_univ, true_and, outside_left]
  have e : inside K L (((1 : Equiv.Perm (Fin m)), Equiv.Perm.ofSubtype s) * w) = inside K L w := by
    change orderPrefix ((1 : Equiv.Perm (Fin m)) * w.1) (K + L) = _
    rw [one_mul]
    rfl
  rw [e]
  refine and_congr_right fun _ => ?_
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h x hx hi
    obtain ⟨y, hy', rfl⟩ := mem_image.1 hi
    exact h ((hy y).1 hx) hy'
  · intro h y hy' hr
    exact h ((hy y).2 hy') (mem_image_of_mem _ hr)

private theorem expect_subtype_filter {α : Type*} (S : Finset α) (p : α → Prop)
    (f : α → ℝ) :
    (𝔼 x ∈ (univ : Finset ↥S).filter (fun x : ↥S => p (x : α)), f (x : α)) = 𝔼 x ∈ S.filter p, f x := by
  classical
  have e : ((univ : Finset ↥S).filter (fun x : ↥S => p (x : α))).image Subtype.val = S.filter p := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨y, hy, hp, e⟩ => e ▸ ⟨hy, hp⟩,
      fun ⟨hx, hp⟩ => ⟨x, hx, hp, rfl⟩⟩
  rw [← e, expect_image Subtype.val_injective.injOn]

private theorem expect_subtype_univ {α : Type*} (S : Finset α) (f : α → ℝ) :
    (𝔼 x : ↥S, f x) = 𝔼 x ∈ S, f x := by
  classical
  simpa using expect_subtype_filter S (fun _ => True) f

set_option maxHeartbeats 500000 in
/-- Uniformly choosing an outside label to forbid has mean-zero change in
the conditional partner average. The mean square is bounded by the partner
second moment divided by the size of the available pool and the square
of its absence probability. -/
theorem partner_addition {B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hne : (admissibleOrders B L K E X Y).Nonempty)
    (hroom : (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card < (Yᶜ).card)
    (T : Orders m N → ℝ) :
    let P := admissibleOrders B L K E X Y
    let p := ((Yᶜ).card - (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card : ℝ) / (Yᶜ).card
    let delta := fun y : ↥Yᶜ =>
      (𝔼 w ∈ admissibleOrders B L K E X (insert (y : Fin N) Y), T w) - (𝔼 w ∈ P, T w)
    (𝔼 y, delta y) = 0 ∧
    (𝔼 y, delta y ^ 2) ≤ (𝔼 w ∈ P, T w ^ 2) / ((Yᶜ).card * p ^ 2) := by
  classical
  let P := admissibleOrders B L K E X Y
  let R := orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)
  let U : Finset (Fin N) := Yᶜ
  let k : ℝ := (U.card : ℝ) - R.card
  let absent := fun (y : ↥U) (w : ↥P) => decide ((y : Fin N) ∉ outside E (-(B : ℤ)) (w : Orders m N))
  let : Nonempty ↥P := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have Upos : 0 < U.card := lt_of_le_of_lt (Nat.zero_le _) hroom
  let : Nonempty ↥U := ⟨⟨(card_pos.1 Upos).choose, (card_pos.1 Upos).choose_spec⟩⟩
  have kpos : 0 < k := sub_pos.2 (by exact_mod_cast hroom)
  have sym (s : Equiv.Perm ↥U) : ∃ e : Equiv.Perm ↥P,
      ∀ y w, absent (s y) (e w) = absent y w := by
    let π : Equiv.Perm (Orders m N) := Equiv.mulLeft (1, Equiv.Perm.ofSubtype s)
    let e : Equiv.Perm ↥P := π.subtypeEquiv (admissible_relabel s)
    refine ⟨e, fun y w => ?_⟩
    have h : ((s y : ↥U) : Fin N) ∈ outside E (-(B : ℤ)) ((e w : ↥P) : Orders m N) ↔
        (y : Fin N) ∈ outside E (-(B : ℤ)) (w : Orders m N) := by
      change ((s y : ↥U) : Fin N) ∈ outside E (-(B : ℤ)) (π w) ↔ _
      rw [show outside E (-(B : ℤ)) (π w) =
            (outside E (-(B : ℤ)) (w : Orders m N)).image (Equiv.Perm.ofSubtype s)
          from outside_left _ _ _ _]
      rw [mem_image, ← Equiv.Perm.ofSubtype_apply_coe s y]
      constructor
      · rintro ⟨z, hz, heq⟩
        simpa only [(Equiv.Perm.ofSubtype s).injective heq] using hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    simp only [absent, h]
  have cnt (w : ↥P) : ∑ y : ↥U, (if absent y w then (1 : ℝ) else 0) = k := by
    let S := outside E (-(B : ℤ)) (w : Orders m N)
    have hs : S ⊆ U := by
      intro y hy
      exact mem_compl.2 (fun hz => disjoint_left.1 (mem_filter.1 w.property).2.2 hz hy)
    have hc : S.card = R.card := by
      dsimp [S, R, outside, orderPrefix]
      simp only [card_image_of_injective _ (Equiv.injective _), sub_neg_eq_add, image_id]
    have e : (∑ y : ↥U, (if absent y w then (1 : ℝ) else 0)) =
        ∑ y ∈ U, (if y ∉ S then (1 : ℝ) else 0) := by
      simp only [absent, decide_eq_true_eq]
      exact sum_attach U (fun y => if y ∉ S then (1 : ℝ) else 0)
    rw [e, ← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul, mul_one,
      card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs), hc]
  have h := addition_from_symmetry absent (fun w => T w) kpos cnt sym
  have avg_step (y : ↥U) :
      (𝔼 w ∈ (univ : Finset ↥P).filter (fun w => absent y w), T w) =
      𝔼 w ∈ admissibleOrders B L K E X (insert (y : Fin N) Y), T w := by
    let S := (univ : Finset ↥P).filter (fun w => absent y w)
    change (𝔼 w ∈ S, T w) = _
    have e : S.image Subtype.val = admissibleOrders B L K E X (insert (y : Fin N) Y) := by
      ext w
      simp only [S, absent, P, admissibleOrders, mem_image, mem_filter, mem_univ, true_and,
        Subtype.exists, decide_eq_true_eq, disjoint_insert_left]
      constructor
      · rintro ⟨v, hv, ha, rfl⟩
        exact ⟨hv.1, ha.2, hv.2⟩
      · rintro ⟨hx, hy, hY⟩
        exact ⟨w, ⟨hx, hY⟩, ⟨mem_univ _, hy⟩, rfl⟩
    calc
      _ = 𝔼 w ∈ S.image Subtype.val, T w := (expect_image Subtype.val_injective.injOn).symm
      _ = _ := congrArg (fun V => 𝔼 w ∈ V, T w) e
  dsimp only at h
  simp only [avg_step, Last.Sc.EE, expect_subtype_univ, Fintype.card_coe] at h
  have e := expect_subtype_univ P (fun w => T w ^ 2)
  rw [e] at h
  exact h

/-- One outside addition in the field of Lemma 40. The terminal partner
cutoff may be any nested test, including the modified test of §18. -/
theorem partner_addition_field {r B L : ℕ} {K E : ℤ} {X : Finset (Fin m)} {Y : Finset (Fin N)}
    (hne : (admissibleOrders B L K E X Y).Nonempty)
    (hroom : (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card < (Yᶜ).card)
    (f : Test m N) :
    let p := ((Yᶜ).card - (orderPrefix (1 : Equiv.Perm (Fin N)) (E + B)).card : ℝ) / (Yᶜ).card
    let delta := fun y : ↥Yᶜ =>
      partner r B L K E f X (insert (y : Fin N) Y) - partner r B L K E f X Y
    (𝔼 y, delta y) = 0 ∧
    (𝔼 y, delta y ^ 2) ≤
      (𝔼 w ∈ admissibleOrders B L K E X Y, (-((r : ℝ) - 1) * cutoff B L K E f w) ^ 2) /
        ((Yᶜ).card * p ^ 2) := by
  let g := fun w => -((r : ℝ) - 1) * (cutoff B L K E f w : ℝ)
  have e (W : Finset (Fin N)) : (𝔼 w ∈ admissibleOrders B L K E X W, g w) =
      partner r B L K E f X W := by
    dsimp only [g]
    rw [← mul_expect]
    rfl
  simpa only [e] using partner_addition hne hroom g

end Exchange
