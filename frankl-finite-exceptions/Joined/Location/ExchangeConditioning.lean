module

public import Mathlib.Tactic
public import Joined.LastTools.SlicePair

@[expose] public section

namespace Location

open Finset LastTools

variable {α : Type*} [DecidableEq α]

private theorem trip_mem_fixed_pair {M X : Finset α} {k : ℕ} {x y : α}
    (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    (X, x, y) ∈ trip M k ↔
      ∃ Z ∈ ((M.erase x).erase y).powersetCard (k - 1), X = insert x Z ∧ 0 < k := by
  constructor
  · intro h
    obtain ⟨⟨hM, hcard⟩, hX, _, hyX⟩ := mem_trip.mp h
    have hk : 0 < k := hcard ▸ card_pos.mpr ⟨x, hX⟩
    refine ⟨X.erase x, mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hX, hcard]⟩,
      (insert_erase hX).symm, hk⟩
    intro z hz
    exact mem_erase.mpr ⟨fun e => hyX (e ▸ mem_of_mem_erase hz),
      mem_erase.mpr ⟨(mem_erase.mp hz).1, hM (mem_of_mem_erase hz)⟩⟩
  · rintro ⟨Z, hZ, rfl, hk⟩
    obtain ⟨hZM,hZk⟩ := mem_powersetCard.mp hZ
    have hxZ : x ∉ Z := fun h => (mem_erase.mp (mem_of_mem_erase (hZM h))).1 rfl
    have hyZ : y ∉ Z := fun h => (mem_erase.mp (hZM h)).1 rfl
    exact mem_trip.mpr ⟨⟨insert_subset hx (hZM.trans ((erase_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hxZ, hZk]; omega⟩, mem_insert_self _ _, hy, by simp [hxy.symm, hyZ]⟩

/-- Groups the unnormalized exchange sum by its two exchanged labels.
After conditioning on those labels, the remaining sample is uniform. -/
theorem sum_trip_conditioned (M : Finset α) (k : ℕ) (hk : 0 < k)
    (F : Finset α → α → α → ℝ) :
    ∑ T ∈ trip M k, F T.1 T.2.1 T.2.2 =
      ∑ x ∈ M, ∑ y ∈ M.erase x,
        ∑ Z ∈ ((M.erase x).erase y).powersetCard (k-1), F (insert x Z) x y := by
  classical
  let B := M.biUnion fun x =>
    (M.erase x).biUnion fun y =>
      (((M.erase x).erase y).powersetCard (k-1)).image fun Z => (insert x Z,x,y)
  have hB : B = trip M k := by
    ext ⟨X,x,y⟩
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,Z,hZ,he⟩ := by simpa only [B, mem_biUnion, mem_image] using h
      have ha' : a = x := congrArg (fun T : Finset α × α × α => T.2.1) he
      have hb' : b = y := congrArg (fun T : Finset α × α × α => T.2.2) he
      subst a
      subst b
      exact (trip_mem_fixed_pair ha (mem_of_mem_erase hb) (mem_erase.mp hb).1.symm).2
        ⟨Z,hZ,(congrArg Prod.fst he).symm,hk⟩
    · intro h
      have hm := mem_trip.mp h
      have hx := hm.1.1 hm.2.1
      have hy := hm.2.2.1
      have hxy : x ≠ y := fun e => hm.2.2.2 (e ▸ hm.2.1)
      obtain ⟨Z,hZ,hX,_⟩ := (trip_mem_fixed_pair hx hy hxy).1 h
      simp only [B, mem_biUnion, mem_image]
      exact ⟨x,hx,y,mem_erase.mpr ⟨hxy.symm,hy⟩,Z,hZ,Prod.ext hX.symm rfl⟩
  rw [← hB]
  unfold B
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro x hx
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro y hy
      apply sum_image
      intro Z hZ Z' hZ' he
      have hxZ : x ∉ Z := by
        intro h
        exact (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp hZ).1 h))).1 rfl
      have hxZ' : x ∉ Z' := by
        intro h
        exact (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp hZ').1 h))).1 rfl
      have h := congrArg (fun U : Finset α × α × α => U.1.erase x) he
      simpa only [erase_insert hxZ, erase_insert hxZ'] using h
    · intro y hy z hz he
      rw [Function.onFun, disjoint_left]
      intro T hT hT'
      obtain ⟨Z,_,he₁⟩ := mem_image.mp hT
      obtain ⟨Z',_,he₂⟩ := mem_image.mp hT'
      exact he ((congrArg (fun T : Finset α × α × α => T.2.2) he₁).trans
        (congrArg (fun T : Finset α × α × α => T.2.2) he₂).symm)
  · intro x hx y hy he
    rw [Function.onFun, disjoint_left]
    intro T hT hT'
    obtain ⟨b,_,Z,_,he₁⟩ := by simpa only [mem_biUnion, mem_image] using hT
    obtain ⟨b',_,Z',_,he₂⟩ := by simpa only [mem_biUnion, mem_image] using hT'
    exact he ((congrArg (fun T : Finset α × α × α => T.2.1) he₁).trans
      (congrArg (fun T : Finset α × α × α => T.2.1) he₂).symm)


/-- A uniform signed conditional estimate can be inserted against any
weight that depends only on the exchanged labels. -/
theorem exchange_conditional_error (M : Finset α) (k : ℕ) (hk : 0 < k)
    (f : Finset α → α → α → ℝ) (w : α → α → ℝ) (ε : ℝ)
    (h : ∀ x ∈ M, ∀ y ∈ M.erase x,
      |smean ((M.erase x).erase y) (k-1) (fun Z => f (insert x Z) x y)| ≤ ε) :
    |∑ T ∈ trip M k, w T.2.1 T.2.2 * f T.1 T.2.1 T.2.2| ≤
      ε * ∑ T ∈ trip M k, |w T.2.1 T.2.2| := by
  rw [sum_trip_conditioned M k hk (fun X x y => w x y * f X x y),
    sum_trip_conditioned M k hk (fun _ x y => |w x y|)]
  simp_rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y hy
  let A := (M.erase x).erase y
  let N : ℝ := A.card.choose (k-1)
  have hmean := h x hx y hy
  have hcount : ((A.powersetCard (k-1)).card : ℝ) = N := by rw [card_powersetCard]
  rw [← mul_sum, abs_mul, sum_const, nsmul_eq_mul, hcount]
  by_cases hN : N = 0
  · have hEmpty : A.powersetCard (k-1) = ∅ := card_eq_zero.mp (by exact_mod_cast hcount.trans hN)
    change |w x y| * |∑ Z ∈ A.powersetCard (k-1), f (insert x Z) x y| ≤ _
    simp [hEmpty,hN]
  · have hN₀ : 0 ≤ N := Nat.cast_nonneg _
    rw [smean_eq] at hmean
    change |(∑ Z ∈ A.powersetCard (k-1), f (insert x Z) x y) / N| ≤ ε at hmean
    rw [abs_div, abs_of_nonneg hN₀, div_le_iff₀ (lt_of_le_of_ne hN₀ (Ne.symm hN))] at hmean
    calc
      _ ≤ |w x y| * (ε*N) := mul_le_mul_of_nonneg_left hmean (abs_nonneg _)
      _ = _ := by ring


/-- Exchange-pair regression paired with any statistic of the row.
The test need not be a function of the score being exchanged. -/
theorem slice_exchange_pairing (M : Finset α) (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card)
    (c : α → ℝ) (hc : ∑ x ∈ M, c x = 0) (f : Finset α → ℝ) :
    2 * slam M k * smean M k (fun X => (∑ x ∈ X, c x)*f X) =
      ∑ T ∈ trip M k, tripW M k * ((c T.2.1-c T.2.2) *
        (f T.1-f (insert T.2.2 (T.1.erase T.2.1)))) := by
  let W := tripW M k
  let S (X : Finset α) := ∑ x ∈ X, c x
  have hOne : ∑ T ∈ trip M k, W*((c T.2.1-c T.2.2)*f T.1) =
      slam M k * smean M k (fun X => S X * f X) := by
    rw [sum_trip (fun X x y => W*((c x-c y)*f X)), smean_eq, sum_div, mul_sum]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨hXM,hXk⟩ := mem_powersetCard.mp hX
    have hcomp : ((M \ X).card : ℝ) = (M.card : ℝ)-k := by
      rw [card_sdiff_of_subset hXM, hXk, Nat.cast_sub hk.le]
    have hsum : ∑ y ∈ M \ X, c y = -S X := by
      have h := sum_sdiff (f := c) hXM
      rw [hc] at h
      exact eq_neg_of_add_eq_zero_left h
    have hD : (∑ x ∈ X, ∑ y ∈ M \ X, (c x - c y)) = (M.card : ℝ) * S X := by
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,hsum,hcomp,← mul_sum,hXk,S]
      ring
    calc
      _ = W * f X * (∑ x ∈ X, ∑ y ∈ M \ X, (c x-c y)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by
        have hK : (0 : ℝ) < k := by exact_mod_cast hk₀
        have hDk : (0 : ℝ) < (M.card : ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
        have hC : (0 : ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
        rw [hD,slam]
        unfold W tripW
        field_simp
  have hsym := sum_trip_symm (M := M) (k := k) (fun X Y => W*((S X-S Y)*f Y))
  have hdiff (T : Finset α × α × α) (hT : T ∈ trip M k) :
      S T.1-S (insert T.2.2 (T.1.erase T.2.1)) = c T.2.1-c T.2.2 := by
    have h := mem_trip.mp hT
    dsimp only [S]
    rw [sum_exch h.2.1 h.2.2.2]
    ring
  have hTwo : ∑ T ∈ trip M k, W*((c T.2.1-c T.2.2)*f (insert T.2.2 (T.1.erase T.2.1))) =
      -(∑ T ∈ trip M k, W*((c T.2.1-c T.2.2)*f T.1)) := by
    rw [← sum_neg_distrib]
    calc
      _ = ∑ T ∈ trip M k, W*((S T.1-S (insert T.2.2 (T.1.erase T.2.1)))*
          f (insert T.2.2 (T.1.erase T.2.1))) :=
        sum_congr rfl fun T hT => by rw [hdiff T hT]
      _ = ∑ T ∈ trip M k, W*((S (insert T.2.2 (T.1.erase T.2.1))-S T.1)*f T.1) := hsym
      _ = _ := sum_congr rfl fun T hT => by rw [← neg_sub, hdiff T hT]; ring
  change 2 * slam M k * _ = ∑ T ∈ trip M k, W * _
  simp_rw [mul_sub (c _ - c _), mul_sub W, sum_sub_distrib]
  rw [hTwo, hOne]
  ring


/-- Each of the two exchanged labels is uniformly distributed on the
population. The formula applies to arbitrary signed functions of a label. -/
theorem exchange_label_pair_mean (M : Finset α) (k : ℕ) (hk₀ : 0 < k) (hk : k < M.card)
    (f : α → ℝ) :
    ∑ T ∈ trip M k, tripW M k * (f T.2.1+f T.2.2) = 2/(M.card : ℝ)*(∑ x ∈ M, f x) := by
  have hK : (0:ℝ) < k := by exact_mod_cast hk₀
  have hMK : (k:ℝ) < M.card := by exact_mod_cast hk
  have hN : (0:ℝ) < M.card := hK.trans hMK
  have hC : (0:ℝ) < M.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
  let W := tripW M k
  let F := ∑ x ∈ M, f x
  have hrepr :
      ∑ T ∈ trip M k, W*(f T.2.1+f T.2.2) =
      smean M k (fun X => (1/(k:ℝ)-1/(M.card-k))*(∑ x ∈ X, f x) + F/(M.card-k)) := by
    rw [sum_trip (fun _ x y => W*(f x+f y)), smean_eq, sum_div]
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hX
    have hcount : ((M \ X).card : ℝ) = (M.card : ℝ)-k := by
      rw [card_sdiff_of_subset h₁,h₂,Nat.cast_sub hk.le]
    have hcomp : (∑ y ∈ M \ X, f y) = F-∑ x ∈ X, f x := by
      have h := sum_sdiff (f := f) h₁
      change _ + _ = F at h
      linarith only [h]
    simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,hcount,h₂,hcomp]
    unfold W tripW
    field_simp
    ring
  rw [hrepr,smean_add,smean_mul_left,smean_const hk.le,smean_linear hk.le]
  change _ = 2/(M.card : ℝ)*F
  field_simp
  ring

end Location
