module

public import Joined.InteriorEnergy

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

variable {α : Type*} [DecidableEq α]

private def hit (i : α) (X : Finset α) : ℝ := if i ∈ X then 1 else 0

/-- The contribution from a chosen set of coefficients to the restricted
square of a linear score. This is the heavy-coordinate estimate in §2.10(1). -/
theorem interior_restricted_heavy {I : Finset α} {k : ℕ} (hk : 0 < k)
    (hkI : k < I.card) {D : Finset (Finset α)} (hD : D ⊆ I.powersetCard k)
    {H : Finset α} (hH : H ⊆ I) (c : α → ℝ) :
    let δ := smean I k (interiorFamilyIndicator D)
    let p := (k : ℝ) / I.card
    smean I k (fun X => interiorFamilyIndicator (sliceInterior I k 1 D) X *
      (∑ i ∈ X ∩ H, c i)^2) ≤ (δ + p * H.card) * (p * ∑ i ∈ H, c i^2) := by
  classical
  let p : ℝ := (k : ℝ) / I.card
  let q := interiorFamilyIndicator (sliceInterior I k 1 D)
  let δ := smean I k (interiorFamilyIndicator D)
  have hM : (1 : ℝ) < I.card := by exact_mod_cast (by omega : 1 < I.card)
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hp : 0 < p := div_pos hK (by linarith)
  have hq (X : Finset α) : q X ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : X ∈ sliceInterior I k 1 D <;> simp [q, interiorFamilyIndicator, h]
  have hlink (i : α) (hi : i ∈ H) :
      smean I k (fun X => q X * hit i X) ≤ p * δ := by
    have hs := interior_selected_mean_le hk hkI.le hD (Subset.rfl) (hH hi)
    unfold selectedMean at hs
    have h := (div_le_iff₀ hp).mp hs
    rw [mul_comm p]
    refine (smean_congr (g := fun X => if i ∈ X then q X else 0) (fun X _ _ => ?_)).le.trans h
    by_cases hiX : i ∈ X <;> simp [hit, hiX]
  have hpair (i j : α) (hi : i ∈ H) (hj : j ∈ H) :
      smean I k (fun X => q X * (hit i X * hit j X)) ≤
        p^2 + if i = j then p*δ else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      refine (smean_congr (g := fun X => q X * hit i X) (fun X _ _ => ?_)).le.trans
        ((hlink i hi).trans (le_add_of_nonneg_left (sq_nonneg _)))
      by_cases hiX : i ∈ X <;> simp [hit, hiX]
    · rw [ite_eq_right (by exact hij), add_zero]
      calc
        _ ≤ smean I k (fun X => hit i X * hit j X) := by
          refine smean_mono fun X _ _ => mul_le_of_le_one_left ?_ (hq X).2
          by_cases hiX : i ∈ X <;> by_cases hjX : j ∈ X <;> simp [hit,hiX,hjX]
        _ = (k : ℝ) * (k-1) / (I.card * (I.card-1)) :=
          smean_mem_mem hkI.le (hH hi) (hH hj) hij
        _ ≤ p^2 := by
          have hratio : ((k : ℝ)-1) / (I.card-1) ≤ p := by
            unfold p
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            have hkR : (k : ℝ) ≤ I.card := by exact_mod_cast hkI.le
            nlinarith
          rw [← div_mul_div_comm, sq]
          exact mul_le_mul_of_nonneg_left hratio hp.le
  have hpoint (X : Finset α) : (∑ i ∈ X ∩ H, c i)^2 ≤
      (∑ j ∈ H, hit j X) * ∑ i ∈ H, hit i X * c i^2 := by
    have hs : (∑ i ∈ X ∩ H, c i) = ∑ i ∈ H, hit i X * c i := by
      simp only [hit, ite_mul, one_mul, zero_mul, sum_ite_mem, inter_comm]
    rw [hs]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul H ?_ ?_ ?_
    · intro j _
      by_cases h : j ∈ X <;> simp [hit,h]
    · intro i _
      by_cases h : i ∈ X <;> simp [hit,h,sq_nonneg]
    · intro i _
      by_cases h : i ∈ X <;> simp [hit,h]
  change smean I k (fun X => q X * (∑ i ∈ X ∩ H, c i)^2) ≤ _
  calc
    _ ≤ smean I k (fun X => q X * ((∑ j ∈ H, hit j X) * ∑ i ∈ H, hit i X * c i^2)) :=
      smean_mono fun X _ _ => mul_le_mul_of_nonneg_left (hpoint X) (hq X).1
    _ = ∑ i ∈ H, ∑ j ∈ H, c i^2 * smean I k (fun X => q X * (hit i X * hit j X)) := by
      have he (X : Finset α) : q X * ((∑ j ∈ H, hit j X) * ∑ i ∈ H, hit i X * c i^2) =
          ∑ i ∈ H, ∑ j ∈ H, c i^2 * (q X * (hit i X * hit j X)) := by
        rw [mul_comm (∑ j ∈ H, hit j X), sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      simp_rw [he, smean_sum, smean_mul_left]
    _ ≤ ∑ i ∈ H, ∑ j ∈ H, c i^2 * (p^2 + if i = j then p*δ else 0) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hpair i j hi hj) (sq_nonneg _)
    _ = _ := by
      have hj (i : α) (hi : i ∈ H) : (∑ j ∈ H, (p^2 + if i = j then p*δ else 0)) =
          (H.card : ℝ) * p^2 + p*δ := by
        simp [sum_add_distrib, hi]
      simp_rw [← mul_sum]
      rw [sum_congr rfl (fun i hi => by rw [hj i hi])]
      rw [← sum_mul]
      ring

private theorem interior_indicator_le {I : Finset α} {k : ℕ} (D : Finset (Finset α))
    (X : Finset α) :
    interiorFamilyIndicator (sliceInterior I k 1 D) X ≤ interiorFamilyIndicator D X := by
  classical
  by_cases hX : X ∈ sliceInterior I k 1 D
  · obtain ⟨hx, hh⟩ := mem_filter.mp hX
    have hDX := hh X hx (by simp)
    simp [interiorFamilyIndicator,hX,hDX]
  · by_cases hDX : X ∈ D <;> simp [interiorFamilyIndicator,hX,hDX]

/-- Control of the light-coordinate square on an exchange interior, with a
positive cutoff left explicit. -/
theorem interior_restricted_light {I : Finset α} {k : ℕ} (hk : 0 < k)
    (hkI : k ≤ I.card) (D : Finset (Finset α)) (c : α → ℝ)
    (hc : ∑ i ∈ I, c i = 0) (hV : (k : ℝ) / I.card * ∑ i ∈ I, c i^2 ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    let δ := smean I k (interiorFamilyIndicator D)
    let H := I.filter (fun i => T < |c i|)
    smean I k (fun X => interiorFamilyIndicator (sliceInterior I k 1 D) X *
      (∑ i ∈ X \ H, c i)^2) ≤ 2 * Real.sqrt (δ * (4*T^2+3)) + 2 * δ / T^2 := by
  classical
  let δ := smean I k (interiorFamilyIndicator D)
  let q := interiorFamilyIndicator (sliceInterior I k 1 D)
  let p : ℝ := (k : ℝ) / I.card
  let H := I.filter (fun i => T < |c i|)
  let L (i : α) := if i ∈ H then 0 else c i
  let m : ℝ := (∑ i ∈ I, L i) / I.card
  let b (i : α) := L i - m
  let Z (X : Finset α) := ∑ i ∈ X, b i
  let V : ℝ := p * ∑ i ∈ I, b i^2
  have hM : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hp : 0 ≤ p := by unfold p; positivity
  have hδ : 0 ≤ δ := smean_nonneg fun X _ _ => by
    by_cases h : X ∈ D <;> simp [interiorFamilyIndicator, h]
  have hq (X : Finset α) : 0 ≤ q X := by
    by_cases h : X ∈ sliceInterior I k 1 D <;> simp [q,interiorFamilyIndicator,h]
  have hadd : ∑ i ∈ I, L i = (I.card : ℝ) * m := by
    unfold m
    field_simp
  have hL (i : α) (hi : i ∈ I) : |L i| ≤ T := by
    by_cases h : i ∈ H
    · simpa [L,h] using hT.le
    · have hc' : ¬ T < |c i| := fun hh => h (mem_filter.mpr ⟨hi,hh⟩)
      simpa [L,h] using le_of_not_gt hc'
  have hm : |m| ≤ T := by
    unfold m
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
    exact (abs_sum_le_sum_abs _ _).trans (by
      simpa [mul_comm] using sum_le_sum (fun i hi => hL i hi))
  have hb : ∑ i ∈ I, b i = 0 := by
    simp only [b, sum_sub_distrib, sum_const, nsmul_eq_mul, hadd, sub_self]
  have hB (i : α) (hi : i ∈ I) : |b i| ≤ 2*T := by
    calc
      _ ≤ |L i| + |m| := abs_sub _ _
      _ ≤ _ := by linarith [hL i hi]
  have hV' : V ≤ 1 := by
    have he (i : α) : b i^2 = L i^2 - 2*m*L i + m^2 := by unfold b; ring
    have hs : ∑ i ∈ I, b i^2 ≤ ∑ i ∈ I, L i^2 := by
      simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
        nsmul_eq_mul, hadd]
      nlinarith only [mul_nonneg hM.le (sq_nonneg m)]
    have hl : ∑ i ∈ I, L i^2 ≤ ∑ i ∈ I, c i^2 := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i ∈ H <;> simp [L,h,sq_nonneg]
    exact (mul_le_mul_of_nonneg_left (hs.trans hl) hp).trans hV
  have h4 : smean I k (fun X => Z X ^ 4) ≤ 4*T^2+3 := by
    refine (score_fourth_on_population hkI b hb hB).trans ?_
    change (2*T)^2 * V + 3*V^2 ≤ _
    have hV0 : 0 ≤ V := mul_nonneg hp (sum_nonneg fun i _ => sq_nonneg (b i))
    nlinarith only [mul_le_mul_of_nonneg_left hV' (sq_nonneg (2*T)),
      pow_le_pow_left₀ hV0 hV' 2]
  have hmass : smean I k q ≤ δ :=
    smean_mono fun X _ _ => interior_indicator_le D X
  have hq2 : smean I k (fun X => q X ^ 2) ≤ δ := by
    refine (smean_congr (g := q) (fun X _ _ => ?_)).le.trans hmass
    by_cases h : X ∈ sliceInterior I k 1 D <;> simp [q,interiorFamilyIndicator,h]
  have hsq : smean I k (fun X => q X * (Z X)^2) ≤ Real.sqrt (δ*(4*T^2+3)) := by
    have ht := expect_mul_sq_le_sq_mul_sq (I.powersetCard k) q (fun X => Z X ^ 2)
    change (smean I k (fun X => q X * Z X ^ 2))^2 ≤
      smean I k (fun X => q X ^ 2) * smean I k (fun X => (Z X ^ 2)^2) at ht
    simp only [← pow_mul] at ht
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt (by positivity)]
          exact ht.trans (mul_le_mul hq2 h4
            (smean_nonneg fun X _ _ => by rw [pow_mul]; exact sq_nonneg _) hδ))
  have hsplit : ∑ i ∈ I, L i = -(∑ i ∈ H, c i) := by
    have he (i : α) : L i + (if i ∈ H then c i else 0) = c i := by
      by_cases h : i ∈ H <;> simp [L,h]
    have hs := sum_congr rfl (fun i (_ : i ∈ I) => he i)
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _), hc] at hs
    linarith
  have hkm : |(k : ℝ)*m| ≤ 1/T := by
    have hh : |(k : ℝ)*m| = p * |∑ i ∈ H, c i| := by
      have he : (k : ℝ)*m = p * (∑ i ∈ I, L i) := by unfold m p; ring
      rw [he, hsplit, abs_mul, abs_neg, abs_of_nonneg hp]
    rw [hh, le_div_iff₀ hT]
    calc
      _ ≤ (p * ∑ i ∈ H, |c i|) * T :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp) hT.le
      _ ≤ p * ∑ i ∈ H, c i^2 := by
        rw [mul_assoc, sum_mul]
        apply mul_le_mul_of_nonneg_left _ hp
        refine sum_le_sum fun i hi => ?_
        calc
          _ ≤ |c i| * |c i| := mul_le_mul_of_nonneg_left
            (mem_filter.mp hi).2.le (abs_nonneg _)
          _ = _ := by rw [← sq, sq_abs]
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg (c i)))
        hp).trans hV
  have hμ2 : ((k : ℝ)*m)^2 ≤ 1/T^2 := by
    calc
      _ = |(k : ℝ)*m|^2 := (sq_abs _).symm
      _ ≤ (1/T)^2 := pow_le_pow_left₀ (abs_nonneg _) hkm 2
      _ = _ := by rw [div_pow,one_pow]
  have huv (X : Finset α) (_hX : X ⊆ I) (hcard : X.card = k) :
      (∑ i ∈ X \ H, c i) = Z X + k*m := by
    have he : (∑ i ∈ X, L i) = ∑ i ∈ X \ H, c i := by
      simp [L, sum_ite, filter_notMem_eq_sdiff]
    rw [← he]
    simp only [Z,b,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]
    ring
  calc
    _ ≤ smean I k (fun X => 2*(q X * Z X^2) + (2*((k:ℝ)*m)^2)*q X) := by
      refine smean_mono fun X hX hcard => ?_
      rw [huv X hX hcard]
      change q X * (Z X + k*m)^2 ≤ _
      nlinarith only [mul_nonneg (hq X) (sq_nonneg (Z X - (k:ℝ)*m))]
    _ ≤ _ := by
      rw [smean_add, smean_mul_left, smean_mul_left]
      have ht := mul_le_mul hμ2 hmass (smean_nonneg fun X _ _ => hq X)
        (show 0 ≤ 1/T^2 by positivity)
      nlinarith only [hsq, ht, show (2:ℝ)*δ/T^2 = 2*(1/T^2*δ) by ring]

/-- Part (1) of §2.10, with a uniform constant for the second moment of
an arbitrary normalized centered linear score restricted to the interior. -/
theorem interior_restricted_linear {I : Finset α} {k : ℕ} (hk : 0 < k)
    (hkI : k < I.card) {D : Finset (Finset α)} (hD : D ⊆ I.powersetCard k)
    (c : α → ℝ) (hc : ∑ i ∈ I, c i = 0)
    (hV : (k : ℝ) / I.card * ∑ i ∈ I, c i^2 ≤ 1) :
    let δ := smean I k (interiorFamilyIndicator D)
    smean I k (fun X => interiorFamilyIndicator (sliceInterior I k 1 D) X *
      (∑ i ∈ X, c i)^2) ≤ 20 * Real.sqrt (Real.sqrt δ) := by
  classical
  let δ := smean I k (interiorFamilyIndicator D)
  let q := interiorFamilyIndicator (sliceInterior I k 1 D)
  let p : ℝ := (k : ℝ) / I.card
  have hp : 0 ≤ p := by unfold p; positivity
  have hD0 (X : Finset α) : 0 ≤ interiorFamilyIndicator D X := by
    by_cases h : X ∈ D <;> simp [interiorFamilyIndicator,h]
  have hq (X : Finset α) : 0 ≤ q X := by
    by_cases h : X ∈ sliceInterior I k 1 D <;> simp [q,interiorFamilyIndicator,h]
  have hδ : 0 ≤ δ := smean_nonneg fun X _ _ => hD0 X
  have hδ1 : δ ≤ 1 := by
    refine (smean_mono (g := fun _ => 1) (fun X _ _ => ?_)).trans_eq (smean_const hkI.le 1)
    by_cases h : X ∈ D <;> simp [interiorFamilyIndicator,h]
  change smean I k (fun X => q X * (∑ i ∈ X, c i)^2) ≤ 20 * Real.sqrt (Real.sqrt δ)
  by_cases hz : δ = 0
  · have hs : (∑ X ∈ I.powersetCard k, interiorFamilyIndicator D X) = 0 := by
      have hN : (I.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkI.le).ne'
      rw [show δ = _ from smean_eq I k _, div_eq_zero_iff] at hz
      exact hz.resolve_right hN
    have hzero (X : Finset α) (hX : X ∈ I.powersetCard k) : q X = 0 :=
      le_antisymm ((interior_indicator_le D X).trans_eq
        ((sum_eq_zero_iff_of_nonneg (fun X _ => hD0 X)).mp hs X hX)) (hq X)
    rw [hz]
    have he : smean I k (fun X => q X * (∑ i ∈ X, c i)^2) = 0 := by
      rw [← smean_const hkI.le (0 : ℝ)]
      refine smean_congr fun X hX hcard => ?_
      rw [hzero X (mem_powersetCard.mpr ⟨hX,hcard⟩), zero_mul]
    simp [he]
  have hd : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hz)
  let u := Real.sqrt (Real.sqrt (Real.sqrt δ))
  have hu : 0 < u := by unfold u; positivity
  have hu2 : u^2 = Real.sqrt (Real.sqrt δ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu8 : u^8 = δ := by
    calc
      _ = ((u^2)^2)^2 := by ring
      _ = _ := by rw [hu2, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hδ]
  have hu1 : u ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num : (0:ℝ) ≤ 1)
    simpa only [hu8, one_pow] using hδ1
  let T : ℝ := 1/u
  have hT : 0 < T := one_div_pos.mpr hu
  let H := I.filter (fun i => T < |c i|)
  have hH : H ⊆ I := filter_subset _ _
  have hsize : p * H.card ≤ u^2 := by
    have hs : (H.card : ℝ) * T^2 ≤ ∑ i ∈ H, c i^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun i hi => by
        simpa only [sq_abs] using pow_le_pow_left₀ hT.le (mem_filter.mp hi).2.le 2
    have h := (mul_le_mul_of_nonneg_left hs hp).trans
      ((mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hH (fun i _ _ => sq_nonneg (c i))) hp).trans hV)
    rw [← mul_assoc] at h
    change p * H.card * (1/u)^2 ≤ 1 at h
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (sq_pos_of_pos hu), one_mul] at h
    exact h
  have hD4 : δ * (4*T^2+3) = 4*u^6+3*u^8 := by
    rw [← hu8]
    unfold T
    field_simp
  have hsqrt : Real.sqrt (δ * (4*T^2+3)) ≤ 3*u^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by positivity), hD4, mul_pow, ← pow_mul]
    have hu6 : u^6 ≤ u^4 := pow_le_pow_of_le_one hu.le hu1 (by decide)
    have hu8' : u^8 ≤ u^4 := pow_le_pow_of_le_one hu.le hu1 (by decide)
    norm_num
    linarith only [hu6,hu8',pow_nonneg hu.le 4]
  have hbT : δ / T^2 ≤ u^2 := by
    have he : δ / T^2 = u^10 := by
      rw [← hu8]
      unfold T
      field_simp
    rw [he]
    exact pow_le_pow_of_le_one hu.le hu1 (by decide)
  have hlight := interior_restricted_light hk hkI.le D c hc hV hT
  change smean I k (fun X => q X * (∑ i ∈ X \ H, c i)^2) ≤ _ at hlight
  have hheavy := interior_restricted_heavy hk hkI hD hH c
  change smean I k (fun X => q X * (∑ i ∈ X ∩ H, c i)^2) ≤
    (δ + p * H.card) * (p * ∑ i ∈ H, c i^2) at hheavy
  have hbH : p * ∑ i ∈ H, c i^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hH (fun i _ _ => sq_nonneg (c i))) hp).trans hV
  have hh : smean I k (fun X => q X * (∑ i ∈ X ∩ H, c i)^2) ≤ 2*u^2 :=
    hheavy.trans ((mul_le_of_le_one_right (by positivity) hbH).trans
      (by linarith [hu8, pow_le_pow_of_le_one hu.le hu1 (by decide : 2 ≤ 8)]))
  have hl : smean I k (fun X => q X * (∑ i ∈ X \ H, c i)^2) ≤ 8*u^2 := by
    have he : 2*δ/T^2 = 2*(δ/T^2) := by ring
    rw [he] at hlight
    linarith only [hlight, hsqrt, hbT]
  rw [← hu2]
  calc
    _ ≤ smean I k (fun X => 2*(q X * (∑ i ∈ X ∩ H, c i)^2) +
        2*(q X * (∑ i ∈ X \ H, c i)^2)) := by
      refine smean_mono fun X _ _ => ?_
      rw [← sum_inter_add_sum_sdiff X H c]
      nlinarith only [mul_nonneg (hq X)
        (sq_nonneg ((∑ i ∈ X ∩ H, c i) - ∑ i ∈ X \ H, c i))]
    _ ≤ _ := by
      rw [smean_add, smean_mul_left, smean_mul_left]
      linarith only [hh,hl]

end WindowSlices
