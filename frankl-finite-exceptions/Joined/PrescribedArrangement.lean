module

public import Joined.UniformPairReference
public import Joined.UniformReferenceProjection

@[expose] public section

open Finset Window WindowCompare
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- On disjoint pools the prescribed conditional couplings give a joint
law of accepted sources and disjoint targets with the full loss bound.
The law of the union has at most five times the sum of the source costs. -/
theorem prescribed_disjoint_arrangement {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (h k l u v : ℕ) (hku : k ≤ u) (hlv : l ≤ v)
    (hU : h*u ≤ b.m) (hV : h*v ≤ b.N) (hh : 0 < h)
    (p : RowPair b.m b.N → ℝ) (R C : ℝ) (hP : PrescribedPool b.m b.N k l u v R C p) :
    let S := productSlice b.m b.N k l
    let Λ := Fin h → (RowPair b.m b.N × RowPair b.m b.N)
    ∃ T : Finset Λ, ∃ w : Λ → ℝ,
      IsFiniteLaw T w ∧
      (∀ X ∈ T, ∀ i, (X i).1 ∈ S ∧ (X i).2 ∈ S ∧ 0 < p (X i).1) ∧
      (∀ X ∈ T, ∀ i j, i ≠ j → PartDisjoint (X i).2 (X j).2) ∧
      (∑ X ∈ T, w X * (∑ i : Fin h,
        ((((X i).1.1 \ (X i).2.1).card : ℝ) +
          (((X i).1.2 \ (X i).2.2).card : ℝ)))) ≤
        (h : ℝ) * (C * (1 + cost S p / Real.log R)) ∧
      let P := productSlice b.m b.N (h*k) (h*l)
      let union (X : Λ) := pairTargetUnion (fun i => (X i).2)
      let law (Y : RowPair b.m b.N) := ∑ X ∈ T.filter (fun X => union X = Y), w X
      (∀ X ∈ T, union X ∈ P) ∧ IsFiniteLaw P law ∧ cost P law ≤ (h : ℝ) * (5 * cost S p) := by
  classical
  intro S Λ
  let V := productSlice b.m b.N u v
  let A := pairArrangements b.m b.N h u v
  let R₁ := RowPair b.m b.N
  let ref := poolReference (m := b.m) (n := b.N) k l u v
  have hUne : A.Nonempty := pair_arrangement_nonempty b.m b.N h u v hU hV
  have hVne : V.Nonempty := by
    obtain ⟨Q,hQ⟩ := hUne
    exact ⟨Q ⟨0,hh⟩,(mem_filter.mp hQ).2.2 _⟩
  have hA : (0 : ℝ) < A.card := by exact_mod_cast hUne.card_pos
  have hV' : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have hu : u ≤ b.m := (Nat.le_mul_of_pos_left _ hh).trans hU
  have hv : v ≤ b.N := (Nat.le_mul_of_pos_left _ hh).trans hV
  obtain ⟨H,hLaw,hSupport,hLoss,hEnt⟩ := prescribed_pool_conditional_kernel p hP hku hlv hu hv
  let target (Q Y : R₁) := ∑ X ∈ S, H Q (X,Y)
  let K := Fintype.piFinset (fun _ : Fin h => S ×ˢ S)
  let U := A ×ˢ K
  let wFull : (Fin h → R₁) × Λ → ℝ := targetExperimentWeight A (fun i Q => Q i) H
  have hmap (i : Fin h) (Q : Fin h → R₁) (hQ : Q ∈ A) : Q i ∈ V := (mem_filter.mp hQ).2.2 i
  have hmarg (i : Fin h) (Q : R₁) (hQ : Q ∈ V) :
      (∑ P ∈ A.filter (fun P => P i = Q), (A.card : ℝ)⁻¹) = (V.card : ℝ)⁻¹ := by
    obtain ⟨J,hJ⟩ := hUne
    have he := pair_arrangement_coordinate_uniform b hm hJ i (fun P => if P = Q then (1 : ℝ) else 0)
    simp only [Finset.expect_eq_sum_div_card] at he
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at he
    rw [filter_eq', if_pos hQ, card_singleton] at he
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    simpa only [Nat.cast_one, one_div] using he
  have hwFull : IsFiniteLaw U wFull :=
    target_experiment_is_law A _ hUne (fun i Q => Q i) H (fun Q hQ i => hLaw _ (hmap i Q hQ))
  have hpositive (z : (Fin h → R₁) × Λ) (hz : z ∈ U) (hw : 0 < wFull z) (i : Fin h) :
      z.2 i ∈ S ×ˢ S ∧ fitsPool (z.1 i) (z.2 i).2 ∧ 0 < p (z.2 i).1 := by
    obtain ⟨hQ,hX⟩ := mem_product.mp hz
    have hY := Fintype.mem_piFinset.mp hX i
    have hnonzero : H (z.1 i) (z.2 i) ≠ 0 := by
      intro hh'
      apply hw.ne'
      change (A.card : ℝ)⁻¹ * (∏ j, H (z.1 j) (z.2 j)) = 0
      rw [prod_eq_zero (f := fun j => H (z.1 j) (z.2 j)) (mem_univ i) hh',mul_zero]
    exact ⟨hY,hSupport _ (hmap i _ hQ) _ (mem_product.mp hY).1 _ (mem_product.mp hY).2 hnonzero⟩
  let Upos := U.filter fun z => 0 < wFull z
  let T := Upos.image Prod.snd
  let w (X : Λ) := ∑ z ∈ U.filter (fun z => z.2 = X), wFull z
  have hTw (X : Λ) (hX : X ∉ T) : w X = 0 := by
    apply sum_eq_zero
    intro z hz
    have hh' : ¬ 0 < wFull z := fun h => hX (mem_image.mpr
      ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,h⟩,(mem_filter.mp hz).2⟩)
    exact le_antisymm (le_of_not_gt hh') (hwFull.1 _ (mem_filter.mp hz).1)
  have hTw' (g : Λ → ℝ) :
      (∑ X ∈ T, w X * g X) = ∑ z ∈ U, wFull z * g z.2 := by
    let T' := U.image Prod.snd
    have hsub : T ⊆ T' := image_subset_image (filter_subset _ _)
    rw [sum_subset hsub (fun X _ hx => by rw [hTw X hx,zero_mul])]
    rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := T') (fun z hz => mem_image_of_mem _ hz)]
    apply sum_congr rfl
    intro X _
    unfold w
    rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  have hw : IsFiniteLaw T w := by
    refine ⟨fun X _ => sum_nonneg fun z hz => hwFull.1 _ (mem_filter.mp hz).1, ?_⟩
    simpa only [mul_one] using (hTw' (fun _ => 1)).trans (by simpa using hwFull.2)
  have hp (X : Λ) (hX : X ∈ T) :
      ∃ Q, (Q,X) ∈ U ∧ 0 < wFull (Q,X) := by
    obtain ⟨⟨Q,Y⟩,hz,he⟩ := mem_image.mp hX
    change Y = X at he
    subst Y
    exact ⟨Q,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have hDis (X : Λ) (hX : X ∈ T) (i j : Fin h) (hij : i ≠ j) :
      PartDisjoint (X i).2 (X j).2 := by
    obtain ⟨Q,hQ,hwQ⟩ := hp X hX
    have hd := (mem_filter.mp (mem_product.mp hQ).1).2.1 i j hij
    have hi := (hpositive (Q,X) hQ hwQ i).2.1
    have hj := (hpositive (Q,X) hQ hwQ j).2.1
    exact ⟨hd.1.mono hi.1 hj.1, hd.2.mono hi.2 hj.2⟩
  let D (z : R₁ × R₁) := (((z.1.1 \ z.2.1).card : ℝ) + ((z.1.2 \ z.2.2).card : ℝ))
  refine ⟨T,w,hw, ?_, hDis, ?_, ?_⟩
  · intro X hX i
    obtain ⟨Q,hQ,hwQ⟩ := hp X hX
    obtain ⟨hXi,_,hs⟩ := hpositive (Q,X) hQ hwQ i
    exact ⟨(mem_product.mp hXi).1,(mem_product.mp hXi).2,hs⟩
  · change (∑ X ∈ T, w X * ∑ i, D (X i)) ≤ _
    rw [hTw']
    have he := target_experiment_total_loss A V (S ×ˢ S) h (fun i Q => Q i)
      H D hmap hLaw hmarg
    rw [he]
    exact mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg _)
  · intro P union law
    have hUnion (X : Λ) (hX : X ∈ T) : union X ∈ P := by
      obtain ⟨Q,hQ,hwQ⟩ := hp X hX
      have H (i : Fin h) : (X i).2 ∈ S :=
        (mem_product.mp (hpositive (Q,X) hQ hwQ i).1).2
      have hc₁ : (union X).1.card = h*k := by
        change (univ.biUnion fun i => (X i).2.1).card = _
        rw [card_biUnion]
        · simp [fun i => (mem_powersetCard.mp (mem_product.mp (H i)).1).2]
        · exact fun i _ j _ hij => (hDis X hX i j hij).1
      have hc₂ : (union X).2.card = h*l := by
        change (univ.biUnion fun i => (X i).2.2).card = _
        rw [card_biUnion]
        · simp [fun i => (mem_powersetCard.mp (mem_product.mp (H i)).2).2]
        · exact fun i _ j _ hij => (hDis X hX i j hij).2
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc₁⟩,
        mem_powersetCard.mpr ⟨subset_univ _,hc₂⟩⟩
    let Yspace := Fintype.piFinset (fun _ : Fin h => S)
    let B := A ×ˢ Yspace
    let wY := targetExperimentWeight A (fun i Q => Q i) target
    let qY := targetExperimentWeight A (fun i Q => Q i) ref
    let f (z : (Fin h → R₁) × (Fin h → R₁)) := pairTargetUnion z.2
    have hKer (Q : R₁) (hQ : Q ∈ V) : IsFiniteLaw S (target Q) := by
      refine ⟨fun Y hY => sum_nonneg fun X hX => (hLaw Q hQ).1 _ (mem_product.mpr ⟨hX,hY⟩),?_⟩
      unfold target
      rw [sum_comm, ← sum_product]
      exact (hLaw Q hQ).2
    have hRef (Q : R₁) (hQ : Q ∈ V) : IsFiniteLaw S (ref Q) :=
      uniform_reference_kernel_is_law hku hlv Q hQ
    have hWY : IsFiniteLaw B wY := target_experiment_is_law A S hUne _ _ fun Q hQ i =>
      hKer _ (hmap i Q hQ)
    have hQY : IsFiniteLaw B qY := target_experiment_is_law A S hUne _ _ fun Q hQ i =>
      hRef _ (hmap i Q hQ)
    have hSupp (Q Y : R₁) (hQ : Q ∈ V) (hY : Y ∈ S) (h : target Q Y ≠ 0) :
        ref Q Y ≠ 0 := by
      have hf : fitsPool Q Y := by
        by_contra hf
        apply h
        apply sum_eq_zero
        intro X hX
        by_contra hne
        exact hf (hSupport Q hQ X hX Y hY hne).1
      have hpos : (0 : ℝ) < (u.choose k * v.choose l : ℕ) := by
        exact_mod_cast Nat.mul_pos (Nat.choose_pos hku) (Nat.choose_pos hlv)
      simpa [ref,poolReference,hf] using (inv_pos.mpr hpos).ne'
    have hEntY : relativeEntropy B wY qY ≤ (h : ℝ) * (5 * cost S p) := by
      have he := entropy_disjoint_pool_targets A V S h (fun i Q => Q i)
        (fun _ => (A.card : ℝ)⁻¹) (fun _ => (V.card : ℝ)⁻¹) target ref
        hmap hmarg (fun Q hQ => (hKer Q hQ).2) (fun Q hQ Y hY => hSupp Q Y hQ hY)
      change relativeEntropy (A ×ˢ Fintype.piFinset (fun _ : Fin h => S))
        (fun z => (A.card : ℝ)⁻¹ * ∏ j, target (z.1 j) (z.2 j))
        (fun z => (A.card : ℝ)⁻¹ * ∏ j, ref (z.1 j) (z.2 j)) ≤ _
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← mul_sum, inv_mul_eq_div]
      exact hEnt
    have hYsupp (z : (Fin h → R₁) × (Fin h → R₁)) (hz : z ∈ B) (hw : 0 < wY z) :
        0 < qY z := by
      obtain ⟨hQ,hY⟩ := mem_product.mp hz
      have hnonzero (i : Fin h) : target (z.1 i) (z.2 i) ≠ 0 := by
        intro he
        apply hw.ne'
        change (A.card : ℝ)⁻¹ * (∏ j, target (z.1 j) (z.2 j)) = 0
        rw [prod_eq_zero (f := fun j => target (z.1 j) (z.2 j)) (mem_univ i) he,mul_zero]
      have hnonneg := hQY.1 z hz
      apply lt_of_le_of_ne hnonneg
      have hprod : (∏ i, ref (z.1 i) (z.2 i)) ≠ 0 := by
        exact prod_ne_zero_iff.mpr fun i _ =>
          hSupp _ _ (hmap i _ hQ) (Fintype.mem_piFinset.mp hY i) (hnonzero i)
      exact Ne.symm (mul_ne_zero (inv_ne_zero hA.ne') hprod)
    have hEqReference (G : R₁ → ℝ) :
        (∑ z ∈ B, qY z * G (f z)) = 𝔼 X ∈ P, G X :=
      uniform_pair_reference_expectation b hm hku hlv hU hV G
    have hRefFiber (X : R₁) :
        (∑ z ∈ B.filter (fun z => f z = X), qY z) = 𝔼 Y ∈ P, if Y = X then 1 else 0 := by
      have he := hEqReference (fun Y => if Y = X then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero,← sum_filter] at he
      exact he
    have hRefSupport (z : (Fin h → R₁) × (Fin h → R₁)) (hz : z ∈ B) (hpos : 0 < qY z) :
        f z ∈ P := by
      by_contra hn
      have hbound := single_le_sum (fun x hx => hQY.1 x (mem_filter.mp hx).1)
        (show z ∈ B.filter (fun x => f x = f z) from mem_filter.mpr ⟨hz,rfl⟩)
      rw [hRefFiber] at hbound
      have hzero (X : R₁) (hX : X ∈ P) : (if X = f z then (1 : ℝ) else 0) = 0 := by
        apply ite_eq_right
        intro he
        exact (hn (he ▸ hX)).elim
      rw [Finset.expect_eq_sum_div_card, sum_eq_zero hzero, zero_div] at hbound
      exact (not_le_of_gt hpos) hbound
    have hPne : P.Nonempty := by
      have hPM := (Nat.mul_le_mul_left h hku).trans hU
      have hPN := (Nat.mul_le_mul_left h hlv).trans hV
      exact (powersetCard_nonempty.mpr (by simpa using hPM)).product
        (powersetCard_nonempty.mpr (by simpa using hPN))
    have hUniform (X : R₁) (hX : X ∈ P) :
        (∑ z ∈ B.filter (fun z => f z = X), qY z) = (P.card : ℝ)⁻¹ := by
      rw [hRefFiber]
      rw [Finset.expect_eq_sum_div_card, sum_ite_eq', if_pos hX, one_div]
    obtain ⟨hFinal,hCostFinal⟩ :=
      entropy_project_to_uniform_reference B P hPne f wY qY hWY hQY hYsupp hRefSupport hUniform
    have hProj (G : R₁ → ℝ) :
        (∑ z ∈ U, wFull z * G (union z.2)) = ∑ z ∈ B, wY z * G (f z) := by
      rw [sum_product, sum_product]
      apply sum_congr rfl
      intro Q _
      rw [← sum_fiberwise_of_maps_to
        (g := fun X : Λ => fun j => (X j).2) (t := Yspace)
        (fun X hX => Fintype.mem_piFinset.mpr fun i =>
          (mem_product.mp (Fintype.mem_piFinset.mp hX i)).2)]
      apply sum_congr rfl
      intro Y hY
      have hterm (X : Λ) (hX : X ∈ K.filter fun X => (fun j => (X j).2) = Y) :
          G (union X) = G (f (Q,Y)) := by
        have he := (mem_filter.mp hX).2
        change G (pairTargetUnion (fun j => (X j).2)) = G (pairTargetUnion Y)
        rw [he]
      rw [sum_congr rfl (fun X hX => congrArg (fun t => wFull (Q,X) * t) (hterm X hX))]
      rw [← sum_mul]
      unfold wFull wY targetExperimentWeight
      rw [← mul_sum]
      have he : K.filter (fun X => (fun j => (X j).2) = Y) =
        K.filter (fun X => ∀ j, (X j).2 = Y j) := by
        ext X
        simp only [mem_filter]
        exact and_congr_right fun _ => ⟨fun he i => congrFun he i, funext⟩
      dsimp only
      have hf := target_experiment_forget_sources S (fun j => H (Q j)) Y
        (Fintype.mem_piFinset.mp hY)
      rw [he]
      apply congrArg (fun t : ℝ => (A.card : ℝ)⁻¹ * t * G (f (Q,Y)))
      convert hf using 1
      congr 1
      ext X
      simp [K]
    have hLawEq (Y : R₁) : law Y = ∑ z ∈ B.filter (fun z => f z = Y), wY z := by
      have h := (hTw' (fun X => if union X = Y then (1 : ℝ) else 0)).trans
        (hProj (fun X => if X = Y then (1 : ℝ) else 0))
      simp only [mul_ite,mul_one,mul_zero,← sum_filter] at h
      exact h
    have hlaw : law = (fun Y => ∑ z ∈ B.filter (fun z => f z = Y), wY z) := funext hLawEq
    refine ⟨hUnion, ?_, ?_⟩
    · change IsFiniteLaw P law
      rwa [hlaw]
    · change cost P law ≤ _
      rw [hlaw]
      exact hCostFinal.trans hEntY

end WindowRanks
