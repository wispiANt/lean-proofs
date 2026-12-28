module

public import Joined.Last.LevelsD

@[expose] public section

universe u v w

/-! Lemma 24 (b), (c): the exchange operator, and sets that meet `X` in exactly one label. -/
open Finset
open scoped BigOperators InnerProductSpace
set_option linter.unusedSectionVars false

namespace Last.Lev
variable {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {A B j : ℕ}

variable (I) in
/-- `𝒳`: replace a random selected label by a random unselected one -/
noncomputable def exc : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) where
  toFun g X := 𝔼 x ∈ X, 𝔼 y ∈ I \ X, g (insert y (X.erase x))
  map_add' f g := by funext X; simp only [Pi.add_apply, expect_add_distrib]
  map_smul' c g := by funext X; simp only [Pi.smul_apply, smul_eq_mul, mul_expect, RingHom.id_apply]

theorem exc_apply (g : Finset α → ℝ) (X : Finset α) : exc I g X = 𝔼 x ∈ X, 𝔼 y ∈ I \ X, g (insert y (X.erase x)) := rfl

theorem mem_exc {X : Finset α} (hX : X ∈ powersetCard A I) {x y : α} (hx : x ∈ X) (hy : y ∈ I \ X) :
    insert y (X.erase x) ∈ powersetCard A I := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  obtain ⟨h3, h4⟩ := mem_sdiff.mp hy
  refine mem_powersetCard.mpr ⟨insert_subset h3 ((erase_subset _ _).trans h1), ?_⟩
  have := card_pos.mpr ⟨x, hx⟩
  rw [card_insert_of_notMem fun h => h4 (mem_of_mem_erase h), card_erase_of_mem hx, h2]; omega

/-- `𝒳` on a generator -/
theorem exc_sub {J X : Finset α} (hJ : J ⊆ I) (hX : X ∈ powersetCard A I) (hA : 0 < A) (hM : A < I.card) :
    exc I (sub J) X = (1 - J.card * (I.card - J.card + 1) / (A * (I.card - A))) * sub J X +
      (A - J.card + 1) / (A * (I.card - A)) * ∑ z ∈ J, sub (J.erase z) X := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  have hc := card_out hX
  have a0 : (0 : ℝ) < A := by exact_mod_cast hA
  have c1 : ((I.card - A : ℕ) : ℝ) = I.card - A := Nat.cast_sub hM.le
  have m0 : (0 : ℝ) < I.card - A := by rw [← c1]; exact_mod_cast (by omega : 0 < I.card - A)
  -- the product form
  have e1 : ∀ x ∈ X, ∀ y ∈ I \ X, sub J (insert y (X.erase x)) = (if x ∈ J then 0 else 1) * sub (J.erase y) X := fun x hx y hy => by
    have hyX := (mem_sdiff.mp hy).2
    unfold sub
    by_cases hxJ : x ∈ J
    · rw [ite_eq_left hxJ, zero_mul]
      refine ite_eq_right fun h => ?_
      rcases mem_insert.mp (h hxJ) with rfl | h
      · exact hyX hx
      · exact notMem_erase _ _ h
    · rw [ite_eq_right hxJ, one_mul]
      refine if_congr ⟨fun h z hz => ?_, fun h z hz => ?_⟩ rfl rfl
      · obtain ⟨z1, z2⟩ := mem_erase.mp hz
        exact mem_of_mem_erase ((mem_insert.mp (h z2)).resolve_left z1)
      · by_cases hzy : z = y
        · exact mem_insert.mpr (.inl hzy)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hxJ (e ▸ hz), h (mem_erase.mpr ⟨hzy, hz⟩)⟩)
  have e2 : exc I (sub J) X = (∑ x ∈ X, if x ∈ J then (0 : ℝ) else 1) * (∑ y ∈ I \ X, sub (J.erase y) X) / (A * (I.card - A)) := by
    rw [exc_apply, expect_congr rfl fun x hx => expect_congr rfl fun y hy => e1 x hx y hy]
    simp only [← mul_expect]
    rw [← expect_mul, expect_eq_sum_div_card, expect_eq_sum_div_card, h2, hc, c1, div_mul_div_comm]
  have e3 : (∑ x ∈ X, if x ∈ J then (0 : ℝ) else 1) = A - (X ∩ J).card := by
    have : ∀ x ∈ X, (if x ∈ J then (0 : ℝ) else 1) = 1 - if x ∈ J then 1 else 0 := fun x _ => by split <;> norm_num
    rw [sum_congr rfl this, sum_sub_distrib, sum_boole, filter_mem_eq_inter]; simp [h2]
  have e4 : ∑ z ∈ J, sub (J.erase z) X = J.card * sub J X + ∑ z ∈ J \ X, sub (J.erase z) X := by
    by_cases h : J ⊆ X
    · have s1 : ∀ z ∈ J, sub (J.erase z) X = 1 := fun z _ => ite_eq_left ((erase_subset _ _).trans h)
      rw [sum_congr rfl s1, sdiff_eq_empty_iff_subset.mpr h]; simp [sub, h]
    · have s0 : sub J X = 0 := ite_eq_right h
      rw [s0, mul_zero, zero_add]
      refine (sum_subset sdiff_subset fun z hz hz' => ite_eq_right fun h' => h ?_).symm
      have hzX : z ∈ X := by by_contra h''; exact hz' (mem_sdiff.mpr ⟨hz, h''⟩)
      rw [← insert_erase hz]; exact insert_subset hzX h'
  have e5 : ∑ y ∈ I \ X, sub (J.erase y) X = (I.card - A) * sub J X + ∑ z ∈ J \ X, sub (J.erase z) X := by
    by_cases h : J ⊆ X
    · have s1 : ∀ z ∈ I \ X, sub (J.erase z) X = 1 := fun z _ => ite_eq_left ((erase_subset _ _).trans h)
      rw [sum_congr rfl s1, sdiff_eq_empty_iff_subset.mpr h]; simp [sub, h, hc, c1]
    · have s0 : sub J X = 0 := ite_eq_right h
      rw [s0, mul_zero, zero_add]
      refine (sum_subset (sdiff_subset_sdiff hJ subset_rfl) fun z _ hz' => ite_eq_right fun h' => h ?_).symm
      have : J.erase z = J := erase_eq_of_notMem fun hz => by
        by_cases hzX : z ∈ X
        · exact (mem_sdiff.mp ‹z ∈ I \ X›).2 hzX
        · exact hz' (mem_sdiff.mpr ⟨hz, hzX⟩)
      rwa [this] at h'
  rw [e2, e3, e4, e5]
  by_cases h : J ⊆ X
  · have s0 : sub J X = 1 := ite_eq_left h
    rw [s0, inter_eq_right.mpr h, sdiff_eq_empty_iff_subset.mpr h, sum_empty]
    field_simp; ring
  · have s0 : sub J X = 0 := ite_eq_right h
    rw [s0, mul_zero, mul_zero, mul_zero, zero_add, zero_add]
    have : ((A : ℝ) - (X ∩ J).card) * ∑ z ∈ J \ X, sub (J.erase z) X = (A - J.card + 1) * ∑ z ∈ J \ X, sub (J.erase z) X := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      unfold sub; split
      · next h' =>
        obtain ⟨z1, z2⟩ := mem_sdiff.mp hz
        have : X ∩ J = J.erase z := by
          ext w; rw [mem_inter, mem_erase]
          exact ⟨fun hw => ⟨fun e => z2 (e ▸ hw.1), hw.2⟩, fun hw => ⟨h' (mem_erase.mpr hw), hw.2⟩⟩
        rw [this, card_erase_of_mem z1, Nat.cast_sub (card_pos.mpr ⟨z, z1⟩)]; push_cast; ring
      · simp
    rw [this]; ring

variable (I) in
/-- `𝒳` on functions of `A`-sets -/
noncomputable def Ex (A : ℕ) : E I A →ₗ[ℝ] E I A := res I A ∘ₗ exc I ∘ₗ ext I A

theorem Ex_res (g : Finset α → ℝ) : Ex I A (res I A g) = res I A (exc I g) :=
  res_congr fun _ hX => expect_congr rfl fun _ hx => expect_congr rfl fun _ hy => ext_res g (mem_exc hX hx hy)

theorem swap_back {X : Finset α} (hX : X ∈ powersetCard A I) {x y : α} (hx : x ∈ X) (hy : y ∈ I \ X) :
    y ∈ insert y (X.erase x) ∧ x ∈ I \ insert y (X.erase x) ∧ insert x ((insert y (X.erase x)).erase y) = X := by
  obtain ⟨h3, h4⟩ := mem_sdiff.mp hy
  refine ⟨mem_insert_self _ _, mem_sdiff.mpr ⟨(mem_powersetCard.mp hX).1 hx, fun h => ?_⟩, ?_⟩
  · rcases mem_insert.mp h with rfl | h
    · exact h4 hx
    · exact notMem_erase _ _ h
  · rw [erase_insert fun h => h4 (mem_of_mem_erase h), insert_erase hx]

theorem Ex_symm : (Ex I A).IsSymmetric := fun f g => by
  rw [← res_ext f, ← res_ext g, Ex_res, Ex_res, inner_res, inner_res]
  set f' := ext I A f; set g' := ext I A g
  have key : ∀ u v : Finset α → ℝ, ∑ X ∈ powersetCard A I, exc I u X * v X = (∑ p ∈ (powersetCard A I).sigma (fun X => X ×ˢ (I \ X)),
      u (insert p.2.2 (p.1.erase p.2.1)) * v p.1) / (A * (I.card - A : ℕ)) := fun u v => by
    rw [sum_sigma, sum_div]
    refine sum_congr rfl fun X hX => ?_
    rw [exc_apply, sum_product, expect_eq_sum_div_card, (mem_powersetCard.mp hX).2]
    simp only [expect_eq_sum_div_card, card_out hX]
    rw [← sum_div, div_div, div_mul_eq_mul_div, sum_mul, mul_comm (A : ℝ)]
    congr 1; exact sum_congr rfl fun x _ => sum_mul _ _ _
  rw [key, sum_congr rfl fun X _ => mul_comm (f' X) _, key]
  congr 1
  have mem : ∀ p ∈ (powersetCard A I).sigma (fun X => X ×ˢ (I \ X)), p.1 ∈ powersetCard A I ∧ p.2.1 ∈ p.1 ∧ p.2.2 ∈ I \ p.1 := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_sigma.mp hp
    exact ⟨h1, mem_product.mp h2⟩
  have back : ∀ p ∈ (powersetCard A I).sigma (fun X => X ×ˢ (I \ X)),
      (⟨insert p.2.2 (p.1.erase p.2.1), (p.2.2, p.2.1)⟩ : Σ _ : Finset α, α × α) ∈ (powersetCard A I).sigma (fun X => X ×ˢ (I \ X)) := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := mem p hp
    obtain ⟨g1, g2, _⟩ := swap_back h1 h2 h3
    exact mem_sigma.mpr ⟨mem_exc h1 h2 h3, mem_product.mpr ⟨g1, g2⟩⟩
  refine sum_bij' (fun p _ => ⟨insert p.2.2 (p.1.erase p.2.1), (p.2.2, p.2.1)⟩) (fun p _ => ⟨insert p.2.2 (p.1.erase p.2.1), (p.2.2, p.2.1)⟩)
    back back ?_ ?_ ?_
  · rintro ⟨X, x, y⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem _ hp
    simp only [(swap_back h1 h2 h3).2.2]
  · rintro ⟨X, x, y⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem _ hp
    simp only [(swap_back h1 h2 h3).2.2]
  · rintro ⟨X, x, y⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem _ hp
    simp only [(swap_back h1 h2 h3).2.2]; exact mul_comm _ _

/-- Lemma 24 (b): `𝒳` is the scalar `1 - j (M - j + 1) / (A (M - A))` on `𝓛_j` -/
theorem Ex_scalar (hA : 0 < A) (hM : A < I.card) {x : E I A} (hx : x ∈ L I A j) :
    Ex I A x = (1 - j * (I.card - j + 1) / (A * (I.card - A)) : ℝ) • x := by
  refine scalar Ex_symm (μ := fun j => (1 - j * (I.card - j + 1) / (A * (I.card - A)) : ℝ)) (fun J hJ => ?_) hx
  have e : res I A (exc I (sub J)) = res I A ((1 - J.card * (I.card - J.card + 1) / (A * (I.card - A)) : ℝ) • sub J +
      ((A - J.card + 1) / (A * (I.card - A)) : ℝ) • ∑ z ∈ J, sub (J.erase z)) := res_congr fun X hX => by
    rw [exc_sub hJ hX hA hM]; simp [Finset.sum_apply]
  rw [Ex_res, e, map_add, map_smul, add_sub_cancel_left, map_smul, map_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z hz => sub_mem ((erase_subset _ _).trans hJ) (card_erase_lt_of_mem hz))

variable (I) in
/-- `(I₁ g)(X)` = the mean of `g(Y)` over the `B`-subsets `Y` of `I` that meet `X` in exactly one label -/
noncomputable def one (B : ℕ) : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) where
  toFun g X := realExpect ((powersetCard B I).filter (fun Y => (X ∩ Y).card = 1)) g
  map_add' f g := by funext X; exact expect_add_distrib _ _ _
  map_smul' c g := by funext X; exact (mul_expect _ _ _).symm

theorem one_apply (g : Finset α → ℝ) (X : Finset α) :
    one I B g X = 𝔼 Y ∈ (powersetCard B I).filter (fun Y => (X ∩ Y).card = 1), g Y := rfl

/-- `D 𝒳 = (1 - π) D + π I₁`, `π = A / (M - B)` -/
theorem dis_exc (hB : 0 < B) (hAB : A + B < I.card) {X : Finset α} (hX : X ∈ powersetCard A I) (g : Finset α → ℝ) :
    dis I B (exc I g) X = (1 - A / (I.card - B : ℕ)) * dis I B g X + A / (I.card - B : ℕ) * one I B g X := by
  obtain ⟨h1, h2⟩ := mem_powersetCard.mp hX
  have hc := card_out hX
  have mY : ∀ Y ∈ powersetCard B (I \ X), Y ⊆ I ∧ Disjoint Y X ∧ Y.card = B := fun Y hY => by
    obtain ⟨y1, y2⟩ := mem_powersetCard.mp hY; exact ⟨(subset_sdiff.mp y1).1, (subset_sdiff.mp y1).2, y2⟩
  have cY : ∀ Y ∈ powersetCard B (I \ X), ((I \ X) \ Y).card = I.card - A - B := fun Y hY => by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hY).1, hc, (mY Y hY).2.2]
  have n0 : (0 : ℝ) < (I.card - B : ℕ) := by exact_mod_cast (by omega : 0 < I.card - B)
  have n1 : ((I.card - B : ℕ) : ℝ) = A + (I.card - A - B : ℕ) := by exact_mod_cast (by omega : I.card - B = A + (I.card - A - B))
  -- split the new label
  have s1 : ∀ Y ∈ powersetCard B (I \ X), exc I g Y = (1 - A / (I.card - B : ℕ)) * 𝔼 p ∈ Y ×ˢ ((I \ X) \ Y), g (insert p.2 (Y.erase p.1)) +
      A / (I.card - B : ℕ) * 𝔼 p ∈ Y ×ˢ X, g (insert p.2 (Y.erase p.1)) := fun Y hY => by
    obtain ⟨y1, y2, y3⟩ := mY Y hY
    have e : I \ Y = (I \ X) \ Y ∪ X := by
      ext z; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨a, b⟩; by_cases h : z ∈ X
        · exact .inr h
        · exact .inl ⟨⟨a, h⟩, b⟩
      · rintro (⟨⟨a, _⟩, b⟩ | h)
        · exact ⟨a, b⟩
        · exact ⟨h1 h, fun h' => disjoint_left.mp y2 h' h⟩
    have dj : Disjoint ((I \ X) \ Y) X := disjoint_of_subset_left sdiff_subset sdiff_disjoint
    have q : ∀ y ∈ Y, 𝔼 z ∈ I \ Y, g (insert z (Y.erase y)) = ((I.card - A - B : ℕ) * 𝔼 z ∈ (I \ X) \ Y, g (insert z (Y.erase y)) +
        A * 𝔼 z ∈ X, g (insert z (Y.erase y))) / (I.card - B : ℕ) := fun y _ => by
      rw [← cY Y hY, ← h2, card_mul_expect, card_mul_expect, ← sum_union dj, ← e, expect_eq_sum_div_card,
        card_out (mem_powersetCard.mpr ⟨y1, y3⟩)]
    rw [exc_apply, expect_congr rfl q, expect_product, expect_product]
    simp only [add_div, mul_div_right_comm]
    rw [expect_add_distrib, ← mul_expect, ← mul_expect]
    congr 2
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, ← n1, div_self n0.ne']
  rw [dis_apply, expect_congr rfl s1, expect_add_distrib, ← mul_expect, ← mul_expect]
  congr 2
  · -- the new label is outside `X`
    have cU : ∀ Y ∈ powersetCard B (I \ X), (Y ×ˢ ((I \ X) \ Y)).card = B * (I.card - A - B) := fun Y hY => by
      rw [card_product, cY Y hY, (mY Y hY).2.2]
    rw [expect_sigma_const (μ := fun _ => α × α) _ (fun Y => Y ×ˢ ((I \ X) \ Y)) cU fun p => g (insert p.2.2 (p.1.erase p.2.1))]
    refine expect_fiber (V := powersetCard B (I \ X)) (fun p : Σ _ : Finset α, α × α => insert p.2.2 (p.1.erase p.2.1)) ?_
      (q := B * (I.card - A - B)) (Nat.mul_pos hB (by omega)) ?_ g
    · rintro ⟨Y, y, z⟩ hp
      obtain ⟨hY, hp⟩ := mem_sigma.mp hp
      obtain ⟨hy, hz⟩ := mem_product.mp hp
      exact mem_exc hY hy hz
    · intro Y' hY'
      rw [← cU Y' hY']
      refine card_bij' (fun p _ => (p.2.2, p.2.1)) (fun q _ => ⟨insert q.2 (Y'.erase q.1), (q.2, q.1)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨Y, y, z⟩ hp
        obtain ⟨hq, rfl⟩ := mem_filter.mp hp
        obtain ⟨hY, hq⟩ := mem_sigma.mp hq
        obtain ⟨hy, hz⟩ := mem_product.mp hq
        obtain ⟨g1, g2, _⟩ := swap_back hY hy hz
        exact mem_product.mpr ⟨g1, g2⟩
      · rintro ⟨z, y⟩ hq
        obtain ⟨hz, hy⟩ := mem_product.mp hq
        obtain ⟨g1, g2, g3⟩ := swap_back hY' hz hy
        exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_exc hY' hz hy, mem_product.mpr ⟨g1, g2⟩⟩, g3⟩
      · rintro ⟨Y, y, z⟩ hp
        obtain ⟨hq, rfl⟩ := mem_filter.mp hp
        obtain ⟨hY, hq⟩ := mem_sigma.mp hq
        obtain ⟨hy, hz⟩ := mem_product.mp hq
        simp only [(swap_back hY hy hz).2.2]
      · rintro ⟨z, y⟩ _; rfl
  · -- the new label is in `X`
    have cU : ∀ Y ∈ powersetCard B (I \ X), (Y ×ˢ X).card = B * A := fun Y hY => by
      rw [card_product, h2, (mY Y hY).2.2]
    rw [expect_sigma_const (μ := fun _ => α × α) _ (fun Y => Y ×ˢ X) cU fun p => g (insert p.2.2 (p.1.erase p.2.1)), one_apply]
    have meet : ∀ {Y : Finset α} {y z : α}, Y ∈ powersetCard B (I \ X) → z ∈ X → X ∩ insert z (Y.erase y) = {z} := fun {Y y z} hY hz => by
      ext w; rw [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨w1, rfl | w2⟩
        · rfl
        · exact absurd w1 (disjoint_left.mp (mY Y hY).2.1 (mem_of_mem_erase w2))
      · rintro rfl; exact ⟨hz, .inl rfl⟩
    refine expect_fiber (V := (powersetCard B I).filter (fun Y => (X ∩ Y).card = 1))
      (fun p : Σ _ : Finset α, α × α => insert p.2.2 (p.1.erase p.2.1)) ?_ (q := I.card - A - (B - 1)) (by omega) ?_ g
    · rintro ⟨Y, y, z⟩ hp
      obtain ⟨hY, hp⟩ := mem_sigma.mp hp
      obtain ⟨hy, hz⟩ := mem_product.mp hp
      obtain ⟨y1, y2, y3⟩ := mY Y hY
      refine mem_filter.mpr ⟨mem_exc (mem_powersetCard.mpr ⟨y1, y3⟩) hy (mem_sdiff.mpr ⟨h1 hz, fun h => disjoint_left.mp y2 h hz⟩), ?_⟩
      simp only [meet hY hz, card_singleton]
    · intro Y' hY'
      obtain ⟨hY1, hY2⟩ := mem_filter.mp hY'
      obtain ⟨w1, w2⟩ := mem_powersetCard.mp hY1
      obtain ⟨z, hz⟩ := card_eq_one.mp hY2
      have hzX : z ∈ X ∧ z ∈ Y' := mem_inter.mp (hz ▸ mem_singleton_self z)
      have uz : ∀ w ∈ X, w ∈ Y' → w = z := fun w a b => mem_singleton.mp (hz ▸ mem_inter.mpr ⟨a, b⟩)
      have sb : Y'.erase z ⊆ I \ X := fun w hw => by
        obtain ⟨a, b⟩ := mem_erase.mp hw
        exact mem_sdiff.mpr ⟨w1 b, fun h => a (uz w h b)⟩
      have : ((I \ X) \ Y'.erase z).card = I.card - A - (B - 1) := by rw [card_sdiff_of_subset sb, hc, card_erase_of_mem hzX.2, w2]
      rw [← this]
      have out : ∀ y ∈ (I \ X) \ Y'.erase z, y ∈ I \ Y' := fun y hy => by
        obtain ⟨a, b⟩ := mem_sdiff.mp hy
        obtain ⟨a1, a2⟩ := mem_sdiff.mp a
        exact mem_sdiff.mpr ⟨a1, fun h => b (mem_erase.mpr ⟨fun e => a2 (e ▸ hzX.1), h⟩)⟩
      refine card_bij' (fun p _ => p.2.1) (fun y _ => ⟨insert y (Y'.erase z), (y, z)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨Y, y, z'⟩ hp
        obtain ⟨hq, he⟩ := mem_filter.mp hp
        obtain ⟨hY, hq⟩ := mem_sigma.mp hq
        obtain ⟨hy, hz'⟩ := mem_product.mp hq
        refine mem_sdiff.mpr ⟨(mem_powersetCard.mp hY).1 hy, fun h => ?_⟩
        have h := mem_of_mem_erase h
        rw [← he] at h
        rcases mem_insert.mp h with e | h
        · have e : y = z' := e
          exact disjoint_left.mp (mY Y hY).2.1 hy (e ▸ hz')
        · exact notMem_erase _ _ h
      · intro y hy
        obtain ⟨g1, g2, g3⟩ := swap_back hY1 hzX.2 (out y hy)
        obtain ⟨_, b2⟩ := mem_powersetCard.mp (mem_exc hY1 hzX.2 (out y hy))
        exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp hy).1 sb, b2⟩, mem_product.mpr ⟨g1, hzX.1⟩⟩, g3⟩
      · rintro ⟨Y, y, z'⟩ hp
        obtain ⟨hq, he⟩ := mem_filter.mp hp
        obtain ⟨hY, hq⟩ := mem_sigma.mp hq
        obtain ⟨hy, hz'⟩ := mem_product.mp hq
        obtain ⟨y1, y2, y3⟩ := mY Y hY
        have ez : z' = z := uz z' hz' (by rw [← he]; exact mem_insert_self _ _)
        subst ez
        have := (swap_back (mem_powersetCard.mpr ⟨y1, y3⟩) hy (mem_sdiff.mpr ⟨h1 hz', fun h => disjoint_left.mp y2 h hz'⟩)).2.2
        have he' : insert z' (Y.erase y) = Y' := he
        rw [he'] at this
        simp only [this]
      · intro y _; rfl

/-- Lemma 24 (c): `‖I₁ - D‖ ≤ C / M` -/
theorem one_sub_dis {p₁ : ℝ} (hp : 0 < p₁) (hA : p₁ * I.card ≤ A) (hB : p₁ * I.card ≤ B) (hI : 0 < I.card)
    (h : (A : ℝ) + B + p₁ * I.card ≤ I.card) (g : Finset α → ℝ) :
    ms I A (fun X => one I B g X - dis I B g X) ≤ (1 / (p₁ ^ 4 * I.card)) ^ 2 * ms I B g := by
  have M0 : (0 : ℝ) < I.card := by exact_mod_cast hI
  have pM : 0 < p₁ * I.card := by positivity
  have A0 : (0 : ℝ) < A := by linarith
  have B0 : (0 : ℝ) < B := by linarith
  have hAB : A + B < I.card := by
    have : ((A + B : ℕ) : ℝ) < I.card := by push_cast; linarith
    exact_mod_cast this
  have B0' : 0 < B := by exact_mod_cast B0
  have p1 : p₁ < 1 := lt_of_mul_lt_mul_right (by linarith : p₁ * I.card < 1 * I.card) M0.le
  have cB : ((I.card - B : ℕ) : ℝ) = I.card - B := Nat.cast_sub (by omega)
  have mB : 0 < (I.card : ℝ) - B := by linarith
  have h0 : ∀ X ∈ powersetCard A I, (one I B g X - dis I B g X) ^ 2 = ((I.card - B) / A) ^ 2 * dis I B (exc I g - g) X ^ 2 := fun X hX => by
    rw [map_sub, Pi.sub_apply, dis_exc B0' hAB hX, cB]; field_simp; ring
  have e1 : ms I A (fun X => one I B g X - dis I B g X) = ((I.card - B) / A) ^ 2 * ms I A (dis I B (exc I g - g)) := by
    simp only [ms_apply]; rw [expect_congr rfl h0, ← mul_expect]
  have e2 : ∀ j, pr I B j (res I B (exc I g - g)) = (-(j * (I.card - j + 1) / (B * (I.card - B))) : ℝ) • pr I B j (res I B g) := fun j => by
    rw [map_sub, map_sub, ← Ex_res]
    set x := res I B g
    have : pr I B j (Ex I B x) = (1 - j * (I.card - j + 1) / (B * (I.card - B)) : ℝ) • pr I B j x := by
      by_cases hj : j ∈ range (B + 1)
      · conv_lhs => rw [← pr_sum x, map_sum, map_sum]
        rw [sum_eq_single j]
        · rw [Ex_scalar B0' (by omega) (pr_mem x), map_smul, pr_of_mem (pr_mem x), ite_eq_left rfl]
        · intro i _ hi
          rw [Ex_scalar B0' (by omega) (pr_mem x), map_smul, pr_of_mem (pr_mem x), ite_eq_right hi, smul_zero]
        · intro h; exact absurd hj h
      · have z : ∀ y : E I B, pr I B j y = 0 := fun y => by
          conv_lhs => rw [← pr_sum y, map_sum]
          refine sum_eq_zero fun i hi => ?_
          rw [pr_of_mem (pr_mem y), ite_eq_right (ne_of_mem_of_not_mem hi hj)]
        rw [z, z, smul_zero]
    rw [this, sub_smul, one_smul, neg_smul]; abel
  rw [e1, ms_dis (by omega), ms_split g, ← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity)
  rw [e2, norm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have jB : j ≤ B := by have := mem_range.mp hj; omega
  have jM : (j : ℝ) ≤ I.card := by exact_mod_cast (by omega : j ≤ I.card)
  have j0 : (0 : ℝ) ≤ j := by positivity
  have q1 : tsq B A I.card j ≤ ((1 - p₁) ^ j) ^ 2 := by
    have r1 := cf_le (A := A) (B := B) (j := j) (M := I.card) (by omega) (by omega)
    have r2 := cf_le (A := B) (B := A) (j := j) (M := I.card) (by omega) (by omega)
    have s1 := ratio_le (A := A) (B := B) hp h (by omega : A < I.card)
    have s2 := ratio_le (A := B) (B := A) hp (by linarith) (by omega : B < I.card)
    have k : 0 ≤ 1 - p₁ := by linarith
    unfold tsq; rw [sq]
    exact mul_le_mul (r2.trans (by gcongr)) (r1.trans (by gcongr)) (cf_nonneg _ _ _ _) (by positivity)
  have q2 := mul_pow_le (q := 1 - p₁) (by linarith) (by linarith) j
  rw [sub_sub_cancel] at q2
  have u1 : ((I.card : ℝ) - B) / A ≤ 1 / p₁ := by rw [div_le_div_iff₀ A0 hp]; nlinarith
  have u2 : (j : ℝ) * (I.card - j + 1) / (B * (I.card - B)) ≤ j * (1 / (p₁ ^ 2 * I.card)) := by
    rw [mul_div_assoc]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    refine mul_le_mul_of_nonneg_left ?_ j0
    calc _ ≤ (I.card : ℝ) / ((p₁ * I.card) * (p₁ * I.card)) := by gcongr <;> linarith
      _ = _ := by field_simp
  have u3 : 0 ≤ (j : ℝ) * (I.card - j + 1) / (B * (I.card - B)) := by
    have : 0 ≤ (I.card : ℝ) - j + 1 := by linarith
    positivity
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg u3]
  have t0 := tsq_nonneg B A I.card j
  calc _ ≤ (1 / p₁) ^ 2 * ((1 - p₁) ^ j) ^ 2 * (j * (1 / (p₁ ^ 2 * I.card))) ^ 2 := by gcongr
    _ = (1 / p₁ * (1 / (p₁ ^ 2 * I.card))) ^ 2 * (j * (1 - p₁) ^ j) ^ 2 := by ring
    _ ≤ (1 / p₁ * (1 / (p₁ ^ 2 * I.card))) ^ 2 * (1 / p₁) ^ 2 := by
      have : 0 ≤ 1 - p₁ := by linarith
      gcongr
    _ = _ := by field_simp

end Last.Lev
