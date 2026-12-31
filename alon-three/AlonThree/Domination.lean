module

public import AlonThree.Shuffle
public import AlonThree.Spoiled

@[expose] public section

/-! # Count domination for the uniform child shuffle

The exact cover law determines all second moments. The four counts
need not be independent for the union bound over their lower tails.
-/

namespace AlonThree.Descent
open Finset MaximumTransversals.Prob MaximumTransversals.Shuffles
open scoped Classical
noncomputable section

section Count
variable {Ω A : Type} [Fintype Ω] [DecidableEq A]
    (w : Ω → ℝ) (U : Ω → Finset A) {p : ℝ}

theorem count_variance (total : ∑ i, w i = 1)
    (cov : ∀ R : Finset A, ∑ i with R ⊆ U i, w i = p^R.card) (Y : Finset A) :
    ∑ i, w i * (((Y ∩ U i).card : ℝ) - Y.card * p)^2 ≤ Y.card := by
  let b (x : A) (i : Ω) : ℝ := if x ∈ U i then 1 else 0
  have mean (x : A) : ∑ i, w i * b x i = p := by
    simpa [b,mul_ite,sum_filter] using cov {x}
  have cross (x y : A) :
      ∑ i, w i * (b x i - p) * (b y i - p) ≤ if x = y then 1 else 0 := by
    have pair : ∑ i, w i * b x i * b y i = p^({x,y} : Finset A).card := by
      rw [← cov]
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hx : x ∈ U i <;> by_cases hy : y ∈ U i <;> simp [hx,hy,b,insert_subset_iff]
    have eq : ∑ i, w i * (b x i - p) * (b y i - p) =
        (∑ i, w i * b x i * b y i) - (∑ i, w i * b x i) * p -
        (∑ i, w i * b y i) * p + (∑ i, w i) * p^2 := by
      simp only [sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq,pair,mean,mean,total]
    by_cases h : x = y
    · subst y
      simp
      nlinarith [sq_nonneg (p - 1)]
    · simp [h, Finset.card_pair h]
      nlinarith
  have cnt (i : Ω) : ((Y ∩ U i).card : ℝ) - Y.card * p = ∑ x ∈ Y, (b x i - p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp [b]
  calc
    _ = ∑ x ∈ Y, ∑ y ∈ Y, ∑ i, w i * (b x i - p) * (b y i - p) := by
      simp_rw [cnt, sq, ← mul_assoc, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ x ∈ Y, ∑ y ∈ Y, if x = y then (1:ℝ) else 0 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => cross x y
    _ = _ := by simp

theorem count_tail (pos : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (cov : ∀ R : Finset A, ∑ i with R ⊆ U i, w i = p^R.card)
    (Y : Finset A) {δ : ℝ} (hd : 0 ≤ δ) (room : 8 ≤ (Y.card : ℝ) * δ^2)
    (F : Finset Ω) (low : ∀ i ∈ F, ((Y ∩ U i).card : ℝ) ≤ Y.card * (p-δ)) :
    ∑ i ∈ F, w i ≤ 1/8 := by
  have yp : 0 < (Y.card : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg δ)
    linarith
  have h : (∑ i ∈ F, w i) * (8 * Y.card) ≤ Y.card := by
    rw [sum_mul]
    refine le_trans ?_ (count_variance w U total cov Y)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ F)
      (fun i _ _ => mul_nonneg (pos i) (sq_nonneg _)))
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pos i)
    calc
      _ ≤ ((Y.card : ℝ) * δ)^2 := by nlinarith [mul_le_mul_of_nonneg_right room yp.le]
      _ ≤ _ := by
        rw [← neg_sq (_ - _), neg_sub]
        exact pow_le_pow_left₀ (mul_nonneg yp.le hd) (by linarith [low i hi]) _
  apply le_of_mul_le_mul_right _ (show 0 < (8:ℝ) * Y.card by positivity)
  linarith

end Count

variable {S C K X V I : Type} {D : ℕ} [Fintype X] [DecidableEq X]
    (color : X → Fin 3) {t p : ℝ} (T : MixedTrial X (Fin D) t p)

theorem load_slots (M : Finset (Fin D ⊕ X)) :
    load (Slots.tag color) M none = (univ.filter fun i => Sum.inl i ∈ M).card := by
  symm
  apply card_bij (fun i _ => Sum.inl i)
  · exact fun i hi => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ e => Sum.inl.inj e
  · rintro (i|x) hx
    · exact ⟨i, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).2⟩,rfl⟩
    · have := (mem_filter.mp (mem_inter.mp hx).1).2
      contradiction

theorem load_color (M : Finset (Fin D ⊕ X)) (y : Fin 3) :
    load (Slots.tag color) M (some y) =
      ((univ.filter fun x => Sum.inr x ∈ M).filter fun x => color x = y).card := by
  symm
  apply card_bij (fun i _ => Sum.inr i)
  · intro i hi
    obtain ⟨h,e⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,congrArg some e⟩,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ e => Sum.inr.inj e
  · rintro (i|x) hx
    · have := (mem_filter.mp (mem_inter.mp hx).1).2
      contradiction
    · obtain ⟨h,e⟩ := mem_inter.mp hx
      exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e⟩,
        Option.some.inj (mem_filter.mp h).2⟩,rfl⟩

theorem dominates (M : Finset (Fin D ⊕ X)) {δ : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ)
    (slot_room : 8 ≤ (D:ℝ) * (p/2)^2)
    (site_room : ∀ y, 8 ≤ ((colorList color y).card : ℝ) * δ^2)
    (hs : (load (Slots.tag color) M none : ℝ) ≤ D * (p/2))
    (he : ∀ y, (load (Slots.tag color) M (some y) : ℝ) ≤
      (colorList color y).card * (t-δ)) :
    ∃ dom : Finset T.Ω, 1/2 ≤ ∑ w ∈ dom, T.w w ∧
      ∀ w ∈ dom, ∀ j, load (Slots.tag color) M j ≤ load (Slots.tag color) (trialLoss T w) j := by
  let low (j : Option (Fin 3)) := univ.filter fun w =>
    load (Slots.tag color) (trialLoss T w) j < load (Slots.tag color) M j
  have tail (j : Option (Fin 3)) : ∑ w ∈ low j, T.w w ≤ 1/8 := by
    cases j with
    | none =>
      have cov (A : Finset (Fin D)) : ∑ w with A ⊆ T.slots w, T.w w = p^A.card := by
        simpa using T.cover ∅ A
      apply count_tail T.w T.slots T.nonneg T.total cov univ
        (show 0 ≤ p/2 by positivity) (by simpa using slot_room)
      intro w hw
      have h := (mem_filter.mp hw).2
      rw [load_slots] at h
      have e : (univ.filter fun i => Sum.inl i ∈ trialLoss T w) = T.slots w := by
        ext; simp [trialLoss]
      rw [e] at h
      rw [univ_inter, card_univ, Fintype.card_fin, show p-p/2 = p/2 by ring]
      exact (Nat.cast_le.mpr h.le).trans hs
    | some y =>
      have cov (A : Finset X) : ∑ w with A ⊆ T.sites w, T.w w = t^A.card := by
        simpa using T.cover A ∅
      apply count_tail T.w T.sites T.nonneg T.total cov _ hd (site_room y)
      intro w hw
      have h := (mem_filter.mp hw).2
      rw [load_color] at h
      have e : ((univ.filter fun x => Sum.inr x ∈ trialLoss T w).filter
          fun x => color x = y) = colorList color y ∩ T.sites w := by
        ext; simp [trialLoss,colorList,and_comm]
      rw [e] at h
      exact (Nat.cast_le.mpr h.le).trans (he y)
  let bad := univ.biUnion low
  have b : ∑ w ∈ bad, T.w w ≤ 1/2 := by
    refine (menu_bound T.w T.nonneg univ low (fun j _ => tail j)).trans ?_
    norm_num
  refine ⟨univ \ bad, ?_, ?_⟩
  · rw [sum_sdiff_eq_sub (subset_univ _),T.total]
    linarith
  · intro w hw j
    exact le_of_not_gt fun h => (mem_sdiff.mp hw).2
      (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

def plainLayout (geo : Slots.Geo S C K (Fin 3)) (D : ℕ) :
    Placement.Layout S C K X (Fin D) where
  geo := geo
  color := color
  perm _ _ := Equiv.refl _
  preserve _ _ _ := rfl
  slot _ _ := Equiv.refl _

variable [Fintype V] [Fintype I] [Fintype C] [Fintype K]

/-- The per-presentation hypothesis of layout_gain for a unit whose four
physical lists are unspoiled. The exterior child rate is t + Δ. -/
theorem shuffle_unspoiled (geo : Slots.Geo S C K (Fin 3)) (child : Frame X (Fin D) V)
    (spl : X → I) (s L k : ℕ) {cost : ℕ} (E : Finset (K × X))
    (lost : Finset (C × Fin D)) (σ : S) (c : C) (f : Fin 3 → Finset I)
    (hf : f ∈ menu I cost) {Δ ε : ℝ} (R : MixedTrial X (Fin D) (t+Δ) p)
    (small : (∑ w with ¬child.Success s L k (R.sites w) (R.slots w), R.w w) ≤ ε)
    (ok : c ∉ spoiledUnits (plainLayout color geo D) σ (spoiledLists color E lost p t Δ))
    (split : ∀ y i, ((colorList color y).filter fun x => spl x = i).card *
      Fintype.card I ≤ 2*(colorList color y).card)
    (wide : 0 < Fintype.card I) (room : 4 * (cost:ℝ) ≤ Fintype.card I * (Δ/3))
    (hp : 0 ≤ p) (hd : 0 ≤ Δ)
    (slot_room : 8 ≤ (D:ℝ) * (p/2)^2)
    (site_room : ∀ y, 8 ≤ ((colorList color y).card : ℝ) * (Δ/3)^2) :
    ∑ _π ∈ shuffleBad geo color child spl s L k E lost σ c f,
      (1:ℝ) / Fintype.card (Shuffle D color) ≤ 2 * ε := by
  let M := rawLoss geo color spl E lost σ c f
  obtain ⟨hs,he⟩ := presentation_bounds (plainLayout color geo D) spl E lost σ c f hf
    ok split wide room
  have hs' : (load (Slots.tag color) M none : ℝ) ≤ D * (p/2) := by
    rw [load_slots]
    have eq : (univ.filter fun i => Sum.inl i ∈ M) =
        selectedLoss (plainLayout color geo D) lost σ c := by
      ext i
      simp only [M,rawLoss,selectedLoss,mem_filter,mem_univ,true_and,Sum.elim_inl]
      rfl
    rwa [eq]
  have he' (y : Fin 3) : (load (Slots.tag color) M (some y) : ℝ) ≤
      (colorList color y).card * (t+Δ-Δ/3) := by
    rw [load_color]
    have eq : (univ.filter fun x => Sum.inr x ∈ M) =
        presented (plainLayout color geo D) spl E σ c f := by
      ext x
      simp only [M,rawLoss,presented,mem_filter,mem_univ,true_and,Sum.elim_inr]
      rfl
    rw [eq,show t+Δ-Δ/3 = t+2*Δ/3 by ring]
    exact he y
  obtain ⟨dom,large,counts⟩ := dominates color R M hp (by positivity) slot_room site_room hs' he'
  exact shuffle_bound geo color child spl s L k E lost σ c f R small dom large counts

end
end AlonThree.Descent
