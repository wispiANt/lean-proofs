module

public import Many.Density
public import Many.Deficit
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Four independent disjoint tuples with unequal block sizes. There is no counterpart in the
common-bias package, which draws three sets from one row at a time.

A uniform disjoint tuple is the image of fixed disjoint blocks under a uniform permutation. -/

open Finset EMC
noncomputable section
namespace Unequal
variable {n : ℕ}

abbrev Pm (n : ℕ) := Equiv.Perm (Fin n)
def im (σ : Pm n) (X : Finset (Fin n)) : Finset (Fin n) := X.map σ.toEmbedding

@[simp] theorem mem_im {σ : Pm n} {X : Finset (Fin n)} {x : Fin n} :
    x ∈ im σ X ↔ σ.symm x ∈ X := mem_map_equiv
@[simp] theorem card_im (σ : Pm n) (X : Finset (Fin n)) : (im σ X).card = X.card := card_map _
theorem im_mul (π σ : Pm n) (X : Finset (Fin n)) : im (π*σ) X = im π (im σ X) := by
  ext x; rw [mem_im, mem_im, mem_im]; rfl
@[simp] theorem im_one (X : Finset (Fin n)) : im 1 X = X := by ext x; rw [mem_im]; rfl

theorem im_exists {X Y : Finset (Fin n)} (h : X.card = Y.card) : ∃ π : Pm n, im π X = Y := by
  classical
  let e : {x // x ∈ X} ≃ {x // x ∈ Y} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    rw [im, mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact e.extendSubtype_mem x hx
  · rw [card_im, h]

/-- Sum over a layer of a function is invariant under a permutation. -/
theorem layer_im (π : Pm n) (k : ℕ) (g : Finset (Fin n) → ℝ) :
    ∑ X ∈ layer k univ, g (im π X) = ∑ X ∈ layer k univ, g X := by
  apply sum_bij' (fun X _ => im π X) (fun X _ => im π⁻¹ X)
  · intro X hx; simpa [layer, mem_powersetCard] using hx
  · intro X hx; simpa [layer, mem_powersetCard] using hx
  · intro X _; rw [← im_mul]; simp
  · intro X _; rw [← im_mul]; simp
  · intro X _; rfl

/-- The image of a fixed block is uniform on its layer. -/
theorem uniform {B : Finset (Fin n)} {k : ℕ} (hB : B.card = k) (g : Finset (Fin n) → ℝ) :
    (n.choose k : ℝ) * ∑ σ : Pm n, g (im σ B) =
      (Fintype.card (Pm n) : ℝ) * ∑ X ∈ layer k univ, g X := by
  have same (X) (hX : X ∈ layer k (univ : Finset (Fin n))) :
      ∑ σ : Pm n, g (im σ X) = ∑ σ : Pm n, g (im σ B) := by
    obtain ⟨π, rfl⟩ := im_exists (hB.trans (mem_powersetCard.mp hX).2.symm)
    simp_rw [← im_mul]
    exact Fintype.sum_equiv (Equiv.mulRight π) _ _ fun _ => rfl
  have s : ∑ X ∈ layer k (univ : Finset (Fin n)), ∑ σ : Pm n, g (im σ X) =
      (n.choose k : ℝ) * ∑ σ : Pm n, g (im σ B) := by
    rw [sum_congr rfl same, sum_const, nsmul_eq_mul, card_powersetCard, card_fin]
  rw [← s, sum_comm]
  simp_rw [layer_im]
  rw [sum_const, nsmul_eq_mul, card_univ]

/-- Every point is covered by a random image with the expected frequency. -/
theorem point (C : Finset (Fin n)) (x : Fin n) :
    (n:ℝ) * ∑ σ : Pm n, (if x ∈ im σ C then (1:ℝ) else 0) = Fintype.card (Pm n) * C.card := by
  have same (y : Fin n) : ∑ σ : Pm n, (if y ∈ im σ C then (1:ℝ) else 0) =
      ∑ σ : Pm n, (if x ∈ im σ C then (1:ℝ) else 0) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap y x)) _ _ fun σ => ?_
    have : (x ∈ im ((Equiv.swap y x)*σ) C) ↔ y ∈ im σ C := by
      rw [im_mul, mem_im]; simp
    simp only [Equiv.coe_mulLeft, this]
  have s : ∑ y : Fin n, ∑ σ : Pm n, (if y ∈ im σ C then (1:ℝ) else 0) =
      (n:ℝ) * ∑ σ : Pm n, (if x ∈ im σ C then (1:ℝ) else 0) := by
    rw [sum_congr rfl fun y _ => same y, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [← s, sum_comm]
  have (σ : Pm n) : ∑ y : Fin n, (if y ∈ im σ C then (1:ℝ) else 0) = C.card := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, card_im]
  simp_rw [this]
  rw [sum_const, nsmul_eq_mul, card_univ]

theorem blocks {ι : Type*} [DecidableEq ι] (J : Finset ι) (k : ι → ℕ) (h : ∑ j ∈ J, k j ≤ n) :
    ∃ B : ι → Finset (Fin n), (∀ j ∈ J, (B j).card = k j) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j)) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert i J hi ih =>
    rw [sum_insert hi] at h
    obtain ⟨B, hB, hd⟩ := ih (by omega)
    have le : (J.biUnion B).card ≤ ∑ j ∈ J, k j := card_biUnion_le.trans (sum_le_sum fun j hj => (hB j hj).le)
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (s := (J.biUnion B)ᶜ) (n := k i) (by
      rw [card_compl, Fintype.card_fin]; omega)
    have dis (j) (hj : j ∈ J) : Disjoint T (B j) := disjoint_left.mpr fun x hx hy =>
      mem_compl.mp (hT hx) (mem_biUnion.mpr ⟨j, hj, hy⟩)
    have ne {j} (hj : j ∈ J) : j ≠ i := by rintro rfl; exact hi hj
    refine ⟨Function.update B i T, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hc
      · rw [Function.update_of_ne (ne hj)]; exact hB j hj
    · intro a ha b hb hab
      rcases mem_insert.mp ha with ea | ha' <;> rcases mem_insert.mp hb with eb | hb'
      · exact (hab (ea.trans eb.symm)).elim
      · rw [ea, Function.update_self, Function.update_of_ne (ne hb')]; exact dis b hb'
      · rw [eb, Function.update_self, Function.update_of_ne (ne ha')]; exact (dis a ha').symm
      · rw [Function.update_of_ne (ne ha'), Function.update_of_ne (ne hb')]
        exact hd a ha' b hb' hab

/-- The part of the ground set avoided by four images of `C`'s complement. -/
def rest (C : Finset (Fin n)) (ω : Fin 4 → Pm n) : Finset (Fin n) :=
  univ.filter fun x => ∀ i, x ∈ im (ω i) C

theorem rest_mul (C : Finset (Fin n)) (π : Pm n) (ω : Fin 4 → Pm n) :
    rest C (fun i => π * ω i) = im π (rest C ω) := by
  ext x; simp [rest, im_mul]

theorem mean_rest (C : Finset (Fin n)) :
    (n:ℝ)^4 * ∑ ω : Fin 4 → Pm n, ((rest C ω).card : ℝ) =
      n * ((Fintype.card (Pm n) : ℝ) * C.card)^4 := by
  have e (ω : Fin 4 → Pm n) : ((rest C ω).card : ℝ) =
      ∑ x : Fin n, ∏ i, (if x ∈ im (ω i) C then (1:ℝ) else 0) := by
    unfold rest
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [prod_ite_zero]; simp
  simp_rw [e]
  rw [sum_comm, mul_sum]
  have p (x : Fin n) : (n:ℝ)^4 * ∑ ω : Fin 4 → Pm n, ∏ i, (if x ∈ im (ω i) C then (1:ℝ) else 0) =
      ((Fintype.card (Pm n) : ℝ) * C.card)^4 := by
    rw [← Fintype.sum_pow (fun σ : Pm n => if x ∈ im σ C then (1:ℝ) else 0) 4, ← mul_pow, point]
  simp_rw [p]
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]

/-- Joint bound before conditioning: the success probability times the density of extras is at
most the fourth power of the chance that one tuple contains a missing set. -/
theorem joint (C : Finset (Fin n)) (E : Finset (Finset (Fin n))) (l : ℕ) (b : Pm n → ℝ)
    (hb : ∀ σ, 0 ≤ b σ)
    (hE : ∀ H ∈ layer l univ ∩ E, ∀ σ, H ⊆ im σ C → 1 ≤ b σ) :
    (∑ ω : Fin 4 → Pm n, if l ≤ (rest C ω).card then (1:ℝ) else 0) *
      ((layer l univ ∩ E).card : ℝ) ≤ n.choose l * (∑ σ, b σ)^4 := by
  let L := layer l (univ : Finset (Fin n))
  let ψ := fun (H : Finset (Fin n)) => ∑ ω : Fin 4 → Pm n,
    if H ⊆ rest C ω then (1:ℝ)/((rest C ω).card.choose l) else 0
  have inv (π : Pm n) (H) : ψ (im π H) = ψ H := by
    symm
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin 4 => Equiv.mulLeft π) _ _ fun ω => ?_
    have e : (Equiv.piCongrRight fun _ : Fin 4 => Equiv.mulLeft π) ω = fun i => π * ω i := rfl
    rw [e, rest_mul, card_im]
    have : im π H ⊆ im π (rest C ω) ↔ H ⊆ rest C ω := map_subset_map
    simp only [this]
  have total : ∑ H ∈ L, ψ H = ∑ ω : Fin 4 → Pm n, if l ≤ (rest C ω).card then (1:ℝ) else 0 := by
    unfold ψ
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    have f : L.filter (fun H => H ⊆ rest C ω) = (rest C ω).powersetCard l := by
      ext H; simp [L, layer, mem_powersetCard, and_comm]
    rw [← sum_filter, f, sum_const, card_powersetCard, nsmul_eq_mul]
    split
    · next h => rw [mul_one_div, div_self]; exact_mod_cast (Nat.choose_pos h).ne'
    · next h => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have ex : ((n.choose l : ℕ) : ℝ) * ∑ H ∈ L ∩ E, ψ H = ((L ∩ E).card : ℝ) * ∑ H ∈ L, ψ H := by
    have s (H) (hH : H ∈ L) : ((n.choose l : ℕ) : ℝ) * ψ H = ∑ Y ∈ L, ψ Y := by
      have : ∀ Y ∈ L, ψ Y = ψ H := fun Y hY => by
        obtain ⟨π, rfl⟩ := im_exists ((mem_powersetCard.mp hH).2.trans (mem_powersetCard.mp hY).2.symm)
        exact inv π H
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, card_powersetCard, card_fin]
    rw [mul_sum, sum_congr rfl fun H hH => s H (mem_inter.mp hH).1, sum_const, nsmul_eq_mul]
  rw [← total, mul_comm, ← ex]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Fintype.sum_pow, show ∑ H ∈ L ∩ E, ψ H = ∑ ω : Fin 4 → Pm n, ∑ H ∈ L ∩ E,
    if H ⊆ rest C ω then (1:ℝ)/((rest C ω).card.choose l) else 0 from sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have pn : 0 ≤ ∏ i, b (ω i) := prod_nonneg fun i _ => hb _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  let T := (L ∩ E).filter fun H => H ⊆ rest C ω
  change (T.card:ℝ) * _ ≤ _
  rcases T.eq_empty_or_nonempty with e | ⟨H, hH⟩
  · simpa [e] using pn
  obtain ⟨hL, hs⟩ := mem_filter.mp hH
  have one : 1 ≤ ∏ i, b (ω i) := by
    have : ∏ _i : Fin 4, (1:ℝ) ≤ ∏ i, b (ω i) := prod_le_prod₀ (fun _ _ => zero_le_one)
      fun i _ => hE H hL _ fun x hx => (mem_filter.mp (hs hx)).2 i
    simpa using this
  refine le_trans ?_ one
  have c : T.card ≤ (rest C ω).card.choose l := by
    rw [← card_powersetCard]
    apply card_le_card
    intro X hX
    obtain ⟨h1, h2⟩ := mem_filter.mp hX
    exact mem_powersetCard.mpr ⟨h2, (mem_powersetCard.mp (mem_inter.mp h1).1).2⟩
  have hp : 0 < (rest C ω).card.choose l := lt_of_lt_of_le (card_pos.mpr ⟨H, hH⟩) c
  rw [mul_one_div, div_le_one (by exact_mod_cast hp)]
  exact_mod_cast c

/-- Four disjoint tuples of unequal sizes: extras are controlled by the fourth power of the
total missing density of the other rows. -/
theorem tuple_transfer {ι : Type*} [DecidableEq ι] (J : Finset ι) (k : ι → ℕ)
    (F : ι → Finset (Finset (Fin n))) (E : Finset (Finset (Fin n))) (l : ℕ) (hn : 0 < n)
    (hk : ∑ j ∈ J, k j ≤ n) (hl : l ≤ n)
    (hE : ∀ H ∈ E, H.card = l → ∀ X : ι → Finset (Fin n),
      (∀ j ∈ J, X j ∈ F j ∧ (X j).card = k j ∧ Disjoint (X j) H) →
      ¬ (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (X i) (X j))) :
    ((1-(∑ j ∈ J, (k j:ℝ))/n)^4 - l/n) * ((ThreeWise.count E l : ℝ)/n.choose l) ≤
      (1-(l:ℝ)/n) * (∑ j ∈ J, ThreeWise.missing (F j) (k j))^4 := by
  obtain ⟨B, hB, hd⟩ := blocks (n := n) J k hk
  let C := (J.biUnion B)ᶜ
  have cU : (J.biUnion B).card = ∑ j ∈ J, k j := by
    rw [card_biUnion hd]; exact sum_congr rfl hB
  have cC : (C.card:ℝ) = n - ∑ j ∈ J, (k j:ℝ) := by
    unfold C
    rw [card_compl, Fintype.card_fin, cU, Nat.cast_sub hk]; push_cast; rfl
  let N : ℝ := Fintype.card (Pm n)
  have Np : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  let D := ∑ j ∈ J, ThreeWise.missing (F j) (k j)
  let b : Pm n → ℝ := fun σ => ∑ j ∈ J, if im σ (B j) ∈ F j then 0 else 1
  have bn (σ) : 0 ≤ b σ := sum_nonneg fun j _ => by split <;> norm_num
  have sb : ∑ σ, b σ = N*D := by
    unfold b D
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have kn : k j ≤ n := (single_le_sum (fun _ _ => Nat.zero_le _) hj).trans hk
    have cp : (0:ℝ) < n.choose (k j) := by exact_mod_cast Nat.choose_pos kn
    apply mul_left_cancel₀ cp.ne'
    rw [uniform (hB j hj) (fun X => if X ∈ F j then (0:ℝ) else 1)]
    have s : ∑ X ∈ layer (k j) (univ : Finset (Fin n)), (if X ∈ F j then (0:ℝ) else 1) =
        n.choose (k j) - ThreeWise.count (F j) (k j) := by
      have : ∀ X ∈ layer (k j) (univ : Finset (Fin n)), (if X ∈ F j then (0:ℝ) else 1) =
          1 - if X ∈ F j then 1 else 0 := fun X _ => by split <;> norm_num
      rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
        card_powersetCard, card_fin, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [s]
    unfold ThreeWise.missing
    change N*_ = _
    field_simp
  have jt := joint C E l b bn (by
    intro H hH σ hs
    obtain ⟨h1, h2⟩ := mem_inter.mp hH
    by_contra! lt
    have all (j) (hj : j ∈ J) : im σ (B j) ∈ F j := by
      by_contra hno
      have := single_le_sum (f := fun j => if im σ (B j) ∈ F j then (0:ℝ) else 1)
        (fun j _ => by split <;> norm_num) hj
      simp only [ite_eq_right hno] at this
      exact lt.not_ge this
    refine hE H h2 (mem_powersetCard.mp h1).2 (fun j => im σ (B j)) (fun j hj =>
      ⟨all j hj, by rw [card_im, hB j hj], ?_⟩) ?_
    · refine disjoint_left.mpr fun x hx hy => ?_
      have := mem_im.mp (hs hy)
      exact mem_compl.mp this (mem_biUnion.mpr ⟨j, hj, mem_im.mp hx⟩)
    · intro i hi j hj hij
      exact disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp (hd i hi j hj hij) (mem_im.mp hx) (mem_im.mp hy))
  rw [sb] at jt
  let G := ∑ ω : Fin 4 → Pm n, if l ≤ (rest C ω).card then (1:ℝ) else 0
  have cardΩ : (Fintype.card (Fin 4 → Pm n) : ℝ) = N^4 := by
    unfold N; rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have np : (0:ℝ) < n := by exact_mod_cast hn
  -- Markov step: `|rest| ≤ l + (n-l) 1[l ≤ |rest|]`
  have mk : ∑ ω : Fin 4 → Pm n, ((rest C ω).card : ℝ) ≤ l*N^4 + (n-l)*G := by
    have (ω : Fin 4 → Pm n) : ((rest C ω).card : ℝ) ≤
        l + (n-l)*(if l ≤ (rest C ω).card then (1:ℝ) else 0) := by
      split
      · have := card_finset_fin_le (rest C ω)
        have : ((rest C ω).card:ℝ) ≤ n := by exact_mod_cast this
        linarith
      · next h =>
        have : ((rest C ω).card:ℝ) ≤ l := by exact_mod_cast (by omega : (rest C ω).card ≤ l)
        linarith
    apply (sum_le_sum fun ω _ => this ω).trans_eq
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, cardΩ, ← mul_sum]
    ring
  have mean := mean_rest C
  rw [cC] at mean
  change _ = n*(N*_)^4 at mean
  let S := (∑ j ∈ J, (k j:ℝ))/n
  have eS : (n:ℝ) - ∑ j ∈ J, (k j:ℝ) = n*(1-S) := by unfold S; field_simp
  rw [eS] at mean
  have mean' : ∑ ω : Fin 4 → Pm n, ((rest C ω).card : ℝ) = n*N^4*(1-S)^4 := by
    apply mul_left_cancel₀ (pow_pos np 4).ne'
    rw [mean]; ring
  rw [mean'] at mk
  have cp : (0:ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hl
  let c : ℝ := (ThreeWise.count E l : ℝ)/n.choose l
  have cn : 0 ≤ c := by unfold c; positivity
  have ec : ((layer l univ ∩ E).card : ℝ) = n.choose l * c := by
    unfold c; rw [mul_div_cancel₀ _ cp.ne']; rfl
  rw [ec] at jt
  change G*_ ≤ _ at jt
  have jt' : G*c ≤ (N*D)^4 := by
    apply le_of_mul_le_mul_left _ cp
    linarith
  change ((1-S)^4 - l/n)*c ≤ (1-(l:ℝ)/n)*D^4
  have nl : (0:ℝ) ≤ n-l := sub_nonneg.mpr (by exact_mod_cast hl)
  apply le_of_mul_le_mul_left _ (mul_pos np (pow_pos Np 4))
  have a1 := mul_le_mul_of_nonneg_right mk cn
  have a2 := mul_le_mul_of_nonneg_left jt' nl
  have e1 : n*N^4*(((1-S)^4 - l/n)*c) = (n*N^4*(1-S)^4)*c - l*N^4*c := by field_simp
  have e2 : n*N^4*((1-(l:ℝ)/n)*D^4) = (n-l)*(N*D)^4 := by field_simp
  rw [e1, e2]
  linarith

/-- Transfer for a union-bounded tuple of rows with arbitrary unequal caps. -/
theorem row_transfer {r : ℕ} {G : Fin r → EF.Family n} {K : Fin r → ℕ} (i : Fin r) (s : ℕ)
    (hs : 0 < s) (hl : K i+s ≤ n) (hk : ∑ j ∈ univ.erase i, K j ≤ n)
    (hu : EF.UnionBound (∑ j, K j) G) :
    ((1-(∑ j ∈ univ.erase i, (K j:ℝ))/n)^4 - ((K i+s:ℕ):ℝ)/n) *
        ((ThreeWise.count (G i) (K i+s) : ℝ)/n.choose (K i+s)) ≤
      (1-((K i+s:ℕ):ℝ)/n) * (ThreeWise.General.others G K i)^4 := by
  apply tuple_transfer (univ.erase i) K G (G i) (K i+s) (by omega) hk hl
  intro H hH hc X hX hd
  let Y := Function.update X i H
  have ne {j} (hj : j ∈ univ.erase i) : j ≠ i := (mem_erase.mp hj).1
  have hY (j) : Y j ∈ G j := by
    by_cases h : j = i
    · subst j; simpa [Y] using hH
    simpa [Y, h] using (hX j (mem_erase.mpr ⟨h, mem_univ _⟩)).1
  have dis : ∀ a ∈ (univ : Finset (Fin r)), ∀ b ∈ (univ : Finset (Fin r)), a ≠ b →
      Disjoint (Y a) (Y b) := by
    intro a _ b _ hab
    by_cases ha : a = i
    · subst a
      have hb : b ∈ univ.erase i := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
      simpa [Y, hab.symm] using (hX b hb).2.2.symm
    by_cases hb : b = i
    · subst b
      simpa [Y, ha] using (hX a (mem_erase.mpr ⟨ha, mem_univ _⟩)).2.2
    simpa [Y, ha, hb] using hd a (mem_erase.mpr ⟨ha, mem_univ _⟩) b (mem_erase.mpr ⟨hb, mem_univ _⟩) hab
  have u := hu Y hY
  rw [card_biUnion dis, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ K (mem_univ i)] at u
  have e : ∑ j ∈ univ.erase i, (Y j).card = ∑ j ∈ univ.erase i, K j :=
    sum_congr rfl fun j hj => by simp [Y, ne hj, (hX j hj).2.1]
  rw [e] at u
  simp only [Y, Function.update_self, hc] at u
  omega

end Unequal
