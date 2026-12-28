module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic
public import Joined.Window.Statements

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- The permutation argument from earlier work on this problem, specialized to one part. -/
private theorem relabel_disjoint {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (A B : ι → Finset α)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : ∀ i, (A i).card = (B i).card) :
    ∃ π : Equiv.Perm α, ∀ i, π • A i = B i := by
  classical
  have colour (D : ι → Finset α) (hD : ∀ i j, i ≠ j → Disjoint (D i) (D j)) :
      ∃ c : α → Option ι, ∀ x i, c x = some i ↔ x ∈ D i := by
    refine ⟨fun x => if h : ∃ i, x ∈ D i then some h.choose else none, fun x i => ?_⟩
    by_cases h : ∃ i, x ∈ D i
    · simp only [h, dite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact h.choose_spec
      · intro hx
        by_contra hne
        exact disjoint_left.mp (hD _ _ hne) h.choose_spec hx
    · simp only [h, dite_false, reduceCtorEq, false_iff]
      exact fun hx => h ⟨i, hx⟩
  obtain ⟨c, hAc⟩ := colour A hA
  obtain ⟨d, hBd⟩ := colour B hB
  have hsome (i : ι) : (univ.filter fun x => c x = some i).card =
      (univ.filter fun x => d x = some i).card := by
    have hleft : (univ.filter fun x => c x = some i) = A i := by ext; simp [hAc]
    have hright : (univ.filter fun x => d x = some i) = B i := by ext; simp [hBd]
    rw [hleft, hright, hc]
  have htotal (v : α → Option ι) : (univ : Finset α).card =
      (univ.filter fun x => v x = none).card + ∑ i, (univ.filter fun x => v x = some i).card := by
    rw [card_eq_sum_card_fiberwise (f := v) (t := univ) (fun _ _ => by simp), Fintype.sum_option]
  have hcounts : ∀ t, (univ.filter fun x => c x = t).card =
      (univ.filter fun x => d x = t).card := by
    intro t
    cases t with
    | some i => exact hsome i
    | none =>
      have h := htotal c
      rw [sum_congr rfl (fun i _ => hsome i)] at h
      have h' := htotal d
      omega
  have ef (t : Option ι) : Nonempty ({x // c x = t} ≃ {x // d x = t}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype, hcounts]
  let π := Equiv.ofFiberEquiv (fun t => (ef t).some)
  have hπ : ∀ x, d (π x) = c x := fun x => Equiv.ofFiberEquiv_map _ x
  refine ⟨π, fun i => ?_⟩
  ext x
  change x ∈ (A i).image π ↔ x ∈ B i
  rw [mem_image, ← hBd]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hπ, hAc]
    exact hy
  · intro hx
    refine ⟨π.symm x, ?_, π.apply_symm_apply x⟩
    rw [← hAc, ← hπ, π.apply_symm_apply]
    exact hx

/-- Uniform average on an orbit. Adapted from earlier work on this problem. -/
private theorem perm_orbit {α X : Type*} [Fintype α] [DecidableEq α]
    [MulAction (Equiv.Perm α) X] {O : Finset X} {a : X}
    (ha : a ∈ O) (hO : ∀ σ : Equiv.Perm α, ∀ x ∈ O, σ • x ∈ O)
    (ht : ∀ x ∈ O, ∃ π : Equiv.Perm α, π • a = x) (f : X → ℝ) :
    (𝔼 σ : Equiv.Perm α, f (σ • a)) = 𝔼 x ∈ O, f x := by
  have hinv (x : X) (hx : x ∈ O) :
      (𝔼 σ : Equiv.Perm α, f (σ • x)) = 𝔼 σ : Equiv.Perm α, f (σ • a) := by
    obtain ⟨π, rfl⟩ := ht x hx
    exact Fintype.expect_equiv
      (Equiv.mulRight π) _ _ (fun σ => (congrArg f (mul_smul σ π a)).symm)
  have hperm (σ : Equiv.Perm α) : (𝔼 x ∈ O, f (σ • x)) = 𝔼 x ∈ O, f x :=
    expect_bij' (fun x _ => σ • x) (fun x _ => σ⁻¹ • x)
      (fun x hx => hO σ x hx) (fun x hx => hO σ⁻¹ x hx)
      (fun x _ => inv_smul_smul σ x) (fun x _ => smul_inv_smul σ x)
      (fun _ _ => rfl)
  calc
    _ = 𝔼 x ∈ O, 𝔼 σ : Equiv.Perm α, f (σ • x) := by
      rw [expect_congr rfl hinv, expect_const ⟨a, ha⟩]
    _ = 𝔼 σ : Equiv.Perm α, 𝔼 x ∈ O, f (σ • x) := expect_comm _ _ _
    _ = _ := by simp_rw [hperm, Fintype.expect_const]

private theorem slice_smul {n k : ℕ} {X : Row n} (hX : X ∈ slice n k)
    (π : Equiv.Perm (Fin n)) : π • X ∈ slice n k := by
  refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
  change (X.image π).card = k
  rw [card_image_of_injective _ π.injective, (mem_powersetCard.mp hX).2]

/-- Two sets of equal size differ by a permutation. -/
theorem relabel_row {n : ℕ} {A B : Row n} (h : A.card = B.card) :
    ∃ π : Equiv.Perm (Fin n), π • A = B := by
  obtain ⟨π, hπ⟩ := relabel_disjoint (fun _ : Unit => A) (fun _ : Unit => B)
    (fun i j hn => (hn (Subsingleton.elim i j)).elim)
    (fun i j hn => (hn (Subsingleton.elim i j)).elim) (fun _ => h)
  exact ⟨π, hπ ()⟩

/-- Equally sized subrows in a fixed pool are related by a relabeling
that preserves the pool. -/
theorem relabel_inside_pool {n : ℕ} {A B U : Row n}
    (hA : A ⊆ U) (hB : B ⊆ U) (hc : A.card = B.card) :
    ∃ π : Equiv.Perm (Fin n), π • A = B ∧ π • U = U := by
  let r (X : Row n) (u : Bool) := if u then X else U \ X
  have hd (X : Row n) : ∀ i j, i ≠ j → Disjoint (r X i) (r X j) := by
    intro i j hij
    cases i <;> cases j <;> simp_all [r, disjoint_comm, disjoint_sdiff_self_right]
  have hr : ∀ i, (r A i).card = (r B i).card := by
    intro i
    cases i
    · simp [r, card_sdiff_of_subset hA, card_sdiff_of_subset hB, hc]
    · exact hc
  obtain ⟨π, hπ⟩ := relabel_disjoint (r A) (r B) (hd A) (hd B) hr
  have hleft : π • A = B := hπ true
  have hright : π • (U \ A) = U \ B := hπ false
  refine ⟨π, hleft, ?_⟩
  have hu : A ∪ (U \ A) = U := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx, hA hx]
    · simp [hx]
  have hv : B ∪ (U \ B) = U := by
    ext x
    by_cases hx : x ∈ B
    · simp [hx, hB hx]
    · simp [hx]
  calc
    π • U = π • (A ∪ (U \ A)) := congrArg (π • ·) hu.symm
    _ = π • A ∪ π • (U \ A) := by
      change (A ∪ (U \ A)).image π = A.image π ∪ (U \ A).image π
      exact image_union _ _
    _ = _ := by rw [hleft, hright, hv]

theorem relabel_disjointRows {n k b : ℕ} {A : Fin b → Row n}
    (hA : A ∈ disjointRows n k b) (π : Equiv.Perm (Fin n)) :
    π • A ∈ disjointRows n k b := by
  classical
  obtain ⟨hcard, hd⟩ := (mem_filter.mp hA).2
  refine mem_filter.mpr ⟨mem_univ _, fun i => slice_smul (hcard i) π, ?_⟩
  intro i j hij
  change Disjoint ((A i).image π) ((A j).image π)
  exact (disjoint_image π.injective).mpr (hd i j hij)

/-- A fixed list of disjoint rows, uniformly relabeled on the part, gives
the uniform ordered disjoint-row law. -/
theorem uniform_permuted_rows {n k b : ℕ} {A : Fin b → Row n}
    (hA : A ∈ disjointRows n k b) (f : (Fin b → Row n) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • A)) = 𝔼 X ∈ disjointRows n k b, f X := by
  classical
  apply perm_orbit hA (fun π _ hX => relabel_disjointRows hX π) _ f
  intro X hX
  obtain ⟨hAc, hAd⟩ := (mem_filter.mp hA).2
  obtain ⟨hXc, hXd⟩ := (mem_filter.mp hX).2
  obtain ⟨π, hπ⟩ := relabel_disjoint A X hAd hXd
    (fun i => (mem_powersetCard.mp (hAc i)).2.trans (mem_powersetCard.mp (hXc i)).2.symm)
  exact ⟨π, funext hπ⟩

/-- A single fixed row under a uniform permutation is a uniform slice draw. -/
theorem uniform_permuted_row {n k : ℕ} {A : Row n} (hA : A ∈ slice n k)
    (f : Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • A)) = 𝔼 X ∈ slice n k, f X := by
  apply perm_orbit hA (fun π _ hX => slice_smul hX π) _ f
  intro X hX
  obtain ⟨π, hπ⟩ := relabel_disjoint (fun _ : Unit => A) (fun _ : Unit => X)
    (fun i j hn => (hn (Subsingleton.elim i j)).elim)
    (fun i j hn => (hn (Subsingleton.elim i j)).elim)
    (fun _ => (mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hX).2.symm)
  exact ⟨π, hπ ()⟩

/-- Two rows of one part under the same permutation have the uniform
ordered disjoint-pair law. -/
theorem uniform_permuted_pair {n k l : ℕ} {A B : Row n}
    (hA : A ∈ slice n k) (hB : B ∈ slice n l) (hAB : Disjoint A B)
    (f : Row n × Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • A, π • B)) =
      𝔼 XY ∈ (slice n k ×ˢ slice n l).filter (fun XY => Disjoint XY.1 XY.2), f XY := by
  classical
  have ha : (A, B) ∈ (slice n k ×ˢ slice n l).filter (fun XY => Disjoint XY.1 XY.2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hA, hB⟩, hAB⟩
  apply perm_orbit ha _ _ f
  · intro π X hX
    obtain ⟨hcards, hd⟩ := mem_filter.mp hX
    obtain ⟨hX1, hX2⟩ := mem_product.mp hcards
    refine mem_filter.mpr ⟨mem_product.mpr ⟨slice_smul hX1 π, slice_smul hX2 π⟩, ?_⟩
    change Disjoint (X.1.image π) (X.2.image π)
    exact (disjoint_image π.injective).mpr hd
  · intro X hX
    obtain ⟨hcards, hd⟩ := mem_filter.mp hX
    obtain ⟨hX1, hX2⟩ := mem_product.mp hcards
    let r (P : Row n × Row n) (u : Bool) := if u then P.1 else P.2
    have hr (P : Row n × Row n) (h : Disjoint P.1 P.2) :
        ∀ i j, i ≠ j → Disjoint (r P i) (r P j) := by
      intro i j hij
      cases i <;> cases j <;> simp_all [r, disjoint_comm]
    have hc : ∀ i, (r (A, B) i).card = (r X i).card := by
      intro i
      cases i
      · exact (mem_powersetCard.mp hB).2.trans (mem_powersetCard.mp hX2).2.symm
      · exact (mem_powersetCard.mp hA).2.trans (mem_powersetCard.mp hX1).2.symm
    obtain ⟨π, hπ⟩ := relabel_disjoint _ _ (hr _ hAB) (hr _ hd) hc
    exact ⟨π, Prod.ext (hπ true) (hπ false)⟩

/-- Uniformly assigning labels to the positions of a marked design and
a pool gives the uniform joint law with the prescribed occupancy. -/
theorem uniform_permuted_occupancy_pair {n k l i : ℕ} {A B : Row n}
    (hA : A ∈ slice n k) (hB : B ∈ slice n l) (hi : (A ∩ B).card = i)
    (f : Row n × Row n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), f (π • A, π • B)) =
      𝔼 XY ∈ (slice n k ×ˢ slice n l).filter (fun XY => (XY.1 ∩ XY.2).card = i), f XY := by
  classical
  have ha : (A, B) ∈ (slice n k ×ˢ slice n l).filter (fun XY => (XY.1 ∩ XY.2).card = i) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hA,hB⟩,hi⟩
  apply perm_orbit ha _ _ f
  · intro π X hX
    obtain ⟨hc, h⟩ := mem_filter.mp hX
    obtain ⟨hX₁,hX₂⟩ := mem_product.mp hc
    refine mem_filter.mpr ⟨mem_product.mpr ⟨slice_smul hX₁ π,slice_smul hX₂ π⟩,?_⟩
    change (X.1.image π ∩ X.2.image π).card = i
    rw [← image_inter _ _ π.injective, card_image_of_injective _ π.injective, h]
  · intro X hX
    obtain ⟨hc, h⟩ := mem_filter.mp hX
    obtain ⟨hX₁,hX₂⟩ := mem_product.mp hc
    let r (P : Row n × Row n) (j : Fin 3) :=
      if j = 0 then P.1 \ P.2 else if j = 1 then P.1 ∩ P.2 else P.2 \ P.1
    have hr (P : Row n × Row n) : ∀ j l, j ≠ l → Disjoint (r P j) (r P l) := by
      intro j l hjl
      fin_cases j <;> fin_cases l <;> simp_all [r] <;> grind [disjoint_left]
    have hA' := (mem_powersetCard.mp hA).2
    have hB' := (mem_powersetCard.mp hB).2
    have hX₁' := (mem_powersetCard.mp hX₁).2
    have hX₂' := (mem_powersetCard.mp hX₂).2
    have hc' : ∀ j, (r (A,B) j).card = (r X j).card := by
      intro j
      fin_cases j <;> norm_num [r]
      · have h₁ := card_sdiff_add_card_inter A B
        have h₂ := card_sdiff_add_card_inter X.1 X.2
        omega
      · exact hi.trans h.symm
      · have h₁ := card_sdiff_add_card_inter B A
        have h₂ := card_sdiff_add_card_inter X.2 X.1
        rw [inter_comm B A] at h₁
        rw [inter_comm X.2 X.1] at h₂
        omega
    obtain ⟨π,hπ⟩ := relabel_disjoint _ _ (hr (A,B)) (hr X) hc'
    have hs₀ : (A \ B).image π = X.1 \ X.2 := by
      change π • (A \ B) = X.1 \ X.2
      simpa [r] using hπ 0
    have hs₁ : (A ∩ B).image π = X.1 ∩ X.2 := by
      change π • (A ∩ B) = X.1 ∩ X.2
      simpa [r] using hπ 1
    have hs₂ : (B \ A).image π = X.2 \ X.1 := by
      change π • (B \ A) = X.2 \ X.1
      simpa [r] using hπ 2
    refine ⟨π, Prod.ext ?_ ?_⟩
    · change A.image π = X.1
      conv_lhs => rw [← sdiff_union_inter A B, image_union, hs₀, hs₁, sdiff_union_inter]
    · change B.image π = X.2
      conv_lhs => rw [← sdiff_union_inter B A, image_union, hs₂, inter_comm B A, hs₁,
        inter_comm X.1 X.2, sdiff_union_inter]

end WindowTree
