module

public import Joined.PartitionInterface
public import Joined.TraceUniform

@[expose] public section

open Finset LastStretch
open scoped BigOperators

namespace WindowCompare

open Window

theorem partition_unmap_replace {n : ℕ} (e : Fin n ↪ ℕ) (P : Finset ℕ) (i j : Fin n) :
    partitionUnmap e (insert (e j) (P.erase (e i))) =
      insert j ((partitionUnmap e P).erase i) := by
  ext x
  simp [partitionUnmap]

theorem partition_deg_mask {V : Finset ℕ} {k x : ℕ} (hk : 0 < k) (hV : k ≤ V.card) (hx : x ∈ V)
    (f : Finset ℕ → ℝ) :
    avg V k (fun A => if x ∈ A then f A else 0) = ((k : ℝ)/V.card) * deg V k f x := by
  have h := avg_split (a := k-1) hx
    (show k-1+1 ≤ V.card by rwa [Nat.sub_add_cancel hk])
    (fun A => if x ∈ A then f A else 0)
  rw [Nat.sub_add_cancel hk, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel] at h
  have he : avg (V.erase x) k (fun A => if x ∈ A then f A else 0) = 0 := by
    rw [avg_congr (g := fun _ => 0)]
    · simp [avg]
    · exact fun A hA _ => ite_eq_right (fun h => (mem_erase.mp (hA h)).1 rfl)
  simpa only [mem_insert_self, ite_true, he, mul_zero, add_zero, deg] using h

theorem partition_product_deg_mask {V W : Finset ℕ} {k l x : ℕ} (hk : 0 < k)
    (hV : k ≤ V.card) (hx : x ∈ V) (F : Finset ℕ → Finset ℕ → ℝ) :
    partitionMean V W k l (fun A B => if x ∈ A then F A B else 0) =
      ((k : ℝ)/V.card) * deg V k (partitionFirstMarginal W l F) x := by
  unfold partitionMean
  rw [avg_congr (g := fun A => if x ∈ A then avg W l (F A) else 0)]
  · exact partition_deg_mask hk hV hx _
  · intro A _ _
    by_cases h : x ∈ A
    · simp [h]
    · simp [h, avg]

theorem partition_conditional_density {T : Type*} [DecidableEq T] (S : Finset T)
    (q r : T → Prop) [DecidablePred q] [DecidablePred r] :
    expectation S (fun x => if q x then (1 : ℝ) else 0) * density (S.filter q) r =
      expectation S (fun x => if q x ∧ r x then (1 : ℝ) else 0) := by
  simp only [expectation, density, sum_boole]
  have he : (S.filter q).filter r = S.filter (fun x => q x ∧ r x) := filter_filter _ _ _
  rw [he]
  by_cases h : (S.filter q).card = 0
  · have he' : S.filter q = ∅ := card_eq_zero.mp h
    rw [← he,he']
    simp
  · field_simp

theorem partition_expect_hit {m n k l : ℕ} {i : Fin m} (hk : k ≤ m) (hl : l ≤ n) :
    expectation (productSlice m n k l) (fun X => if i ∈ X.1 then 1 else 0) = (k : ℝ)/m := by
  have he : (∑ X ∈ productSlice m n k l, if i ∈ X.1 then (1 : ℝ) else 0) =
      (n.choose l : ℝ) * (((slice m k).filter (fun X => i ∈ X)).card : ℝ) := by
    rw [productSlice, sum_product]
    have hterm (X : Row m) :
        (∑ Y ∈ slice n l, if i ∈ X then (1 : ℝ) else 0) =
          (n.choose l : ℝ) * (if i ∈ X then 1 else 0) := by
      by_cases h : i ∈ X <;> simp [h,slice,card_powersetCard]
    simp_rw [hterm]
    rw [← mul_sum, sum_boole]
  have he₁ : ((slice m k).filter (fun X => i ∈ X)).card = if k = 0 then 0 else (m-1).choose (k-1) := by
    by_cases h : k = 0
    · subst k
      simp [slice]
    · rw [ite_eq_right h]
      exact card_slice_through (Nat.pos_of_ne_zero h) i
  rw [expectation, he, he₁, productSlice, card_product, Nat.cast_mul, slice, slice, card_powersetCard,
    card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · simp
  rw [ite_eq_right hk₀.ne']
  have hM : 0 < m := (Nat.zero_le i.val).trans_lt i.isLt
  have hN : 0 < n.choose l := Nat.choose_pos hl
  have hC : 0 < m.choose k := Nat.choose_pos hk
  have hh := choose_probability_true hM hk₀ hk
  rw [← hh]
  field_simp


theorem partition_density_complement {T : Type*} [DecidableEq T] (S : Finset T)
    (hne : S.Nonempty) (r : T → Prop) [DecidablePred r] :
    density S (fun x => ¬ r x) = 1-density S r := by
  have he := card_filter_add_card_filter_not (s := S) (p := r)
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_ne_zero
  simp only [density]
  rw [show (S.filter (fun x => ¬r x)).card = S.card-(S.filter r).card by omega,
    Nat.cast_sub (card_le_card (filter_subset _ _))]
  field_simp

theorem partition_solution_unmap {h k l : ℕ} {V W : Finset ℕ}
    (hV : V.card = h*k) (hW : W.card = h*l)
    (A : Finset (RowPair (h*k) (h*l))) :
    PartitionSolved V W h k l (fun P Q =>
      if (partitionUnmap (V.orderEmbOfFin hV).toEmbedding P,
          partitionUnmap (W.orderEmbOfFin hW).toEmbedding Q) ∈ A then 0 else 1) →
    ProductRepairSolution A := by
  classical
  intro h
  obtain ⟨P,Q,hP,hD,hU,hV'⟩ := h
  let e := (V.orderEmbOfFin hV).toEmbedding
  let g := (W.orderEmbOfFin hW).toEmbedding
  have he : (univ : Row (h*k)).map e = V := Finset.map_orderEmbOfFin_univ V hV
  have hg : (univ : Row (h*l)).map g = W := Finset.map_orderEmbOfFin_univ W hW
  refine ⟨fun i => (partitionUnmap e (P i),partitionUnmap g (Q i)), ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := (hP i).2.2.2.2
    by_contra! hc
    change (partitionUnmap e (P i),partitionUnmap g (Q i)) ∉ A at hc
    simp [e,g,hc] at hi
  · intro i j hij
    exact ⟨disjoint_left.mpr (fun t hi hj => (disjoint_left.mp (hD i j hij).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2),
      disjoint_left.mpr (fun t hi hj => (disjoint_left.mp (hD i j hij).2)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2)⟩
  · ext x
    simp only [partitionUnmap, mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
    have hx : e x ∈ V := he ▸ mem_map.mpr ⟨x,mem_univ _,rfl⟩
    rw [← hU] at hx
    simpa only [mem_biUnion, mem_univ, true_and] using hx
  · ext x
    simp only [partitionUnmap, mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
    have hx : g x ∈ W := hg ▸ mem_map.mpr ⟨x,mem_univ _,rfl⟩
    rw [← hV'] at hx
    simpa only [mem_biUnion, mem_univ, true_and] using hx

theorem partition_transport_order {h k l : ℕ} {V W : Finset ℕ} (hV : V.card = h*k)
    (hW : W.card = h*l) (A : Finset (RowPair (h*k) (h*l)))
    (h₁ : ∀ X ∈ A, ∀ x ∈ X.1, ∀ y ∉ X.1, x < y → (insert y (X.1.erase x), X.2) ∈ A)
    (h₂ : ∀ X ∈ A, ∀ x ∈ X.2, ∀ y ∉ X.2, x < y → (X.1, insert y (X.2.erase x)) ∈ A) :
    PartitionIncreasing V W (fun P Q =>
      -(if (partitionUnmap (V.orderEmbOfFin hV).toEmbedding P,
          partitionUnmap (W.orderEmbOfFin hW).toEmbedding Q) ∈ A then 0 else 1)) := by
  let e := (V.orderEmbOfFin hV).toEmbedding
  let g := (W.orderEmbOfFin hW).toEmbedding
  have he : (univ : Row (h*k)).map e = V := Finset.map_orderEmbOfFin_univ V hV
  have hg : (univ : Row (h*l)).map g = W := Finset.map_orderEmbOfFin_univ W hW
  constructor
  · intro Q P hP x hx y hy hyP hxy
    have hxV := hP hx
    rw [← he] at hxV hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hxV
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    have hi : i ∈ partitionUnmap e P := mem_filter.mpr ⟨mem_univ _,hx⟩
    have hj : j ∉ partitionUnmap e P := fun hj => hyP (mem_filter.mp hj).2
    have hij : i < j := (V.orderEmbOfFin hV).lt_iff_lt.mp hxy
    change -(if (partitionUnmap e P,partitionUnmap g Q) ∈ A then (0 : ℝ) else 1) ≤
      -(if (partitionUnmap e (insert (e j) (P.erase (e i))),partitionUnmap g Q) ∈ A then 0 else 1)
    rw [partition_unmap_replace]
    by_cases hA : (partitionUnmap e P, partitionUnmap g Q) ∈ A
    · have h' := h₁ _ hA i hi j hj hij
      simp [e,g,hA,h']
    · simp only [ite_eq_right hA]
      split <;> norm_num
  · intro P Q hQ x hx y hy hyQ hxy
    have hxW := hQ hx
    rw [← hg] at hxW hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hxW
    obtain ⟨j,_,rfl⟩ := mem_map.mp hy
    have hi : i ∈ partitionUnmap g Q := mem_filter.mpr ⟨mem_univ _,hx⟩
    have hj : j ∉ partitionUnmap g Q := fun hj => hyQ (mem_filter.mp hj).2
    have hij : i < j := (W.orderEmbOfFin hW).lt_iff_lt.mp hxy
    change -(if (partitionUnmap e P,partitionUnmap g Q) ∈ A then (0 : ℝ) else 1) ≤
      -(if (partitionUnmap e P,partitionUnmap g (insert (g j) (Q.erase (g i)))) ∈ A then 0 else 1)
    rw [partition_unmap_replace]
    by_cases hA : (partitionUnmap e P, partitionUnmap g Q) ∈ A
    · have h' := h₂ _ hA i hi j hj hij
      simp [e,g,hA,h']
    · simp only [ite_eq_right hA]
      split <;> norm_num


theorem partition_transport_links {h k l : ℕ} {V W : Finset ℕ} (hV : V.card = h*k)
    (hW : W.card = h*l) (hh : 0 < h) (hk : 0 < k)
    (A : Finset (RowPair (h*k) (h*l))) {a : ℝ}
    (ha : ∀ y : Fin (h*k),
      a ≤ density ((productSlice (h*k) (h*l) k l).filter fun X => y ∈ X.1) (· ∈ A)) :
    ∀ x ∈ V, deg V k (partitionFirstMarginal W l (fun P Q =>
      if (partitionUnmap (V.orderEmbOfFin hV).toEmbedding P,
          partitionUnmap (W.orderEmbOfFin hW).toEmbedding Q) ∈ A then 0 else 1)) x ≤ 1-a := by
  classical
  let e := (V.orderEmbOfFin hV).toEmbedding
  let g := (W.orderEmbOfFin hW).toEmbedding
  let F (P Q : Finset ℕ) := if (partitionUnmap e P,partitionUnmap g Q) ∈ A then (0 : ℝ) else 1
  let S := productSlice (h*k) (h*l) k l
  have he : (univ : Row (h*k)).map e = V := Finset.map_orderEmbOfFin_univ V hV
  have hVk : k ≤ V.card := by rw [hV]; exact Nat.le_mul_of_pos_left k hh
  have hk' : k ≤ h*k := hV ▸ hVk
  have hl' : l ≤ h*l := Nat.le_mul_of_pos_left l hh
  intro x hx
  rw [← he] at hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  have hi : e i ∈ V := he ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hm := partition_product_deg_mask (W := W) (l := l) hk hVk hi F
  have hm' := partition_product_map_mean hV hW (k := k) (l := l)
    (fun P Q => if e i ∈ P then F P Q else 0)
  have hA : (fun P : RowPair (h*k) (h*l) =>
      if e i ∈ P.1.map e then F (P.1.map e) (P.2.map g) else 0) =
      fun P => if i ∈ P.1 ∧ P ∉ A then (1 : ℝ) else 0 := by
    funext P
    simp only [F,partition_unmap_map]
    have hi' : e i ∈ P.1.map e ↔ i ∈ P.1 := mem_map' e
    simp only [hi']
    rcases P with ⟨X,Y⟩
    by_cases hx : i ∈ X <;> by_cases hXY : (X,Y) ∈ A <;> simp [hx,hXY]
  change _ = expectation S (fun P =>
      if e i ∈ P.1.map e then F (P.1.map e) (P.2.map g) else 0) at hm'
  rw [hA,hm] at hm'
  have hd := partition_conditional_density S (fun P => i ∈ P.1) (· ∉ A)
  rw [partition_expect_hit hk' hl'] at hd
  have he' : (k : ℝ)/V.card = (k : ℝ)/(h*k : ℕ) := by rw [hV]
  rw [he', ← hd] at hm'
  have hpc : 0 < (k : ℝ)/(h*k : ℕ) := by positivity
  have hc := mul_left_cancel₀ hpc.ne' hm'
  have hne : (S.filter (fun P => i ∈ P.1)).Nonempty := by
    by_contra! h
    have he : expectation S (fun P => if i ∈ P.1 then (1 : ℝ) else 0) = 0 := by
      simp [expectation, sum_boole, h]
    rw [partition_expect_hit hk' hl'] at he
    exact hpc.ne' he
  change deg V k (partitionFirstMarginal W l F) (e i) ≤ _
  rw [hc, partition_density_complement _ hne (· ∈ A)]
  linarith [ha i]

end WindowCompare
