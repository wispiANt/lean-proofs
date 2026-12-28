module

public import Joined.HiddenFieldTower
public import Joined.Window.Defs

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem expect_grow_population {n k : ℕ} (P : Row n) (hk : k < P.card)
    (F : Row n → ℝ) :
    (𝔼 Y ∈ P.powersetCard k, 𝔼 x ∈ P \ Y, F (insert x Y)) =
      𝔼 A ∈ P.powersetCard (k+1), F A := by
  classical
  rw [← containing_field_tower_finite P k (k+1) (Nat.le_succ _) F]
  apply expect_congr rfl
  intro Y hY
  obtain ⟨hYP,hYK⟩ := mem_powersetCard.mp hY
  refine expect_nbij (fun x => insert x Y) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxp,hxy⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hxp hYP,by
      rw [card_insert_of_notMem hxy,hYK]⟩,subset_insert _ _⟩
  · intro x _
    rfl
  · intro x hx y hy he
    change insert x Y = insert y Y at he
    have hx' : x ∈ insert y Y := by rw [← he]; exact mem_insert_self x Y
    exact (mem_insert.mp hx').resolve_right (mem_sdiff.mp hx).2
  · intro A hA
    obtain ⟨hA,hYA⟩ := mem_filter.mp hA
    obtain ⟨hAP,hAK⟩ := mem_powersetCard.mp hA
    have hC : (A \ Y).card = 1 := by rw [card_sdiff_of_subset hYA,hAK,hYK]; omega
    obtain ⟨x,hx⟩ := card_eq_one.mp hC
    have hX : x ∈ A \ Y := by rw [hx]; exact mem_singleton_self _
    refine ⟨x,mem_sdiff.mpr ⟨hAP (mem_sdiff.mp hX).1,(mem_sdiff.mp hX).2⟩,?_⟩
    have H := union_sdiff_of_subset hYA
    rw [hx,union_comm] at H
    simpa only [singleton_union] using H

/-- One unrestricted addition to a uniformly avoiding row decomposes
as a uniform avoiding extension and the law with a single new label
inside the observed set. -/
theorem avoiding_uniform_addition_mixture {n k : ℕ} (U : Row n) (hk : k < Uᶜ.card)
    (F : Row n → ℝ) :
    let q := (U.card : ℝ)/(n-k : ℕ)
    (𝔼 Y ∈ Uᶜ.powersetCard k, 𝔼 x ∈ Yᶜ, F (insert x Y)) =
      (1-q)*(𝔼 A ∈ Uᶜ.powersetCard (k+1), F A)+
        q*(𝔼 x ∈ U, 𝔼 Y ∈ Uᶜ.powersetCard k, F (insert x Y)) := by
  classical
  intro q
  let S := Uᶜ.powersetCard k
  let P := Uᶜ
  let d := (n-k : ℕ)
  have hN : U.card ≤ n := by simpa using U.card_le_univ
  have hPC : P.card = n-U.card := by rw [card_compl,Fintype.card_fin]
  change k < P.card at hk
  have hkn : k < n := by omega
  have hkn₀ : (k : ℝ) < n := by exact_mod_cast hkn
  have hD : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hCoeff : (1-q) = ((P.card-k : ℕ) : ℝ)/d := by
    have hK : k ≤ n-U.card := by omega
    dsimp only [q,d]
    rw [hPC,Nat.cast_sub hK,Nat.cast_sub hN,Nat.cast_sub (by omega : k ≤ n)]
    have hn : (n : ℝ)-(k : ℝ) ≠ 0 := sub_ne_zero.mpr hkn₀.ne'
    field_simp [hn]
    ring
  have hStep (Y : Row n) (hY : Y ∈ S) :
      (𝔼 x ∈ Yᶜ, F (insert x Y)) =
      (1-q)*(𝔼 x ∈ P \ Y, F (insert x Y))+
        q*(𝔼 x ∈ U, F (insert x Y)) := by
    obtain ⟨hYP,hYK⟩ := mem_powersetCard.mp hY
    have hUnion : (P \ Y) ∪ U = Yᶜ := by
      ext x
      have hNY (hx : x ∈ U) : x ∉ Y := fun hy => mem_compl.mp (hYP hy) hx
      simp only [mem_union,mem_sdiff,mem_compl,P]
      tauto
    have hDu : Disjoint (P \ Y) U := disjoint_compl_left.mono_left sdiff_subset
    have hCY : Yᶜ.card = d := by rw [card_compl,Fintype.card_fin,hYK]
    have hCP : (P \ Y).card = P.card-k := by rw [card_sdiff_of_subset hYP,hYK]
    rw [hCoeff,expect_eq_sum_div_card,← hUnion,sum_union hDu,hUnion,hCY]
    have hQ : q = (U.card : ℝ)/d := rfl
    simp only [expect_eq_sum_div_card,hCP,hQ]
    by_cases hU : (U.card : ℝ) = 0
    · have he : U = ∅ := card_eq_zero.mp (by exact_mod_cast hU)
      rw [hU,zero_div,zero_mul,add_zero,sum_eq_zero (s := U) (fun x hx => (by simp [he] at hx)),
        add_zero]
      have hP₀ : ((P.card-k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show P.card-k ≠ 0 by omega)
      field_simp
    · have hP₀ : ((P.card-k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show P.card-k ≠ 0 by omega)
      field_simp
  rw [expect_congr (s := S) rfl hStep]
  simp only [expect_add_distrib,← mul_expect]
  rw [expect_grow_population P hk F,expect_comm (s := S) (t := U)]

/-- A uniformly chosen new label in the observed row and an avoiding
subset give the uniform law with exactly one point of overlap. -/
theorem single_overlap_insert_expectation {n k : ℕ} (U : Row n) (F : Row n → ℝ) :
    (𝔼 x ∈ U, 𝔼 Y ∈ Uᶜ.powersetCard k, F (insert x Y)) =
      𝔼 A ∈ overlapSlice U (k+1) 1, F A := by
  classical
  rw [← expect_product U (Uᶜ.powersetCard k) (fun p => F (insert p.1 p.2))]
  refine expect_nbij (fun p : Fin n × Row n => insert p.1 p.2) ?_ (fun _ _ => rfl) ?_ ?_
  · intro p hp
    obtain ⟨hx,hY⟩ := mem_product.mp hp
    obtain ⟨hY,hC⟩ := mem_powersetCard.mp hY
    have hX : p.1 ∉ p.2 := fun h => mem_compl.mp (hY h) hx
    have he : U ∩ insert p.1 p.2 = {p.1} := by
      ext y
      simp only [mem_inter,mem_insert,mem_singleton]
      exact ⟨fun ⟨hy,h⟩ => h.resolve_right (fun h => mem_compl.mp (hY h) hy),
        fun h => h.symm ▸ ⟨hx,Or.inl rfl⟩⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_notMem hX,hC]⟩,by rw [he,card_singleton]⟩
  · intro p hp q hq he
    obtain ⟨hx,hY⟩ := mem_product.mp hp
    obtain ⟨hy,hZ⟩ := mem_product.mp hq
    change insert p.1 p.2 = insert q.1 q.2 at he
    have h : p.1 = q.1 := by
      have h' : p.1 ∈ insert q.1 q.2 := by rw [← he]; exact mem_insert_self _ _
      exact (mem_insert.mp h').resolve_right
        (fun h => mem_compl.mp ((mem_powersetCard.mp hZ).1 h) hx)
    have hp' : p.1 ∉ p.2 := fun a => mem_compl.mp ((mem_powersetCard.mp hY).1 a) hx
    have hq' : q.1 ∉ q.2 := fun a => mem_compl.mp ((mem_powersetCard.mp hZ).1 a) hy
    refine Prod.ext h ?_
    have H := congrArg (fun A : Row n => A.erase p.1) he
    rw [erase_insert hp',h,erase_insert hq'] at H
    exact H
  · intro A hA
    obtain ⟨hA,hI⟩ := mem_filter.mp hA
    obtain ⟨x,hx⟩ := card_eq_one.mp hI
    have hX : x ∈ U ∩ A := by simp [hx]
    obtain ⟨hU,hXA⟩ := mem_inter.mp hX
    have hY : A.erase x ⊆ Uᶜ := by
      intro y hy
      refine mem_compl.mpr (fun h => (mem_erase.mp hy).1 ?_)
      have H := mem_inter.mpr ⟨h,(mem_erase.mp hy).2⟩
      rwa [hx,mem_singleton] at H
    have hC : (A.erase x).card = k := by
      rw [card_erase_of_mem hXA,(mem_powersetCard.mp hA).2]
      omega
    exact ⟨(x,A.erase x),mem_product.mpr ⟨hU,mem_powersetCard.mpr ⟨hY,hC⟩⟩,
      insert_erase hXA⟩

end WindowRanks
