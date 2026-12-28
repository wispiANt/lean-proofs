module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Joined.One31.Partition

@[expose] public section

/-! The partition lemma for a family on `Fin (l*u)`. Transfer adapted from earlier work on this problem (`Part.PartFin`),
there from earlier work on this problem -/
open Finset
namespace One31
open LastStretch hiding Inv dev cheb pot
variable {l u : ℕ} {D : Finset ℕ → Prop}

theorem ng_nonneg (A : Finset ℕ) : 0 ≤ ng D A := ms_nonneg _ _
theorem ng_le (A : Finset ℕ) : ng D A ≤ 1 := ms_le _ _
theorem ng_of {A : Finset ℕ} (h : D A) : ng D A = 0 := ms_of (D := fun _ : ℕ => D) h
theorem ng_not {A : Finset ℕ} (h : ¬ D A) : ng D A = 1 := ms_not (D := fun _ : ℕ => D) h

theorem partition_fin {N : ℕ} (hN : N = l*u) (hl2 : 2 ≤ l) (hu : 1 ≤ u) (D : Finset (Finset (Fin N)))
    (hc : ∀ A ∈ D, A.card = u)
    (hs : ∀ A ∈ D, ∀ y ∈ A, ∀ x, x < y → x ∉ A → insert x (A.erase y) ∈ D)
    (hH : 1 - (D.card : ℝ) / N.choose u ≤ 0.0577 + 0.23/((l:ℝ)-1))
    (hK : 6 * (1 - (D.card : ℝ) / N.choose u) ≤
      ((D.filter fun A => ∃ x ∈ A, x.val + 1 = N).card : ℝ) / (N-1).choose (u-1)) :
    ∃ B : Fin l → Finset (Fin N), (∀ i, B i ∈ D) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      univ.biUnion B = univ := by
  have hl : 0 < l := by omega
  have hlu : u ≤ N := hN ▸ Nat.le_mul_of_pos_left u hl
  have hlu1 : 1 ≤ N := hu.trans hlu
  let e : Fin N ↪ ℕ := Fin.valEmbedding
  let D' : Finset ℕ → Prop := fun Q => ∃ A ∈ D, A.map e = Q
  have hmem : ∀ (A : Finset (Fin N)), D' (A.map e) ↔ A ∈ D := fun A =>
    ⟨fun ⟨B, hB, h⟩ => map_injective e h ▸ hB, fun h => ⟨A, h, rfl⟩⟩
  have hsur : ∀ Q ⊆ range N, ∃ A : Finset (Fin N), A.map e = Q := by
    intro Q hQ
    refine ⟨univ.filter fun x => x.val ∈ Q, ?_⟩
    ext p
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hp; exact ⟨⟨p, mem_range.mp (hQ hp)⟩, hp, rfl⟩
  have hrN : (range N).card = N := card_range N
  have hinc : Inc (range N) (ng D') := by
    intro Q hQ x hx y hy hyQ hxy
    obtain ⟨A, rfl⟩ := hsur Q hQ
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, rfl⟩ : ∃ b : Fin N, e b = y := ⟨⟨y, mem_range.mp hy⟩, rfl⟩
    have hbA : b ∉ A := fun h => hyQ (mem_map_of_mem _ h)
    rw [← map_erase, ← map_insert]
    by_cases hD : insert b (A.erase a) ∈ D
    · have hb' : b ∉ A.erase a := fun h => hbA (mem_of_mem_erase h)
      have hab : a < b := Fin.lt_def.mpr hxy
      have := hs _ hD b (mem_insert_self _ _) a hab
        (by rw [mem_insert]; exact fun h => h.elim hab.ne (notMem_erase _ _))
      rw [erase_insert hb', insert_erase ha] at this
      rw [ng_of ((hmem A).mpr this)]; exact ng_nonneg _
    · rw [ng_not ((hmem _).not.mpr hD)]; exact ng_le _
  have hP : (0:ℝ) < N.choose u := by exact_mod_cast Nat.choose_pos hlu
  have hP1 : (0:ℝ) < (N-1).choose (u-1) := by exact_mod_cast Nat.choose_pos (by omega)
  -- sums over sets of naturals
  have himg : ∀ (W : Finset (Fin N)) (a : ℕ) (f : Finset ℕ → ℝ),
      ∑ Q ∈ (W.map e).powersetCard a, f Q = ∑ A ∈ W.powersetCard a, f (A.map e) := by
    intro W a f
    rw [powersetCard_map, sum_map]; rfl
  have huniv : (univ : Finset (Fin N)).map e = range N := Fin.map_valEmbedding_univ.trans (by
    ext p; simp)
  have hmean : avg (range N) u (ng D') = 1 - (D.card : ℝ) / N.choose u := by
    unfold avg
    rw [hrN, ← huniv, himg]
    have h1 : ∀ A : Finset (Fin N), ng D' (A.map e) = 1 - if A ∈ D then (1:ℝ) else 0 := by
      intro A
      by_cases h : A ∈ D
      · rw [ng_of ((hmem A).mpr h), ite_eq_left h, sub_self]
      · rw [ng_not ((hmem A).not.mpr h), ite_eq_right h, sub_zero]
    simp only [h1]
    rw [sum_sub_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, sum_ite_mem,
      inter_eq_right.mpr fun A hA => mem_powersetCard.mpr ⟨subset_univ _, hc A hA⟩]
    simp only [sum_const, nsmul_eq_mul, mul_one]; field_simp
  let v : Fin N := ⟨N-1, by omega⟩
  have htop : top (range N) = N - 1 :=
    top_eq (mem_range.mpr (by omega)) fun x hx => by have := mem_range.mp hx; omega
  have hld : 1 - ld (range N) u (ng D') =
      ((D.filter fun A => ∃ x ∈ A, x.val + 1 = N).card : ℝ) / (N-1).choose (u-1) := by
    have hve : (range N).erase (N-1) = (univ.erase v).map e := by
      rw [map_erase, huniv]; rfl
    have hce : ((univ : Finset (Fin N)).erase v).card = N - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    unfold ld avg
    rw [htop, hve, himg, card_map, hce]
    have h1 : ∀ A : Finset (Fin N), ng D' (insert (N-1) (A.map e)) =
        1 - if insert v A ∈ D then (1:ℝ) else 0 := by
      intro A
      have h2 : insert (N-1) (A.map e) = (insert v A).map e := by rw [map_insert]; rfl
      rw [h2]
      by_cases h : insert v A ∈ D
      · rw [ng_of ((hmem _).mpr h), ite_eq_left h, sub_self]
      · rw [ng_not ((hmem _).not.mpr h), ite_eq_right h, sub_zero]
    simp only [h1]
    rw [sum_sub_distrib, sum_const, card_powersetCard, hce, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one]
    have h3 : (((univ.erase v).powersetCard (u-1)).filter fun A => insert v A ∈ D).card =
        (D.filter fun A => ∃ x ∈ A, x.val + 1 = N).card := by
      refine card_nbij' (fun A => insert v A) (fun A => A.erase v) ?_ ?_ ?_ ?_
      · intro A hA
        obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hA)
        refine mem_coe.mpr (mem_filter.mpr ⟨h2, v, mem_insert_self _ _, ?_⟩)
        show N - 1 + 1 = N; omega
      · intro A hA
        obtain ⟨h1, x, hx, h2⟩ := mem_filter.mp (mem_coe.mp hA)
        have hxv : x = v := Fin.ext (by show x.val = N - 1; omega)
        rw [hxv] at hx
        refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _), ?_⟩, ?_⟩)
        · rw [card_erase_of_mem hx, hc A h1]
        · rwa [insert_erase hx]
      · intro A hA
        obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp hA)
        exact erase_insert fun h => notMem_erase _ _ ((mem_powersetCard.mp h1).1 h)
      · intro A hA
        obtain ⟨h1, x, hx, h2⟩ := mem_filter.mp (mem_coe.mp hA)
        have hxv : x = v := Fin.ext (by show x.val = N - 1; omega)
        exact insert_erase (hxv ▸ hx)
    rw [h3]; field_simp; ring
  obtain ⟨Q, q1, q2⟩ := partition (D := D') (V := range N) hu hl2 (range l) (card_range l) (by rw [hrN, hN]) hinc
    (by rw [hmean]; exact hH) (by rw [hmean, hld]; exact hK)
  choose B b1 b2 using fun i : Fin l => (q1 i (mem_range.mpr i.isLt)).2.2
  have hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    have := q2 i (mem_range.mpr i.isLt) j (mem_range.mpr j.isLt) (fun h => hij (Fin.ext h))
    rw [← b2 i, ← b2 j] at this
    exact (disjoint_map e).mp this
  refine ⟨B, b1, hdis, ?_⟩
  rw [← card_eq_iff_eq_univ, card_biUnion fun i _ j _ hij => hdis i j hij, sum_congr rfl fun i _ => hc _ (b1 i)]
  simp [hN]

end One31
