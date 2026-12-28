module

public import StarProof.Part.Partition
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! The partition lemma for families on `Fin (l*u)`. Transfer copied from earlier work on this problem
(`StarProofLastStretch.Part`) through slices200. -/
open Finset
namespace Parts
open StarProofLastStretch
open Slices
variable {l u : ℕ}

theorem partition_aux {N : ℕ} (hN : N = l*u) (hl2 : 2 ≤ l) (hu : 1 ≤ u) (D : Fin l → Finset (Finset (Fin N)))
    (hc : ∀ i, ∀ A ∈ D i, A.card = u)
    (hs : ∀ i, ∀ A ∈ D i, ∀ y ∈ A, ∀ x, x < y → x ∉ A → insert x (A.erase y) ∈ D i)
    (hx : ∀ i, 1 - ((D i).card : ℝ) / N.choose u ≤ 0.60)
    (hH : (∑ i, (1 - ((D i).card : ℝ) / N.choose u)) / l ≤ 0.02 + 0.24/((l:ℝ)-1))
    (hK : 20 * ∑ i, (1 - ((D i).card : ℝ) / N.choose u) ≤
      ∑ i, (((D i).filter fun A => ∃ x ∈ A, x.val + 1 = N).card : ℝ) / (N-1).choose (u-1)) :
    ∃ B : Fin l → Finset (Fin N), (∀ i, B i ∈ D i) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      univ.biUnion B = univ := by
  have hl : 0 < l := by omega
  have hlu : u ≤ N := hN ▸ Nat.le_mul_of_pos_left u hl
  have hlu1 : 1 ≤ N := hu.trans hlu
  let e : Fin N ↪ ℕ := Fin.valEmbedding
  let D' : Fin l → Finset ℕ → Prop := fun i Q => ∃ A ∈ D i, A.map e = Q
  have hmem : ∀ i (A : Finset (Fin N)), D' i (A.map e) ↔ A ∈ D i := fun i A =>
    ⟨fun ⟨B, hB, h⟩ => map_injective e h ▸ hB, fun h => ⟨A, h, rfl⟩⟩
  have huniv : (univ : Finset (Fin N)).map e = range N := Fin.map_valEmbedding_univ.trans (Nat.Iio_eq_range _)
  have hrN : (range N).card = N := card_range N
  have hinc : ∀ i ∈ (univ : Finset (Fin l)), Inc (range N) (ms D' i) := by
    intro i _ Q hQ x hx y hy hyQ hxy
    rw [← huniv] at hQ
    obtain ⟨A, -, rfl⟩ := subset_map_iff.mp hQ
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, rfl⟩ : ∃ b : Fin N, e b = y := ⟨⟨y, mem_range.mp hy⟩, rfl⟩
    have hbA : b ∉ A := fun h => hyQ (mem_map_of_mem _ h)
    rw [← map_erase, ← map_insert]
    by_cases hD : insert b (A.erase a) ∈ D i
    · have hb' : b ∉ A.erase a := fun h => hbA (mem_of_mem_erase h)
      have hab : a < b := Fin.lt_def.mpr hxy
      have := hs i _ hD b (mem_insert_self _ _) a hab
        (by rw [mem_insert]; exact fun h => h.elim hab.ne (notMem_erase _ _))
      rw [erase_insert hb', insert_erase ha] at this
      rw [ms_of ((hmem i A).mpr this)]; exact ms_nonneg _ _
    · rw [ms_not ((hmem i _).not.mpr hD)]; exact ms_le _ _
  have hP : (0:ℝ) < N.choose u := by exact_mod_cast Nat.choose_pos hlu
  have hP1 : (0:ℝ) < (N-1).choose (u-1) := by exact_mod_cast Nat.choose_pos (by omega)
  -- sums over sets of naturals
  have himg : ∀ (W : Finset (Fin N)) (a : ℕ) (f : Finset ℕ → ℝ),
      ∑ Q ∈ (W.map e).powersetCard a, f Q = ∑ A ∈ W.powersetCard a, f (A.map e) := by
    intro W a f
    rw [powersetCard_map, sum_map]; rfl
  have mark : ∀ i (A : Finset (Fin N)), ms D' i (A.map e) = 1 - if A ∈ D i then (1:ℝ) else 0 := by
    intro i A
    by_cases h : A ∈ D i
    · rw [ms_of ((hmem i A).mpr h), ite_eq_left h, sub_self]
    · rw [ms_not ((hmem i A).not.mpr h), ite_eq_right h, sub_zero]
  have hmean : ∀ i, avg (range N) u (ms D' i) = 1 - ((D i).card : ℝ) / N.choose u := by
    intro i
    unfold avg
    rw [hrN, ← huniv, himg]
    simp only [mark]
    rw [sum_sub_distrib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, sum_ite_mem,
      inter_eq_right.mpr fun A hA => mem_powersetCard.mpr ⟨subset_univ _, hc i A hA⟩]
    simp only [sum_const, nsmul_eq_mul, mul_one]; field_simp
  let v : Fin N := ⟨N-1, by omega⟩
  have htop : top (range N) = N - 1 :=
    top_eq (mem_range.mpr (by omega)) fun x hx => by have := mem_range.mp hx; omega
  have hld : ∀ i, 1 - ld (range N) u (ms D' i) =
      (((D i).filter fun A => ∃ x ∈ A, x.val + 1 = N).card : ℝ) / (N-1).choose (u-1) := by
    intro i
    have hve : (range N).erase (N-1) = (univ.erase v).map e := by
      rw [map_erase, huniv]; rfl
    have hce : ((univ : Finset (Fin N)).erase v).card = N - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    unfold ld avg
    rw [htop, hve, himg, card_map, hce]
    have h1 : ∀ A : Finset (Fin N), ms D' i (insert (N-1) (A.map e)) =
        1 - if insert v A ∈ D i then (1:ℝ) else 0 := by
      intro A
      have h2 : insert (N-1) (A.map e) = (insert v A).map e := by rw [map_insert]; rfl
      rw [h2]
      exact mark i _
    simp only [h1]
    rw [sum_sub_distrib, sum_const, card_powersetCard, hce, ← sum_filter, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_one]
    have h3 : (((univ.erase v).powersetCard (u-1)).filter fun A => insert v A ∈ D i).card =
        ((D i).filter fun A => ∃ x ∈ A, x.val + 1 = N).card := by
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
        · rw [card_erase_of_mem hx, hc i A h1]
        · rwa [insert_erase hx]
      · intro A hA
        obtain ⟨h1, -⟩ := mem_filter.mp (mem_coe.mp hA)
        exact erase_insert fun h => notMem_erase _ _ ((mem_powersetCard.mp h1).1 h)
      · intro A hA
        obtain ⟨h1, x, hx, h2⟩ := mem_filter.mp (mem_coe.mp hA)
        have hxv : x = v := Fin.ext (by show x.val = N - 1; omega)
        exact insert_erase (hxv ▸ hx)
    rw [h3]; field_simp; ring
  obtain ⟨Q, q1, q2⟩ := partition (D := D') hu univ (range N) (by rw [card_univ, Fintype.card_fin]; exact hl2)
    (by rw [hrN, card_univ, Fintype.card_fin, hN]) hinc
    (fun i _ => by rw [hmean]; exact hx i)
    (by simp only [hmean, card_univ, Fintype.card_fin]; exact hH) (by simp only [hmean, hld]; exact hK)
  choose B b1 b2 using fun i => (q1 i (mem_univ i)).2.2
  have hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    have := q2 i (mem_univ i) j (mem_univ j) hij
    rw [← b2 i, ← b2 j] at this
    exact (disjoint_map e).mp this
  refine ⟨B, b1, hdis, ?_⟩
  rw [← card_eq_iff_eq_univ, card_biUnion fun i _ j _ hij => hdis i j hij, sum_congr rfl fun i _ => hc i _ (b1 i)]
  simp [hN]

theorem partition_fin (hl2 : 2 ≤ l) (hu : 1 ≤ u) (D : Fin l → Finset (Finset (Fin (l*u))))
    (hc : ∀ i, ∀ A ∈ D i, A.card = u)
    (hs : ∀ i, ∀ A ∈ D i, ∀ y ∈ A, ∀ x, x < y → x ∉ A → insert x (A.erase y) ∈ D i)
    (hx : ∀ i, 1 - ((D i).card : ℝ) / (l*u).choose u ≤ 0.60)
    (hH : (∑ i, (1 - ((D i).card : ℝ) / (l*u).choose u)) / l ≤ 0.02 + 0.24/((l:ℝ)-1))
    (hK : 20 * ∑ i, (1 - ((D i).card : ℝ) / (l*u).choose u) ≤
      ∑ i, (((D i).filter fun A => ∃ x ∈ A, x.val + 1 = l*u).card : ℝ) / (l*u-1).choose (u-1)) :
    ∃ B : Fin l → Finset (Fin (l*u)), (∀ i, B i ∈ D i) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      univ.biUnion B = univ := by
  exact partition_aux rfl hl2 hu D hc hs hx hH hK

end Parts
