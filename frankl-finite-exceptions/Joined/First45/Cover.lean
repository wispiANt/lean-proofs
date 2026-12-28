module

public import Mathlib.Data.Fintype.Fin
public import Joined.LastStretch.Pad
public import Joined.One31.Partition

@[expose] public section

open Finset LastStretch One31
namespace First45
variable {q g l z : ℕ}

theorem avg_map (z q a : ℕ) (φ : Finset ℕ → ℝ) :
    avg (Ico z (z+q)) a φ = avg (range q) a (fun A => φ (A.map (addRightEmbedding z))) := by
  have h : Ico z (z+q) = (range q).map (addRightEmbedding z) := by
    ext x; simp only [mem_Ico, mem_map, mem_range, addRightEmbedding_apply]
    exact ⟨fun h => ⟨x - z, by omega, by omega⟩, by rintro ⟨y, h, rfl⟩; omega⟩
  unfold avg
  rw [h, powersetCard_map, sum_map, card_map]; rfl

open Classical in
/-- A left-shifted property of `g`-subsets of `range q` with few exceptions, also at the last label, gives `l` sets
that cover `range q`, as soon as `q ≤ l g`. -/
theorem cover (G : Finset ℕ → Prop) (hg : 1 ≤ g) (hgq : g ≤ q) (hl : 2 ≤ l) (hlg : q ≤ l * g)
    (hs : ∀ A ⊆ range q, A.card = g → G A → ∀ x ∈ A, ∀ y < x, y ∉ A → G (insert y (A.erase x)))
    (h1 : avg (range q) g (ng G) ≤ 0.0577)
    (h2 : 6 * avg (range q) g (ng G) ≤ 1 - avg (range (q-1)) (g-1) (fun A => ng G (insert (q-1) A))) :
    ∃ B : Fin l → Finset ℕ, (∀ i, B i ⊆ range q ∧ (B i).card = g ∧ G (B i)) ∧ ∀ y < q, ∃ i, y ∈ B i := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  obtain ⟨z, hz⟩ : ∃ z, l * g = z + m + 1 := ⟨l * g - (m+1), by omega⟩
  let e : ℕ ↪ ℕ := addRightEmbedding z
  let E : ℕ → Finset (Finset ℕ) := fun _ => (((range (m+1)).powersetCard g).filter G).image (Finset.map e)
  have hE : ∀ A ⊆ range (m+1), A.card = g → (A.map e ∈ E 0 ↔ G A) := by
    intro A hA hAc
    constructor
    · intro h
      obtain ⟨B, hB, h⟩ := mem_image.mp h
      exact map_injective e h ▸ (mem_filter.mp hB).2
    · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hA, hAc⟩, h⟩)
  have hIco : Ico z (z+m+1) = (range (m+1)).map e := by
    ext x; simp only [mem_Ico, mem_map, mem_range, e, addRightEmbedding_apply]
    exact ⟨fun h => ⟨x - z, by omega, by omega⟩, by rintro ⟨y, h, rfl⟩; omega⟩
  have hLS : LS z (E 0) := by
    intro A hA y hy x hx hxy hxA
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    obtain ⟨hB1, hB2⟩ := mem_filter.mp hB
    obtain ⟨hB3, hB4⟩ := mem_powersetCard.mp hB1
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    obtain ⟨x', rfl⟩ : ∃ x', x = e x' := ⟨x - z, by simp only [e, addRightEmbedding_apply]; omega⟩
    have hx' : x' ∉ B := fun h => hxA (mem_map_of_mem _ h)
    have hlt : x' < y' := by simp only [e, addRightEmbedding_apply] at hxy; omega
    rw [← map_erase, ← map_insert]
    have hy2 := mem_range.mp (hB3 hy')
    refine (hE _ (insert_subset (mem_range.mpr (by omega)) ((erase_subset _ _).trans hB3)) ?_).mpr
      (hs B hB3 hB4 hB2 y' hy' x' hlt hx')
    rw [card_insert_of_notMem fun h => hx' (mem_of_mem_erase h), card_erase_add_one hy', hB4]
  have hme : ∀ A ⊆ range (m+1), A.card = g → me (E 0) (A.map e) = ng G A := by
    intro A hA hAc
    unfold me
    by_cases h : G A
    · rw [ite_eq_left ((hE A hA hAc).mpr h), ng, ms_of h]
    · rw [ite_eq_right ((hE A hA hAc).not.mpr h), ng, ms_not h]
  set D : Finset ℕ → Prop := Ds z m E 0 with hD
  have hng : ng D = ms (Ds z m E) 0 := by
    funext A
    by_cases h : D A
    · rw [ng, ms_of h, ms_of (D := Ds z m E) h]
    · rw [ng, ms_not h, ms_not (D := Ds z m E) h]
  have k1 : avg (range (z+m+1)) g (ng D) ≤ avg (range (m+1)) g (ng G) := by
    rw [hng]
    refine (pad (s := z+m+1) ds_mono (fun A p hp => ds_pad A p hp) (by omega)).trans ?_
    refine (avg_mono fun A hA _ => ds_le_me hA).trans_eq ?_
    rw [show z+m+1 = z+(m+1) by omega, avg_map]
    exact avg_congr hme
  have k2 : ld (range (z+m+1)) g (ng D) ≤ avg (range m) (g-1) (fun A => ng G (insert m A)) := by
    unfold ld
    have e1 : (range (z+m+1)).erase (z+m) = range (z+m) := by
      rw [range_add_one, erase_insert notMem_range_self]
    rw [range_top, e1, hng]
    refine (pad (z := z) (a := g-1) (s := z+m) (φ := fun A => ms (Ds z m E) 0 (insert (z+m) A)) (fun A B h => ds_mono _ _ (insert_subset_insert _ h))
      (fun A p hp => ?_) (by omega)).trans ((avg_mono fun A hA _ => ds_le_me (E := E) (i := 0) (z := z) (m := m) ?_).trans_eq ?_)
    · change ms (Ds z m E) 0 (insert (z+m) (insert p A)) = _
      rw [insert_comm]; exact ds_pad _ p hp
    · refine insert_subset (mem_Ico.mpr ⟨by omega, by omega⟩) fun x hx => ?_
      have := mem_Ico.mp (hA hx); exact mem_Ico.mpr ⟨this.1, by omega⟩
    · rw [avg_map]
      refine avg_congr fun A hA hAc => ?_
      have hm : m ∉ A := fun h => by have := mem_range.mp (hA h); omega
      rw [← hme _ (insert_subset (by simp) (hA.trans (range_mono (by omega)))) (by rw [card_insert_of_notMem hm]; omega),
        map_insert]
      congr 2; exact Nat.add_comm _ _
  have hFin := partition (D := D) (V := range (z+m+1)) (u := g) (l := l) hg hl (range l) (card_range l)
    (by rw [card_range, hz]) (hng ▸ ds_inc hLS) (k1.trans (h1.trans ?_)) ?_
  · obtain ⟨Q, q1, q2⟩ := hFin
    have hc : ((range l).biUnion Q).card = z+m+1 := by
      rw [card_biUnion fun i hi j hj hij => q2 i hi j hj hij, sum_congr rfl fun i hi => (q1 i hi).2.1,
        sum_const, card_range, smul_eq_mul, hz]
    have hU : (range l).biUnion Q = range (z+m+1) :=
      eq_of_subset_of_card_le (biUnion_subset.mpr fun i hi => (q1 i hi).1) (by rw [hc, card_range])
    have h3 : ∀ i ∈ range l, ∃ A, (A ⊆ range (m+1) ∧ A.card = g ∧ G A) ∧ ∀ y ≤ m, y + z ∈ Q i → y ∈ A := by
      intro i hi
      obtain ⟨A, hA, -, hQA⟩ := (q1 i hi).2.2
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      obtain ⟨hB1, hB2⟩ := mem_filter.mp hB
      obtain ⟨hB3, hB4⟩ := mem_powersetCard.mp hB1
      refine ⟨B, ⟨hB3, hB4, hB2⟩, fun y _ hy => ?_⟩
      have := hQA (mem_sdiff.mpr ⟨hy, by rw [mem_range]; omega⟩)
      obtain ⟨y', hy', he⟩ := mem_map.mp this
      have : y' = y := by simp only [e, addRightEmbedding_apply] at he; omega
      exact this ▸ hy'
    choose! A a1 a2 using h3
    refine ⟨fun i => A i, fun i => a1 i (mem_range.mpr i.isLt), fun y hy => ?_⟩
    have : y + z ∈ (range l).biUnion Q := by rw [hU]; exact mem_range.mpr (by omega)
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp this
    exact ⟨⟨i, mem_range.mp hi⟩, a2 i hi y (by omega) hyi⟩
  · have : (2:ℝ) ≤ l := by exact_mod_cast hl
    have : 0 ≤ 0.23 / ((l:ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  · simp only [Nat.add_sub_cancel] at h2
    linarith

end First45
