module

public import SarvateZhang.NearMatchingPatch

@[expose] public section

namespace SarvateZhang

open scoped BigOperators

/-- The two ordinary cases cover every nonempty retired set admitted
by the numeric regimes, apart from the separate four-edge case. -/
theorem exists_nearMatchings_ordinary {u j m : ℕ}
    [NeZero (6 * (u + j) + 5)] (hu : 5 ≤ u) (hj : j ≤ 2 * u)
    (ha : 0 < nearMatchingFirstTriples u j)
    (hm : m = 3 * nearMatchingFirstTriples u j ∨ m = 3 * nearMatchingFirstTriples u j + 1)
    (hexc : ¬ (nearMatchingFirstTriples u j = 1 ∧ 6 * (u + j) + 5 = 9 * u - 1))
    (S : Finset ℕ) (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ m) :
    let n := 6 * (u + j) + 5
    ∃ F : Fin (3 * u) → Equiv.Perm (ZMod n),
      (∀ i, Function.Involutive (F i)) ∧
      (∀ i x, F i x = x ↔ x = (i.val : ZMod n)) ∧
      (∀ i j x, F i x = F j x → i = j) ∧
      (∀ i x d, F i x ≠ x → d ∈ S →
        F i x - x ≠ (d : ZMod n) + d ∧ F i x - x ≠ -((d : ZMod n) + d)) := by
  classical
  let n := 6 * (u + j) + 5
  obtain ⟨k, hmod, hku, hkj, hkm, hmode⟩ := (nearMatchingRegimes hu hj ha hm).resolve_right hexc
  have hkn : 2 * (3 * u) + k ≤ n := by omega
  obtain ⟨P, hP, hSP, hclose⟩ : ∃ P : Finset ℕ, P ⊆ Finset.Icc 1 ((n - 1) / 2) ∧
      S ⊆ P ∧ (∀ d ∈ P, d < k ∧ k - d ∈ P) := by
    rcases hmode with ⟨hk, hk'⟩ | ⟨hk, hk'⟩
    · let P := Finset.Icc 1 (k - 1)
      refine ⟨P, ?_, ?_, ?_⟩
      · intro d hd
        have hr := Finset.mem_Icc.mp hd
        exact Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
      · intro d hd
        exact Finset.mem_Icc.mpr ⟨(hS d hd).1, by have := (hS d hd).2; omega⟩
      · intro d hd
        have hr := Finset.mem_Icc.mp hd
        exact ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · let P := S ∪ S.image (fun d => k - d)
      refine ⟨P, ?_, Finset.subset_union_left, ?_⟩
      · intro d hd
        rcases Finset.mem_union.mp hd with hd | hd
        · have hr := hS d hd
          exact Finset.mem_Icc.mpr ⟨hr.1, by omega⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
          have hr := hS a ha
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro d hd
        rcases Finset.mem_union.mp hd with hd | hd
        · have hr := hS d hd
          exact ⟨by omega, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)⟩
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
          have hr := hS a ha
          refine ⟨by omega, Finset.mem_union_left _ ?_⟩
          simpa only [show k - (k - a) = a by omega] using ha
  exact exists_nearMatchings_patched (n := n) (by omega) hmod hku hkn hkm P S hP hSP
    (fun d hd => (hS d hd).2) hclose

#print axioms exists_nearMatchings_ordinary

end SarvateZhang
