module
public import TruncatedKatona.Basic
public import PaperLib.Combinatorics.SetFamily.Katona
public import Mathlib.Order.Lattice.Nat

@[expose] public section
open Finset Filter Topology
namespace TruncatedKatona
variable {n t k l : ℕ}

theorem mem_katona {A : Finset (Fin n)} :
    A ∈ katona n t k ↔ A.card ≤ k ∧ (coreSize n t + t) / 2 ≤ (A ∩ core n t).card := by
  simp [katona]

theorem parity (h : t ≤ n) : coreSize n t = n ∨ coreSize n t + 1 = n := by
  unfold coreSize
  omega

theorem even_core (h : coreSize n t = n) : core n t = univ := by
  ext i
  simp [core, h]

theorem odd_core (h : coreSize n t + 1 = n) (A : Finset (Fin n)) :
    A ∩ core n t = A.erase ⟨coreSize n t, by omega⟩ := by
  ext i
  simp [core, Fin.ext_iff]
  have := i.isLt
  grind

theorem card_core (h : t ≤ n) : (core n t).card = coreSize n t := by
  rcases parity h with he|ho
  · simp [even_core he, he]
  · simpa [card_erase_of_mem, show n - 1 = coreSize n t by omega] using
      congrArg Finset.card (odd_core ho univ)

theorem admissible (h : t ≤ n) : Admissible t k (katona n t k) := by
  refine ⟨fun A ha => (mem_katona.mp ha).1, ?_⟩
  intro A ha B hb
  have hA := (mem_katona.mp ha).2
  have hB := (mem_katona.mp hb).2
  have hu := card_le_card (show (A ∩ core n t) ∪ (B ∩ core n t) ⊆ core n t by grind)
  rw [card_core h] at hu
  have hi := card_le_card (show (A ∩ core n t) ∩ (B ∩ core n t) ⊆ A ∩ B by grind)
  have := card_union_add_card_inter (A ∩ core n t) (B ∩ core n t)
  unfold coreSize at *
  omega

theorem full_win (ht : 1 ≤ t) (h : t ≤ n) : Wins n t n := by
  refine ⟨h, le_rfl, admissible h, ?_⟩
  intro F hF
  have hb := card_le_katonaBound_of_isTIntersecting ht
    (show t ≤ Fintype.card (Fin n) by simpa) (ℱ := F) (fun A hA B hB => hF.2 A hA B hB)
  rw [Fintype.card_fin] at hb
  apply hb.trans
  rcases parity h with he|ho
  · have e : katona n t n = katonaEvenFamily (Fin n) t := by
      ext A
      have ha : A.card ≤ n := by simpa using A.card_le_univ
      simp [mem_katona, katonaEvenFamily, ha, even_core he, he]
    rw [e, card_katonaEvenFamily, Fintype.card_fin, katonaBound_of_even]
    exact ⟨t + (n-t)/2, by unfold coreSize at he; omega⟩
  · let x : Fin n := ⟨coreSize n t, by omega⟩
    have e : katona n t n = katonaOddFamily x t := by
      ext A
      have ha : A.card ≤ n := by simpa using A.card_le_univ
      simp [mem_katona, katonaOddFamily, ha, odd_core ho, x,
        show n + t - 1 = coreSize n t + t by omega]
    rw [e, card_katonaOddFamily, Fintype.card_fin, katonaBound_of_odd]
    exact ⟨t + (n-t)/2, by unfold coreSize at ho; omega⟩

theorem least (ht : 1 ≤ t) (h : t ≤ n) :
    IsLeast {k | Wins n t k} (threshold n t) :=
  ⟨Nat.sInf_mem ⟨n, full_win ht h⟩, fun _ hk => Nat.sInf_le hk⟩

theorem large (h : t ≤ n) {A : Finset (Fin n)}
    (ha : (coreSize n t + t)/2 < A.card) (hk : A.card ≤ k) : A ∈ katona n t k := by
  refine mem_katona.mpr ⟨hk, ?_⟩
  rcases parity h with he|ho
  · rw [even_core he, inter_univ]; omega
  · rw [odd_core ho]
    exact le_trans (by omega : (coreSize n t + t)/2 ≤ A.card - 1) pred_card_le_card_erase

theorem persists (hw : Wins n t k) (hkl : k ≤ l) (hl : l ≤ n)
    (hk : (coreSize n t + t)/2 ≤ k) : Wins n t l := by
  have h := hw.1.trans hw.2.1
  refine ⟨hw.1.trans hkl, hl, admissible h, ?_⟩
  intro F hF
  let G := F.filter fun A => A.card ≤ k
  have hg : Admissible t k G := ⟨fun A ha => (mem_filter.mp ha).2,
    fun A ha B hb => hF.2 A (mem_filter.mp ha).1 B (mem_filter.mp hb).1⟩
  have sub : F \ G ⊆ katona n t l \ katona n t k := by
    intro A ha
    obtain ⟨hf, hn⟩ := mem_sdiff.mp ha
    have hh : k < A.card := lt_of_not_ge fun he => hn (mem_filter.mpr ⟨hf, he⟩)
    exact mem_sdiff.mpr ⟨large h (hk.trans_lt hh) (hF.1 A hf),
      fun he => hh.not_ge (mem_katona.mp he).1⟩
  have sub' : katona n t k ⊆ katona n t l := fun A ha =>
    mem_katona.mpr ⟨(mem_katona.mp ha).1.trans hkl, (mem_katona.mp ha).2⟩
  have hb := card_le_card sub
  have hgf : G ⊆ F := filter_subset _ _
  rw [card_sdiff_of_subset hgf, card_sdiff_of_subset sub'] at hb
  have h1 := hw.2.2.2 G hg
  have h2 := card_le_card sub'
  omega
end TruncatedKatona
