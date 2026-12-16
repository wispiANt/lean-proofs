module

public import FK.Basic

@[expose] public section

/-! The Hilton–Milner construction with one unrestricted star. -/

open Finset

namespace FK

variable {n k : ℕ} {a b : Fin n} {B X : Finset (Fin n)}

theorem mem_hm : X ∈ hm k a b B ↔
    X = B ∨ (X.card = k ∧ (a ∈ X ∨ b ∈ X ∧ ¬ Disjoint X B)) := by
  simp [hm, mem_powersetCard]

/-- Count all sets meeting the pair, remove the sets meeting it just at
`b` and missing `B`, and add the exceptional set. -/
theorem hm_card (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    (hab : a ≠ b) (ha : a ∉ B) (hb : b ∉ B) (hc : B.card = k) :
    (hm k a b B).card = hmSize n k := by
  let both := (univ : Finset (Fin n)).powersetCard k \ ({a, b} : Finset (Fin n))ᶜ.powersetCard k
  let bad := (insert a B)ᶜ.powersetCard k \ (insert b (insert a B))ᶜ.powersetCard k
  have mb {Y : Finset (Fin n)} : Y ∈ both ↔ Y.card = k ∧ (a ∈ Y ∨ b ∈ Y) := by
    simp only [both, mem_sdiff, mem_powersetCard, subset_univ, subset_compl_iff_disjoint_right,
      disjoint_insert_right, disjoint_singleton_right]
    tauto
  have md {Y : Finset (Fin n)} :
      Y ∈ bad ↔ Y.card = k ∧ a ∉ Y ∧ b ∈ Y ∧ Disjoint Y B := by
    simp only [bad, mem_sdiff, mem_powersetCard, subset_compl_iff_disjoint_right,
      disjoint_insert_right]
    tauto
  have sub : bad ⊆ both := by
    intro Y hy
    exact mb.mpr ⟨(md.mp hy).1, Or.inr (md.mp hy).2.2.1⟩
  have eq : hm k a b B = insert B (both \ bad) := by
    ext Y
    rw [mem_hm, mem_insert, mem_sdiff, mb, md]
    tauto
  have cb : both.card = n.choose k - (n - 2).choose k := by
    unfold both
    rw [card_sdiff_of_subset, card_powersetCard, card_powersetCard, card_compl, card_pair hab,
      card_univ, Fintype.card_fin]
    intro Y hy
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hy).2⟩
  have cd : bad.card = (n - 2 - k).choose (k - 1) := by
    unfold bad
    rw [card_sdiff_of_subset, card_powersetCard, card_powersetCard, card_compl, card_compl,
      card_insert_of_notMem (show b ∉ insert a B by simp [hab.symm, hb]),
      card_insert_of_notMem ha, hc, Fintype.card_fin]
    · rw [show n - (k + 1) = (n - 2 - k) + 1 by omega,
        show n - (k + 1 + 1) = n - 2 - k by omega]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [Nat.choose_succ_succ, Nat.add_sub_cancel, Nat.succ_sub_one]
    · intro Y hy
      simp only [mem_powersetCard, subset_compl_iff_disjoint_right, disjoint_insert_right] at hy ⊢
      tauto
  have le := card_le_card sub
  rw [eq, card_insert_of_notMem, card_sdiff_of_subset sub, hmSize]
  · omega
  · simp [mb, ha, hb]

private theorem hm_star (hk : 2 ≤ k) (ha : a ∉ X) (hx : k ≤ n - X.card) :
    ∃ Y ∈ hm k a b B, Disjoint Y X := by
  obtain ⟨Y, h, hy, cy⟩ := exists_subsuperset_card_eq
    (show ({a} : Finset (Fin n)) ⊆ Xᶜ by simp [ha])
    (show ({a} : Finset (Fin n)).card ≤ k by simp; omega)
    (by simpa [card_compl] using hx)
  exact ⟨Y, mem_hm.mpr (.inr ⟨cy, .inl (h (mem_singleton_self a))⟩),
    subset_compl_iff_disjoint_right.mp hy⟩

theorem hm_admissible (hk : 2 ≤ k) (hn : 3 * k ≤ n)
    (hab : a ≠ b) (ha : a ∉ B) (hb : b ∉ B) (hc : B.card = k) :
    Admissible k (hm k a b B) := by
  have hB : B ∈ hm k a b B := mem_hm.mpr (.inl rfl)
  constructor
  · intro Y hy
    rcases mem_hm.mp hy with rfl | h
    · exact hc
    · exact h.1
  · have meet : ∀ Y ∈ hm k a b B, ∀ Z ∈ hm k a b B,
        Disjoint Y Z → a ∈ Y ∨ a ∈ Z := by
      intro Y hy Z hz d
      by_contra! h
      rcases mem_hm.mp hy with rfl | ⟨_, ay | ⟨by', dy⟩⟩ <;>
        rcases mem_hm.mp hz with rfl | ⟨_, az | ⟨bz, dz⟩⟩
      all_goals first
        | exact False.elim (h.1 ay)
        | exact False.elim (h.2 az)
        | exact dy d
        | exact dz d.symm
        | exact disjoint_left.mp d by' bz
        | simp at d; simp [d] at hc; omega
    rintro ⟨U, hu, V, hv, W, hw, uv, uw, vw⟩
    have := meet U hu V hv uv
    have := meet U hu W hw uw
    have := meet V hv W hw vw
    grind [disjoint_left]
  · obtain ⟨Y, hy, d⟩ := hm_star (b := b) (B := B) hk ha (by omega)
    exact ⟨Y, hy, B, hB, d⟩
  · intro T ht
    by_cases at' : a ∈ T
    · by_cases bt : b ∈ T
      · have e := eq_of_subset_of_card_le (show ({a, b} : Finset (Fin n)) ⊆ T by simp [insert_subset_iff, at', bt])
          (by rw [card_pair hab]; exact ht)
        exact ⟨B, hB, by rw [← e]; simp [ha, hb]⟩
      · have ns : ¬ B ⊆ T := by
          intro s
          have := card_le_card (insert_subset at' s)
          rw [card_insert_of_notMem ha] at this
          omega
        obtain ⟨z, hz, zt⟩ := not_subset.mp ns
        obtain ⟨Y, h, hy, cy⟩ := exists_subsuperset_card_eq
          (show ({b, z} : Finset (Fin n)) ⊆ Tᶜ by simp [insert_subset_iff, bt, zt])
          (show ({b, z} : Finset (Fin n)).card ≤ k by
            rcases card_pair_eq_one_or_two (a := b) (b := z) with h | h <;> omega)
          (by rw [card_compl, Fintype.card_fin]; omega)
        exact ⟨Y, mem_hm.mpr (.inr ⟨cy, .inr ⟨h (by simp),
          fun d => disjoint_left.mp d (h (by simp : z ∈ ({b, z} : Finset (Fin n)))) hz⟩⟩),
          subset_compl_iff_disjoint_right.mp hy⟩
    · exact hm_star hk at' (by omega)

theorem exists_hm (hk : 2 ≤ k) (hn : 3 * k ≤ n) :
    ∃ (a b : Fin n) (B : Finset (Fin n)), Admissible k (hm k a b B) ∧
      (hm k a b B).card = hmSize n k := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨B, hs, hc⟩ := exists_subset_card_eq
    (show k ≤ ({a, b} : Finset (Fin n))ᶜ.card by
      rw [card_compl, Fintype.card_fin, card_pair hab]; omega)
  have ha : a ∉ B := fun h => mem_compl.mp (hs h) (by simp)
  have hb : b ∉ B := fun h => mem_compl.mp (hs h) (by simp)
  exact ⟨a, b, B, hm_admissible hk hn hab ha hb hc, hm_card hk hn hab ha hb hc⟩

end FK
