module

public import Plagne.Transfer

@[expose] public section


/-! # Restricted doubling in 2-groups loses at most one (informal-proof.md, section 3) -/

open Finset
open scoped Pointwise Classical

namespace Plagne

universe w

variable {G : Type*} [AddCommGroup G]

/-- Splitting along an index-two subgroup: sums across the two parts are restricted sums and
avoid the subgroup, while restricted sums inside one part lie in it. -/
lemma split_card {G₀ : AddSubgroup G} (h2 : G₀.index = 2) (X W : Finset G) (hW : W ⊆ X)
    (hWin : (∀ y ∈ W, y ∈ G₀) ∨ (∀ y ∈ W, y ∉ G₀)) :
    #(rs W) + #(X.filter (· ∈ G₀) + X.filter (· ∉ G₀)) ≤ #(rs X) := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    apply union_subset (rs_mono hW)
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    simp only [mem_filter] at hx hy
    exact mem_rs.mpr ⟨x, hx.1, y, hy.1, fun e => hy.2 (e ▸ hx.2), rfl⟩
  · rw [disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, y, hy, -, rfl⟩ := mem_rs.mp hz
    obtain ⟨a, ha, b, hb, e⟩ := mem_add.mp hz'
    simp only [mem_filter] at ha hb
    have h1 : x + y ∈ G₀ := by
      rcases hWin with h | h
      · exact G₀.add_mem (h x hx) (h y hy)
      · exact index_two_add h2 (h x hx) (h y hy)
    exact index_two_add_not h2 ha.2 hb.2 (e ▸ h1)

theorem two_group : ∀ (n : ℕ) (G : Type w) [AddCommGroup G] [Finite G], Nat.card G = 2 ^ n →
    ∀ X : Finset G, X.Nonempty → 2 ^ Nat.clog 2 #X ≤ #(rs X) + 1 := by
  intro n
  induction n with
  | zero =>
    intro G _ _ hG X hX
    have : #X ≤ 1 := by
      have := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card] at hG
      simpa [hG] using card_le_univ X
    rw [Nat.clog_of_right_le_one this]; simp
  | succ n ih =>
  intro G _ _ hG X hX
  by_cases p2 : #X ≤ 2
  · rcases Nat.lt_or_ge #X 2 with h | h
    · rw [Nat.clog_of_right_le_one (by omega)]; simp
    · have : #X = 2 := by omega
      rw [this, Nat.clog_eq_one le_rfl le_rfl]
      have := card_pos.mpr (rs_nonempty (le_of_eq this.symm)); omega
  obtain ⟨G₀, h2, hc⟩ := exists_index_two (G := G) ⟨2 ^ n, by rw [hG]; ring⟩
  have hG₀ : Nat.card G₀ = 2 ^ n := by rw [hG, pow_succ] at hc; omega
  -- induction applied inside a coset of `G₀`
  have ihc : ∀ (x : G) (Y : Finset G), (∀ y ∈ Y, y - x ∈ G₀) → Y.Nonempty →
      2 ^ Nat.clog 2 #Y ≤ #(rs Y) + 1 := by
    intro x Y hY hne
    obtain ⟨Y', h1, h2', -⟩ := sub_copy hY
    rw [← h1, ← h2']
    exact ih G₀ hG₀ Y' (card_pos.mp (h1 ▸ card_pos.mpr hne))
  set X₀ := X.filter (· ∈ G₀)
  set X₁ := X.filter (· ∉ G₀)
  by_cases e1 : X₁ = ∅
  · apply ihc 0 X _ hX
    intro y hy
    by_contra hn
    have : y ∈ X₁ := mem_filter.mpr ⟨hy, by simpa using hn⟩
    rw [e1] at this; simp at this
  obtain ⟨x₁, hx₁⟩ := nonempty_iff_ne_empty.mpr e1
  by_cases e0 : X₀ = ∅
  · apply ihc x₁ X _ hX
    intro y hy
    have hy1 : y ∉ G₀ := by
      intro hn
      have : y ∈ X₀ := mem_filter.mpr ⟨hy, hn⟩
      rw [e0] at this; simp at this
    exact index_two_sub h2 hy1 (mem_filter.mp hx₁).2
  have ne0 : X₀.Nonempty := nonempty_iff_ne_empty.mpr e0
  have ne1 : X₁.Nonempty := ⟨x₁, hx₁⟩
  have hsplit : #X₀ + #X₁ = #X := by
    exact card_filter_add_card_filter_not _
  -- the clog data
  set c := Nat.clog 2 #X with hcdef
  have cpos : 2 ≤ c := by
    rw [hcdef]
    have : 1 < Nat.clog 2 #X := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by simp; omega)
    omega
  have lowX : 2 ^ (c - 1) < #X := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
  -- the larger part
  have hW : ∃ W ⊆ X, W.Nonempty ∧ 2 ^ (c - 1) ≤ 2 ^ Nat.clog 2 #W ∧
      (∃ x, ∀ y ∈ W, y - x ∈ G₀) ∧ ((∀ y ∈ W, y ∈ G₀) ∨ (∀ y ∈ W, y ∉ G₀)) := by
    have key : ∀ W : Finset G, 2 * #W ≥ #X → 2 ^ (c - 1) ≤ 2 ^ Nat.clog 2 #W := by
      intro W hWc
      apply Nat.pow_le_pow_right two_pos
      have : 2 ^ (c - 2) < #W := by
        have : 2 ^ (c - 1) = 2 * 2 ^ (c - 2) := by
          rw [← pow_succ']; congr 1; omega
        omega
      have := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr this
      omega
    rcases le_total #X₁ #X₀ with h | h
    · refine ⟨X₀, filter_subset _ _, ne0, key _ (by omega), ⟨0, fun y hy => ?_⟩,
        Or.inl fun y hy => (mem_filter.mp hy).2⟩
      simpa using (mem_filter.mp hy).2
    · refine ⟨X₁, filter_subset _ _, ne1, key _ (by omega),
        ⟨x₁, fun y hy => index_two_sub h2 (mem_filter.mp hy).2 (mem_filter.mp hx₁).2⟩,
        Or.inr fun y hy => (mem_filter.mp hy).2⟩
  obtain ⟨W, hWX, neW, hWpow, ⟨x, hx⟩, hWin⟩ := hW
  have b1 := ihc x W hx neW
  have b2 := split_card h2 X W hWX hWin
  -- Kneser on the cross sums
  have b3 : 2 ^ (c - 1) ≤ #(X₀ + X₁) := by
    have hk := kneser_ceil ne0 ne1
    set k := #(X₀ + X₁).addStabilizer
    have kpos : 0 < k := card_stab_pos _ (ne0.add ne1)
    have kdvd : k ∣ 2 ^ (n + 1) := hG ▸ card_stab_dvd _ (ne0.add ne1)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp kdvd
    have m0 := ceil_mul_ge #X₀ k kpos
    have m1 := ceil_mul_ge #X₁ k kpos
    rcases Nat.lt_or_ge (c - 1) j with hlt | hle
    · have : 2 ^ (c - 1) < k := hj ▸ Nat.pow_lt_pow_right one_lt_two hlt
      have : k ≤ ((#X₀ - 1) / k + (#X₁ - 1) / k + 1) * k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    · obtain ⟨t, ht⟩ : k ∣ 2 ^ (c - 1) := hj ▸ Nat.pow_dvd_pow 2 hle
      set a0 := (#X₀ - 1) / k
      set a1 := (#X₁ - 1) / k
      have : t < a0 + a1 + 2 := by
        have e : k * (a0 + a1 + 2) = (a0 + 1) * k + (a1 + 1) * k := by ring
        have : k * t < k * (a0 + a1 + 2) := by linarith
        exact Nat.lt_of_mul_lt_mul_left this
      have : k * t ≤ k * (a0 + a1 + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [ht]; exact this.trans (by rw [mul_comm]; exact hk)
  have : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ']; congr 1; omega
  linarith

/-- In terms of u: in a 2-group the loss is at most one. -/
theorem two_group_u (G : Type w) [AddCommGroup G] [Finite G] {n : ℕ} (hG : Nat.card G = 2 ^ n)
    (X : Finset G) (hX : X.Nonempty) : u (Nat.card G) #X ≤ #(rs X) + 1 := by
  have h := two_group n G hG X hX
  have hle : #X ≤ 2 ^ n := by
    have := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hG
    exact hG ▸ card_le_univ X
  have hc : Nat.clog 2 #X ≤ n := Nat.clog_le_of_le_pow hle
  refine (u_le_pow (card_pos.mpr hX) (Nat.le_pow_clog one_lt_two _) ?_).trans h
  rw [hG]; exact Nat.pow_dvd_pow 2 hc

end Plagne
