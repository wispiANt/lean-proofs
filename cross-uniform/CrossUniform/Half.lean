module

public import CrossUniform.Basic

@[expose] public section

open Finset
namespace CrossUniform
variable {n k : ℕ} {A B : Family n}

def opposite (F : Finset (Fin n)) := univ \ F

@[simp] theorem opposite_twice (F : Finset (Fin n)) : opposite (opposite F) = F :=
  Finset.sdiff_sdiff_eq_self (subset_univ _)

theorem opposite_mem (hn : n = 2*k) {F : Finset (Fin n)} (hf : F ∈ layer n k) :
    opposite F ∈ layer n k := by
  rw [mem_layer, opposite, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, mem_layer.mp hf]
  omega

def partner (k : ℕ) (A : Family n) :=
  (layer n k).filter fun G => opposite G ∉ A

theorem partner_size (hn : n = 2*k) (ha : A ⊆ layer n k) :
    (partner k A).card + A.card = n.choose k := by
  have inj : Function.Injective (opposite (n := n)) :=
    Function.LeftInverse.injective opposite_twice
  have he : partner k A = layer n k \ A.image opposite := by
    ext G
    simp only [partner, mem_filter, mem_sdiff, mem_image]
    have : (∃ F ∈ A, opposite F = G) ↔ opposite G ∈ A := by
      constructor
      · rintro ⟨F,hf,rfl⟩
        simpa
      · exact fun h => ⟨_, h, opposite_twice _⟩
    rw [this]
  have sub : A.image opposite ⊆ layer n k := by
    intro G hg
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hg
    exact opposite_mem hn (ha hf)
  rw [he, ← card_layer, ← card_image_of_injective A inj]
  exact card_sdiff_add_card_eq_card sub

theorem half_cross (hn : n = 2*k) :
    admissible k 1 A B ↔ A ⊆ layer n k ∧ B ⊆ partner k A := by
  constructor
  · rintro ⟨ha,hb,h⟩
    refine ⟨ha, fun G hg => mem_filter.mpr ⟨hb hg, ?_⟩⟩
    intro hx
    have hz := h _ hx G hg
    have he : opposite G ∩ G = ∅ := by ext; simp [opposite]
    simp [he] at hz
  · rintro ⟨ha,hb⟩
    refine ⟨ha, Subset.trans hb (filter_subset _ _), ?_⟩
    intro F hf G hg
    obtain ⟨hG,hx⟩ := mem_filter.mp (hb hg)
    by_contra! hl
    have he : F ∩ G = ∅ := card_eq_zero.mp (by omega)
    have hs : F ⊆ opposite G := by
      intro x h
      refine mem_sdiff.mpr ⟨mem_univ _, fun hx' => ?_⟩
      have hm := mem_inter.mpr ⟨h,hx'⟩
      rw [he] at hm
      exact notMem_empty _ hm
    have heq := eq_of_subset_of_card_le hs
      ((mem_layer.mp (opposite_mem hn hG)).le.trans (mem_layer.mp (ha hf)).ge)
    exact hx (heq ▸ hf)

theorem half_sum (hn : n = 2*k) (h : admissible k 1 A B) :
    A.card + B.card ≤ n.choose k := by
  obtain ⟨ha,hb⟩ := (half_cross hn).mp h
  have := partner_size hn ha
  have := card_le_card hb
  omega

theorem half_C (hk : 1 ≤ k) (hn : n = 2*k) : 2 * C n k 1 = n.choose k := by
  have hu : C n k 1 ≤ n.choose k / 2 := by
    apply C_le
    intro j _ S hs
    have := half_sum hn (model_admissible (k := k) hs)
    omega
  let x : Fin n := ⟨0, by omega⟩
  let A := model k 1 0 {x}
  have he : partner k A = A := by
    have test (F : Finset (Fin n)) : F ∈ A ↔ F ∈ layer n k ∧ x ∈ F := by
      by_cases hx : x ∈ F
      · simp [A, model, hx]
      · have emp : F ∩ {x} = ∅ := by ext y; by_cases h : y = x <;> simp [h,hx]
        simp [A, model, emp, hx]
    ext F
    rw [partner, mem_filter, test, test]
    by_cases hf : F ∈ layer n k
    · have ho := opposite_mem hn hf
      simp only [hf, ho, true_and]
      simp [opposite]
    · simp [hf]
  have hs := partner_size hn (show A ⊆ layer n k from model_sub)
  rw [he] at hs
  have hl : A.card ≤ C n k 1 := model_le_C (Nat.zero_le _) (by simp)
  omega

theorem product_half {a b c : ℕ} (h : a+b ≤ 2*c) :
    a*b ≤ c^2 ∧ (a*b = c^2 → a = c ∧ b = c) := by
  have hs : (a+b)^2 ≤ (2*c)^2 := Nat.pow_le_pow_left h 2
  have aux (x y : ℕ) (hlt : x < y) (hs' : (x+y)^2 ≤ (2*c)^2) : x*y < c^2 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hlt.le
    subst y
    have hd' : 0 < d := by omega
    have hp := Nat.mul_pos hd' hd'
    grind
  rcases lt_trichotomy a b with h' | h' | h'
  · have hl := aux a b h' hs
    exact ⟨hl.le, fun e => (hl.ne e).elim⟩
  · subst b
    have hl : a ≤ c := by omega
    refine ⟨by rw [Nat.pow_two]; exact Nat.mul_le_mul hl hl, fun e => ?_⟩
    have hac : a = c := by
      by_contra he
      have hlt : a < c := by omega
      rw [Nat.pow_two] at e
      exact (Nat.mul_self_lt_mul_self hlt).ne e
    exact ⟨hac,hac⟩
  · rw [Nat.add_comm] at hs
    have hl := aux b a h' hs
    rw [Nat.mul_comm] at hl
    exact ⟨hl.le, fun e => (hl.ne e).elim⟩

theorem half (hk : 1 ≤ k) (hn : n = 2*k) (A B : Family n) :
    (admissible k 1 A B → A.card * B.card ≤ C n k 1 ^ 2) ∧
    ((admissible k 1 A B ∧ A.card * B.card = C n k 1 ^ 2) ↔ extremal k 1 A B) := by
  have hc := half_C hk hn
  have aux (h : admissible k 1 A B) := product_half ((half_sum hn h).trans hc.ge)
  rw [extremal, ite_eq_right (by omega : ¬ n+1 ≤ 2*k), ite_eq_left (And.intro rfl hn)]
  refine ⟨fun h => (aux h).1, ?_⟩
  constructor
  · rintro ⟨h,he⟩
    obtain ⟨ha,hb⟩ := (half_cross hn).mp h
    obtain ⟨ea,eb⟩ := (aux h).2 he
    have := partner_size hn ha
    exact ⟨ha, by omega, eq_of_subset_of_card_le hb (show (partner k A).card ≤ B.card by omega)⟩
  · rintro ⟨ha,ea,rfl⟩
    change admissible k 1 A (partner k A) ∧ A.card * (partner k A).card = _
    have := partner_size hn ha
    refine ⟨(half_cross hn).mpr ⟨ha, Subset.rfl⟩, ?_⟩
    rw [show (partner k A).card = C n k 1 by omega, show A.card = C n k 1 by omega, Nat.pow_two]

end CrossUniform
