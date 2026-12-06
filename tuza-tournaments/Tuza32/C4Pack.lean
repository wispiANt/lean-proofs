module

public import Tuza32.C4Sum

@[expose] public section

/-!
# Tuza 32, `n ≡ 4 (mod 12)`: one state gives a packing (anchored Theorem A)

For a state `(uO, c, s)` whose out-side has exactly `outdeg x` labels, lean6's `theoremP` with the design
triangles of `FSpec (12t+28) B` and the `6t+13` triangles `{x, 2+2i, 3+2i}` (always transitive: both
labels of a pair lie on one side) gives a packing of at least `⌈6t+13 + ∑_b ff (#b on O)⌉` triangles.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C4

open Tuza32 Tuza32.Margin

section Count

variable (t : ℕ)

lemma sum_range_mul4 (F : ℕ → ℕ) (m : ℕ) :
    ∑ x ∈ range (m * 4), F x = ∑ j ∈ range m, ∑ q ∈ range 4, F (4 * j + q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * 4 = m * 4 + 4 by ring, sum_range_add, ih, sum_range_succ (n := m)]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    congr 1
    ring

lemma jN_dip (j : Fin (3 * t + 3)) (q : ℕ) (hq : q < 4) : jN t (16 + (4 * j.val + q)) = j := by
  apply Fin.ext
  simp only [jN]
  have := j.isLt
  rw [show 16 + (4 * j.val + q) - 16 = 4 * j.val + q by omega,
    show (4 * j.val + q) / 4 = j.val by omega]
  exact min_eq_left (by omega)

lemma rN_dip (j q : ℕ) (hq : q < 4) : rN (16 + (4 * j + q)) = decide (2 ≤ q) := by
  unfold rN
  rw [show 16 + (4 * j + q) - 16 = 4 * j + q by omega]
  interval_cases q <;> simp <;> omega

/-- The out-side of a state has `uO + 2·(special pairs on O) + 2d + 2|Z|` labels. -/
lemma card_lab1 (uO : Bool) (c : ℕ → Bool) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool)) :
    (univ.filter fun v : Fin (12 * t + 28) => labN t uO c s v = 1).card =
      uO.toNat + 2 * (∑ i ∈ range 7, (c i).toNat) + 2 * (3 * t + 3) + 2 * s.1.card := by
  set g : ℕ → ℕ := fun i => if i = 0 then 0 else (sideN t uO c s i).toNat with hg
  rw [card_filter]
  have e : ∀ v : Fin (12 * t + 28), (if labN t uO c s v = 1 then 1 else 0) = g v.val := by
    intro v
    simp only [labN, hg]
    by_cases h0 : v.val = 0
    · simp [h0]
    · rcases Bool.eq_false_or_eq_true (sideN t uO c s v.val) with hs | hs <;> simp [h0, hs]
  rw [sum_congr rfl fun v _ => e v, Fin.sum_univ_eq_sum_range g (12 * t + 28),
    show 12 * t + 28 = 16 + (3 * t + 3) * 4 by ring, sum_range_add, sum_range_mul4]
  have hdip : ∀ j : Fin (3 * t + 3), ∑ q ∈ range 4, g (16 + (4 * j.val + q)) =
      2 + 2 * (decide (j ∈ s.1)).toNat := by
    intro j
    have hs : ∀ q, q < 4 → g (16 + (4 * j.val + q)) =
        (decide (j ∈ s.1) || (s.2 j == decide (2 ≤ q))).toNat := by
      intro q hq
      simp only [hg, sideN]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), jN_dip t j q hq, rN_dip j.val q hq]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      hs 0 (by norm_num), hs 1 (by norm_num), hs 2 (by norm_num), hs 3 (by norm_num)]
    cases decide (j ∈ s.1) <;> cases s.2 j <;> decide
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ q ∈ range 4, g (16 + (4 * j + q))) (3 * t + 3),
    sum_congr rfl fun j _ => hdip j, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_sum]
  have hZ : ∑ j : Fin (3 * t + 3), (decide (j ∈ s.1)).toNat = s.1.card := by
    rw [show (∑ j : Fin (3 * t + 3), (decide (j ∈ s.1)).toNat) =
        ∑ j : Fin (3 * t + 3), if j ∈ s.1 then 1 else 0 from
        sum_congr rfl fun j _ => by by_cases h : j ∈ s.1 <;> simp [h]]
    rw [sum_boole, filter_mem_eq_inter, univ_inter]
    rfl
  rw [hZ]
  simp [sum_range_succ, hg, sideN]
  ring

end Count

/-! ## The `x`-blocks -/

section Blocks

variable (t : ℕ)

/-- The triangle `{x, 2+2i, 3+2i}` of pair `i`. -/
def Xb (i : Fin (6 * t + 13)) : Finset (Fin (12 * t + 28)) :=
  {⟨0, by omega⟩, ⟨2 + 2 * i.val, by omega⟩, ⟨3 + 2 * i.val, by omega⟩}

lemma side_pair (uO : Bool) (c : ℕ → Bool) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool))
    (i : ℕ) : sideN t uO c s (2 + 2 * i) = sideN t uO c s (3 + 2 * i) := by
  unfold sideN
  have h1 : 2 + 2 * i ≠ 1 := by omega
  have h1' : 3 + 2 * i ≠ 1 := by omega
  simp only [h1, h1', ↓reduceIte]
  by_cases h : 2 + 2 * i < 16
  · have h' : 3 + 2 * i < 16 := by omega
    simp only [h, h', ↓reduceIte]
    rw [show (2 + 2 * i - 2) / 2 = (3 + 2 * i - 2) / 2 by omega]
  · have h' : ¬ 3 + 2 * i < 16 := by omega
    simp only [h, h', ↓reduceIte]
    have hj : jN t (2 + 2 * i) = jN t (3 + 2 * i) := by
      apply Fin.ext
      simp only [jN]
      rw [show (3 + 2 * i - 16) / 4 = (2 + 2 * i - 16) / 4 by omega]
    have hr : rN (2 + 2 * i) = rN (3 + 2 * i) := by
      unfold rN
      rw [show (3 + 2 * i - 16) / 2 = (2 + 2 * i - 16) / 2 by omega]
    rw [hj, hr]

lemma Xb_ne (i : Fin (6 * t + 13)) :
    (⟨0, by omega⟩ : Fin (12 * t + 28)) ≠ ⟨2 + 2 * i.val, by omega⟩ ∧
      (⟨0, by omega⟩ : Fin (12 * t + 28)) ≠ ⟨3 + 2 * i.val, by omega⟩ ∧
      (⟨2 + 2 * i.val, by omega⟩ : Fin (12 * t + 28)) ≠ ⟨3 + 2 * i.val, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [Fin.mk.injEq] at h <;> omega

lemma mem_Xb {i : Fin (6 * t + 13)} {a : Fin (12 * t + 28)} :
    a ∈ Xb t i ↔ a.val = 0 ∨ a.val = 2 + 2 * i.val ∨ a.val = 3 + 2 * i.val := by
  simp only [Xb, mem_insert, mem_singleton, Fin.ext_iff]

end Blocks

/-! ## One state -/

lemma card_split3' {α : Type*} [DecidableEq α] (f : α → Fin 3) (S : Finset α) :
    S.card = (S.filter fun v => f v = 0).card + (S.filter fun v => f v = 1).card +
      (S.filter fun v => f v = 2).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_three]

/-- **One state gives a packing.** -/
theorem pack_state (t : ℕ) {B : Finset (Finset (Fin (12 * t + 28)))} (hB : Spec.FSpec (12 * t + 28) B)
    {adj : Fin (12 * t + 28) → Fin (12 * t + 28) → Prop} (hT : IsTournament adj) (x : Fin (12 * t + 28))
    (uO : Bool) (c : ℕ → Bool) (s : Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool))
    (hcnt : uO.toNat + 2 * (∑ i ∈ range 7, (c i).toNat) + 2 * (3 * t + 3) + 2 * s.1.card =
      outdeg adj x) :
    ∃ P, IsPacking adj P ∧
      ⌈(6 * (t : ℚ) + 13) + ∑ b ∈ B, ff adj x ((b.filter fun v => labN t uO c s v = 1).card)⌉ ≤
        (P.card : ℤ) := by
  set lab := labN t uO c s
  have hlab0 : ∀ v, lab v = 0 ↔ v.val = 0 := by
    intro v
    simp only [lab, labN]
    by_cases h : v.val = 0
    · simp [h]
    · rw [if_neg h]; cases sideN t uO c s v.val <;> simp [h]
  -- class counts
  have c0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adj x v = 1).card = outdeg adj x := card_Oset (adj := adj) x hT
  have ctot := card_split3' (col adj x) (univ : Finset (Fin (12 * t + 28)))
  have l0 : (univ.filter fun v => lab v = 0).card = 1 := by
    rw [card_eq_one]
    refine ⟨⟨0, by omega⟩, ?_⟩
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton, hlab0, Fin.ext_iff, Fin.val_mk]
  have l1 : (univ.filter fun v => lab v = 1).card = outdeg adj x := by
    rw [← hcnt]; exact card_lab1 t uO c s
  have ltot := card_split3' lab (univ : Finset (Fin (12 * t + 28)))
  have hcnt' : ∀ k, (univ.filter fun v => lab v = k).card = (univ.filter fun v => col adj x v = k).card := by
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · rw [l0, c0]
    · rw [l1, c1]
    · omega
  obtain ⟨σ0, hσ0⟩ := exists_perm_fibers lab (col adj x) hcnt'
  -- blocks
  let blk : ({b // b ∈ B} ⊕ Fin (6 * t + 13)) → Finset (Fin (12 * t + 28)) :=
    Sum.elim (fun b => b.1) (fun i => Xb t i)
  have hXB : ∀ b ∈ B, ∀ i : Fin (6 * t + 13), (b ∩ Xb t i).card ≤ 1 := by
    intro b hb i
    obtain ⟨-, h0, hp⟩ := tri_facts hB hb
    rw [card_le_one]
    intro a ha a' ha'
    rw [mem_inter, mem_Xb] at ha ha'
    have g0 := h0 a ha.1
    have g0' := h0 a' ha'.1
    by_contra hne
    have := hp a ha.1 a' ha'.1 hne (by omega) (by omega)
    omega
  have hblk : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 1 := by
    rintro (b | i) (b' | j) hij
    · show (b.1 ∩ b'.1).card ≤ 1
      rw [card_le_one]
      intro a ha a' ha'
      by_contra hne
      have hadj := (hB.td.1 b.1 b.2).2 a (mem_inter.1 ha).1 a' (mem_inter.1 ha').1 hne
      obtain ⟨blk0, -, huniq⟩ := hB.td.2 a a' hadj
      have e1 := huniq b.1 ⟨b.2, (mem_inter.1 ha).1, (mem_inter.1 ha').1⟩
      have e2 := huniq b'.1 ⟨b'.2, (mem_inter.1 ha).2, (mem_inter.1 ha').2⟩
      exact hij (congrArg Sum.inl (Subtype.ext (e1.trans e2.symm)))
    · exact hXB b.1 b.2 j
    · show (Xb t i ∩ b'.1).card ≤ 1
      rw [inter_comm]; exact hXB b'.1 b'.2 i
    · show (Xb t i ∩ Xb t j).card ≤ 1
      have hij' : i.val ≠ j.val := fun h => hij (congrArg Sum.inr (Fin.ext h))
      rw [card_le_one]
      intro a ha a' ha'
      rw [mem_inter, mem_Xb, mem_Xb] at ha ha'
      apply Fin.ext
      omega
  obtain ⟨σ, -, P, hP, -, hcard⟩ := theoremP hT blk hblk univ (fun _ => 0)
    (fun i hi => (hi (mem_univ i)).elim) (col adj x) lab ⟨σ0, hσ0⟩
  refine ⟨P, hP, ?_⟩
  simp only [compl_univ, sum_empty, zero_add] at hcard
  have hD : ∀ b : {b // b ∈ B}, typeFrac adj (col adj x) lab (blk (Sum.inl b)) =
      ff adj x ((b.1.filter fun v => lab v = 1).card) := by
    intro b
    change typeFrac adj (col adj x) lab b.1 = _
    obtain ⟨hc3, h0, -⟩ := tri_facts hB b.2
    have hsp := card_split3' lab b.1
    have hb0 : (b.1.filter fun v => lab v = 0).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro v hv h
      exact h0 v hv ((hlab0 v).1 h)
    apply typeFrac_D x lab
    · exact hb0
    · rfl
    · omega
  have hXv : ∀ i : Fin (6 * t + 13), typeFrac adj (col adj x) lab (blk (Sum.inr i)) = 1 := by
    intro i
    obtain ⟨q1, q2, q3⟩ := Xb_ne t i
    have hne : (typeSets (col adj x) lab (blk (Sum.inr i))).Nonempty :=
      ⟨(blk (Sum.inr i)).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
    have hf : ∀ k, ((blk (Sum.inr i)).filter fun v => lab v = k).card =
        (if lab ⟨0, by omega⟩ = k then 1 else 0) + (if lab ⟨2 + 2 * i.val, by omega⟩ = k then 1 else 0) +
          (if lab ⟨3 + 2 * i.val, by omega⟩ = k then 1 else 0) := fun k =>
      card_filter_three q1 q2 q3 _
    have hs := side_pair t uO c s i.val
    have e0 : lab ⟨0, by omega⟩ = 0 := (hlab0 _).2 rfl
    have e2 : lab ⟨2 + 2 * i.val, by omega⟩ = if sideN t uO c s (3 + 2 * i.val) then 1 else 2 := by
      simp only [lab, labN]; rw [if_neg (by simp), hs]
    have e3 : lab ⟨3 + 2 * i.val, by omega⟩ = if sideN t uO c s (3 + 2 * i.val) then 1 else 2 := by
      simp only [lab, labN]; rw [if_neg (by simp)]
    apply typeFrac_X hT x lab _ hne
    · rw [hf, e0, e2, e3]
      cases sideN t uO c s (3 + 2 * i.val) <;> decide
    · rw [hf, hf, e0, e2, e3]
      cases sideN t uO c s (3 + 2 * i.val) <;> decide
  have hsum : ∑ i, typeFrac adj (col adj x) lab (blk i) =
      (6 * (t : ℚ) + 13) + ∑ b ∈ B, ff adj x ((b.filter fun v => lab v = 1).card) := by
    rw [Fintype.sum_sum_type, sum_congr rfl fun b _ => hD b, sum_congr rfl fun i _ => hXv i,
      sum_coe_sort B (fun b => ff adj x ((b.filter fun v => lab v = 1).card)),
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [← hsum]; exact hcard

end Tuza32.Margin.C4
