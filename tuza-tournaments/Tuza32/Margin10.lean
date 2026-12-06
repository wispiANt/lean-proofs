module

public import Tuza32.Cert10
public import Tuza32.Margin2

@[expose] public section

/-!
# Tuza 32: `P(n)` for every `n ≡ 10 (mod 12)`, `n ≥ 22`, given the design `FSpec n B` (Lemma D end to end)

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), the family `F(n)`
and the weak-duality certificate (tuza32-w6-opus-general/RESULT.md §1-2; tuza32-w7-sol-read/REVIEW.md),
Lemma B and the type-count argument (tuza32-w11-opus-lower/RESULT.md §1-2; tuza32-w12-sol-read/REVIEW.md).

The design hypothesis is lean11's `FSpec n B` (DesignSpec.lean) as it stands; `Fill.fdesign` supplies it for
every `n ≡ 10 (mod 12)` with `n ≥ 58`, and `fdesign_small` for `n = 22`.

`P_class10`: every tournament on `n ≡ 10 (mod 12)`, `n ≥ 22` vertices has an arc-disjoint packing of at
least `g(n) = ⌈⌊(n-1)²/4⌋/2⌉` transitive triangles, given `FSpec n B`.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C10

open Tuza32 Tuza32.Spec Tuza32.Margin Tuza32.Designs

lemma gN_class10 (t : ℕ) : gN (12 * t + 22) = (3 * t + 5) * (6 * t + 11) := by
  unfold gN
  have h1 : (12 * t + 22 - 1) ^ 2 = 4 * (36 * t ^ 2 + 126 * t + 110) + 1 := by
    rw [show 12 * t + 22 - 1 = 12 * t + 21 by omega]; ring
  rw [h1, show (3 * t + 5) * (6 * t + 11) = 18 * t ^ 2 + 63 * t + 55 by ring]
  generalize t ^ 2 = T
  omega

/-! ## The blocks: design triangles and x-triangles -/

/-- The x-triangle on pair `i`: `{x, 2+2i, 3+2i}`. -/
def Xb (t : ℕ) (i : Fin (6 * t + 10)) : Finset (Fin (12 * t + 22)) :=
  {⟨0, by omega⟩, ⟨2 + 2 * i.val, by omega⟩, ⟨3 + 2 * i.val, by omega⟩}

lemma mem_Xb {t : ℕ} {i : Fin (6 * t + 10)} {v : Fin (12 * t + 22)} :
    v ∈ Xb t i ↔ v.val = 0 ∨ v.val = 2 + 2 * i.val ∨ v.val = 3 + 2 * i.val := by
  simp only [Xb, mem_insert, mem_singleton, Fin.ext_iff]

variable {t : ℕ} {B : Finset (Finset (Fin (12 * t + 22)))}

lemma tri_of (hB : FSpec (12 * t + 22) B) {b : Finset (Fin (12 * t + 22))} (hb : b ∈ B) :
    b.card = 3 ∧ ∀ x ∈ b, ∀ y ∈ b, x ≠ y → Req (12 * t + 22) (min x.val y.val) (max x.val y.val) :=
  hB.td.1 b hb

lemma zero_notin (hB : FSpec (12 * t + 22) B) {b : Finset (Fin (12 * t + 22))} (hb : b ∈ B)
    {v : Fin (12 * t + 22)} (hv : v ∈ b) : v.val ≠ 0 := by
  intro h
  obtain ⟨h3, hadj⟩ := tri_of hB hb
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ b, w ≠ v := by
    by_contra hc; push_neg at hc
    have : b ⊆ {v} := fun w hw => mem_singleton.2 (hc w hw)
    have := card_le_card this; rw [card_singleton] at this; omega
  have := (hadj v hv w hw hwv.symm).1
  have : min v.val w.val = 0 := by rw [h]; simp
  omega

lemma inter_design (hB : FSpec (12 * t + 22) B) {b b' : Finset (Fin (12 * t + 22))} (hb : b ∈ B)
    (hb' : b' ∈ B) (hne : b ≠ b') : (b ∩ b').card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  by_contra huv
  rw [mem_inter] at hu hv
  have hadj : (fGraph (12 * t + 22)).Adj u v := (tri_of hB hb).2 u hu.1 v hv.1 huv
  obtain ⟨c, -, hc⟩ := hB.td.2 u v hadj
  exact hne ((hc b ⟨hb, hu.1, hv.1⟩).trans (hc b' ⟨hb', hu.2, hv.2⟩).symm)

lemma inter_X (hB : FSpec (12 * t + 22) B) {b : Finset (Fin (12 * t + 22))} (hb : b ∈ B)
    (i : Fin (6 * t + 10)) : (b ∩ Xb t i).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  by_contra huv
  rw [mem_inter, mem_Xb] at hu hv
  have hu0 := zero_notin hB hb hu.1
  have hv0 := zero_notin hB hb hv.1
  have hR := ((tri_of hB hb).2 u hu.1 v hv.1 huv).2.2.2.1
  apply hR
  have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
  rcases hu.2 with h | h | h <;> rcases hv.2 with h' | h' | h' <;> (try omega) <;>
  · rw [min_def, max_def]; split_ifs <;> (constructor <;> [omega; (unfold pidx; omega)])

lemma inter_XX (i j : Fin (6 * t + 10)) (hij : i ≠ j) : (Xb t i ∩ Xb t j).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  rw [mem_inter, mem_Xb, mem_Xb] at hu hv
  have : i.val ≠ j.val := fun h => hij (Fin.ext h)
  apply Fin.ext
  omega

/-! ## The anchored core -/

lemma toNat_cast (b : Bool) : ((b.toNat : ℕ) : ℚ) = if b then 1 else 0 := by cases b <;> simp

theorem sumNN (t k : ℚ) (e : Bool) : ∑ i ∈ range 4, NN t k e i = Ntot t := by
  cases e <;> simp only [sum_range_succ, sum_range_zero, zero_add, NN, Ntot, aa, bb] <;> ring

set_option maxHeartbeats 1000000 in
/-- **Lemma D, residue 10, for a most balanced anchor with `2a ≥ n`**, given one family of states. -/
theorem core10 (hB : FSpec (12 * t + 22) B) {adj : Fin (12 * t + 22) → Fin (12 * t + 22) → Prop}
    (hT : IsTournament adj) (x : Fin (12 * t + 22))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 22 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 22 : ℕ) - 1)|)
    (hx : 12 * t + 22 ≤ 2 * outdeg adj x)
    (uO : Bool) (κ : ℕ) (haκ : outdeg adj x = 2 * (3 * t + 3) + 2 * κ + uO.toNat)
    (SSet : Finset (Finset ℕ)) (κ' : ℕ) (W : ℕ → ℚ)
    (hSS : ∀ SO ∈ SSet, SO ⊆ range 4 ∧ SO.card + κ' = κ) (hκ' : κ' ≤ 3 * t + 3) (hne : SSet.Nonempty)
    (hW : ∀ ψ : ℕ → ℚ, ((table 10).map fun e => ((e.2.1 : ℚ) + e.2.2.1 * t + e.2.2.2 * (t : ℚ) ^ 2) *
      gK SSet uO ((3 * t + 3 : ℕ) : ℚ) κ' ψ e.1).sum = SSet.card * ∑ i ∈ range 4, W i * ψ i)
    (hsumW : ∑ i ∈ range 4, W i = 24 * (t : ℚ) ^ 2 + 78 * t + 63)
    (hcert : 0 < base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < W i - rho (t : ℚ) * NN (t : ℚ) (κ : ℚ) uO i then
        (W i - rho (t : ℚ) * NN (t : ℚ) (κ : ℚ) uO i) * UU (t : ℚ) (κ : ℚ) uO i else 0)) :
    ∃ P, IsPacking adj P ∧ (3 * t + 5) * (6 * t + 11) ≤ P.card := by
  have hB' := lemmaB hT x hbal hx
  have hxr := outdeg_add_rev hT x
  set a := outdeg adj x with ha_def
  have hn : 12 * t + 22 = 4 * (3 * t + 3) + 10 := by omega
  let val : Finset ℕ × (Finset (Fin (3 * t + 3)) × (Fin (3 * t + 3) → Bool)) → ℚ := fun p =>
    ∑ b ∈ B, ff adj x ((b.filter fun v => lab uO p.1 p.2.1 p.2.2 v = 1).card)
  -- class sizes of the anchor's neighbourhoods
  have c0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adj x v = 1).card = a := card_Oset (adj := adj) x hT
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 22 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1
    omega
  /- One state: Theorem A averaged over class-respecting relabelings. -/
  have hpack : ∀ p ∈ SSet ×ˢ St (3 * t + 3) κ', ∃ P, IsPacking adj P ∧
      ⌈((6 * t + 10 : ℕ) : ℚ) + val p⌉ ≤ (P.card : ℤ) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    have hZ : p.2.1.card = κ' := (mem_powersetCard.1 (mem_product.1 hp2).1).2
    obtain ⟨hSO4, hSOc⟩ := hSS p.1 hp1
    let labF : Fin (12 * t + 22) → Fin 3 := lab uO p.1 p.2.1 p.2.2
    let blk : ({b // b ∈ B} ⊕ Fin (6 * t + 10)) → Finset (Fin (12 * t + 22)) :=
      Sum.elim (fun b => b.1) (Xb t)
    have hblk : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 1 := by
      rintro (b | i) (b' | j) hij
      · exact inter_design hB b.2 b'.2 (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
      · exact inter_X hB b.2 j
      · show (Xb t i ∩ b'.1).card ≤ 1
        rw [inter_comm]; exact inter_X hB b'.2 i
      · exact inter_XX i j (fun h => hij (congrArg Sum.inr h))
    have hlab0 : ∀ v : Fin (12 * t + 22), labF v = 0 ↔ v.val = 0 := by
      intro v; simp only [labF, lab]; split_ifs with h1 h2 <;> simp [h1]
    have hcnt : ∀ k, (univ.filter fun v => labF v = k).card = (univ.filter fun v => col adj x v = k).card := by
      have h0 : (univ.filter fun v : Fin (12 * t + 22) => labF v = 0).card = 1 := by
        rw [card_eq_one]; exact ⟨⟨0, by omega⟩, by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton, hlab0, Fin.ext_iff, Fin.val_mk]⟩
      have h1 : (univ.filter fun v : Fin (12 * t + 22) => labF v = 1).card = a := by
        rw [card_lab hn uO p.1 hSO4 p.2.1 p.2.2, hZ, haκ]; omega
      have htot := card_split3 labF (univ : Finset (Fin (12 * t + 22)))
      rw [card_univ, Fintype.card_fin] at htot
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [h0, c0]
      · rw [h1, c1]
      · omega
    obtain ⟨σ0, hσ0⟩ := exists_perm_fibers labF (col adj x) hcnt
    obtain ⟨σ, -, P, hP, -, hcard⟩ := theoremP hT blk hblk univ (fun _ => 0)
      (fun i hi => (hi (mem_univ i)).elim) (col adj x) labF ⟨σ0, hσ0⟩
    refine ⟨P, hP, ?_⟩
    simp only [compl_univ, sum_empty, zero_add] at hcard
    have hD : ∀ b : {b // b ∈ B}, typeFrac adj (col adj x) labF (blk (Sum.inl b)) =
        ff adj x ((b.1.filter fun v => labF v = 1).card) := by
      intro b
      have hb3 := (tri_of hB b.2).1
      have hsp := card_split3 labF b.1
      have hb0 : (b.1.filter fun v => labF v = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv h; exact zero_notin hB b.2 hv ((hlab0 v).1 h)
      rw [hb3] at hsp
      exact typeFrac_D x labF b.1 _ hb0 rfl (by omega)
    have hXv : ∀ i : Fin (6 * t + 10), typeFrac adj (col adj x) labF (blk (Sum.inr i)) = 1 := by
      intro i
      have hne : (typeSets (col adj x) labF (blk (Sum.inr i))).Nonempty :=
        ⟨(blk (Sum.inr i)).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
      have q1 : (⟨0, by omega⟩ : Fin (12 * t + 22)) ≠ ⟨2 + 2 * i.val, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (0 = 2 + 2 * i.val) by omega)
      have q2 : (⟨0, by omega⟩ : Fin (12 * t + 22)) ≠ ⟨3 + 2 * i.val, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (0 = 3 + 2 * i.val) by omega)
      have q3 : (⟨2 + 2 * i.val, by omega⟩ : Fin (12 * t + 22)) ≠ ⟨3 + 2 * i.val, by omega⟩ := fun h =>
        absurd (congrArg Fin.val h) (show ¬ (2 + 2 * i.val = 3 + 2 * i.val) by omega)
      have hf : ∀ k, ((blk (Sum.inr i)).filter fun v => labF v = k).card =
          (if labF ⟨0, by omega⟩ = k then 1 else 0) + (if labF ⟨2 + 2 * i.val, by omega⟩ = k then 1 else 0) +
            (if labF ⟨3 + 2 * i.val, by omega⟩ = k then 1 else 0) := fun k =>
        card_filter_three q1 q2 q3 _
      have hpair : labF ⟨3 + 2 * i.val, by omega⟩ = labF ⟨2 + 2 * i.val, by omega⟩ := by
        show lab uO p.1 p.2.1 p.2.2 _ = lab uO p.1 p.2.1 p.2.2 _
        unfold lab
        rw [if_neg (show ¬ (3 + 2 * i.val = 0) by omega), if_neg (show ¬ (2 + 2 * i.val = 0) by omega),
          side_pair uO p.1 p.2.1 p.2.2 i.val]
      have hl0 : labF ⟨0, by omega⟩ = 0 := (hlab0 _).2 rfl
      have hl2 : labF ⟨2 + 2 * i.val, by omega⟩ ≠ 0 := fun h => by
        have := (hlab0 _).1 h; simp at this
      apply typeFrac_X hT x labF _ hne
      · rw [hf, hpair, hl0]; simp [hl2]
      · rw [hf, hf, hpair, hl0]
        generalize labF ⟨2 + 2 * i.val, by omega⟩ = c at hl2
        fin_cases c <;> simp_all
    have hsum : ∑ i, typeFrac adj (col adj x) labF (blk i) = ((6 * t + 10 : ℕ) : ℚ) + val p := by
      rw [Fintype.sum_sum_type, sum_congr rfl fun b _ => hD b, sum_congr rfl fun i _ => hXv i,
        sum_coe_sort B (fun b => ff adj x ((b.filter fun v => labF v = 1).card)),
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [← hsum]; exact hcard
  /- Average over the states. -/
  have ht0 : (0 : ℚ) ≤ t := Nat.cast_nonneg _
  have hStne : (St (3 * t + 3) κ').Nonempty := by
    rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos hκ') (by positivity)
  have hSt : (SSet ×ˢ St (3 * t + 3) κ').Nonempty := hne.product hStne
  obtain ⟨p, hp, hmax⟩ := exists_max_image (SSet ×ˢ St (3 * t + 3) κ') val hSt
  have hStq : (0 : ℚ) < (SSet ×ˢ St (3 * t + 3) κ').card := by exact_mod_cast card_pos.2 hSt
  have htot : ∑ p' ∈ SSet ×ˢ St (3 * t + 3) κ', val p' =
      ((SSet ×ˢ St (3 * t + 3) κ').card : ℚ) * ∑ i ∈ range 4, W i * ff adj x i := by
    have h := total_sum t hB SSet uO κ' (ff adj x)
    rw [hW] at h
    rw [card_product]; push_cast
    simp only [val]; rw [h]; ring
  have hbest : ∑ i ∈ range 4, W i * ff adj x i ≤ val p := by
    have h1 : ∑ p' ∈ SSet ×ˢ St (3 * t + 3) κ', val p' ≤ ∑ _p' ∈ SSet ×ˢ St (3 * t + 3) κ', val p :=
      sum_le_sum fun p' hp' => hmax p' hp'
    rw [sum_const, nsmul_eq_mul, htot] at h1
    exact le_of_mul_le_mul_left h1 hStq
  /- The LP bounds on the transitive fractions. -/
  have hb_nat := c2
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = aa (t : ℚ) (κ : ℚ) uO := by
    cases uO
    · have e : a = 6 * t + 6 + 2 * κ := by simp only [Bool.toNat_false] at haκ; omega
      rw [e]; simp only [aa]; push_cast; ring
    · have e : a = 6 * t + 7 + 2 * κ := by simp only [Bool.toNat_true] at haκ; omega
      rw [e]; simp only [aa]; push_cast; ring
  have hb_q : (b : ℚ) = bb (t : ℚ) (κ : ℚ) uO := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 22 := by exact_mod_cast hb_nat
    have : (b : ℚ) = 12 * (t : ℚ) + 21 - a := by linarith
    rw [this, ha_q]; cases uO <;> simp only [aa, bb] <;> ring
  have ha3 : (3 : ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  have hb3 : (3 : ℚ) ≤ b := by exact_mod_cast (show 3 ≤ b by omega)
  have hOa : (Oset adj x).card = a := card_Oset (adj := adj) x hT
  have hIb : (Iset adj x).card = b := rfl
  have hNq : ∀ i ∈ range 4, ((TS adj x i (3 - i)).card : ℚ) = NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [card_TS (adj := adj) x i (3 - i), hOa, hIb]
    push_cast
    rw [mem_range] at hi
    interval_cases i
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show 3 - 0 = 3 from rfl,
        cast_choose_three, hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three, ha_q]
      rfl
  have hNpos : ∀ i ∈ range 4, (0 : ℚ) < NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi
    rw [← hNq i hi, card_TS (adj := adj) x i (3 - i), hOa, hIb]
    rw [mem_range] at hi
    have : 0 < a.choose i * b.choose (3 - i) :=
      Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
    exact_mod_cast this
  have hff : ∀ i ∈ range 4, ff adj x i = (tr adj x i : ℚ) / NN (t : ℚ) (κ : ℚ) uO i := by
    intro i hi; unfold ff tr; rw [hNq i hi]
  have htrle : ∀ i, (tr adj x i : ℚ) ≤ (TS adj x i (3 - i)).card := fun i => by
    unfold tr; exact_mod_cast card_filter_le _ _
  have hlo : ∀ i ∈ range 4, 1 - UU (t : ℚ) (κ : ℚ) uO i ≤ ff adj x i := by
    intro i hi
    rw [hff i hi]
    apply lo_div (hNpos i hi)
    have hA := ha3
    have hBb := hb3
    rw [mem_range] at hi
    interval_cases i
    · have h1 : tMin b ≤ (tr adj x 0 : ℚ) := by
        have := tMin_le_inside hT (Iset adj x)
        unfold tr; rw [show 3 - 0 = 3 from rfl, TS_zero hT x]; exact this
      have h2 := tMin_ge b
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 0) * NN (t : ℚ) (κ : ℚ) uO 0 = (b : ℚ) * (b - 1) * (b - 3) / 8 := by
        show (1 - (bb (t : ℚ) (κ : ℚ) uO + 1) / (4 * (bb (t : ℚ) (κ : ℚ) uO - 2))) *
          (bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) * (bb (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← hb_q]
        have : (b : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc12 hT x
      have hN1 : ((TS adj x 1 2).card : ℚ) = NN (t : ℚ) (κ : ℚ) uO 1 := hNq 1 (by simp)
      rw [hOa, hIb, hN1] at h1
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 1) * NN (t : ℚ) (κ : ℚ) uO 1 =
          NN (t : ℚ) (κ : ℚ) uO 1 - (a : ℚ) * (b : ℚ) ^ 2 / 4 := by
        show (1 - bb (t : ℚ) (κ : ℚ) uO / (2 * (bb (t : ℚ) (κ : ℚ) uO - 1))) *
          (aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2) =
          aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2 - _
        rw [← ha_q, ← hb_q]
        have : (b : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 := cyc21 hT x
      have hN2 : ((TS adj x 2 1).card : ℚ) = NN (t : ℚ) (κ : ℚ) uO 2 := hNq 2 (by simp)
      rw [hOa, hIb, hN2] at h1
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 2) * NN (t : ℚ) (κ : ℚ) uO 2 =
          NN (t : ℚ) (κ : ℚ) uO 2 - (b : ℚ) * (a : ℚ) ^ 2 / 4 := by
        show (1 - aa (t : ℚ) (κ : ℚ) uO / (2 * (aa (t : ℚ) (κ : ℚ) uO - 1))) *
          (aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2) =
          aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2 - _
        rw [← ha_q, ← hb_q]
        have : (a : ℚ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
    · have h1 : tMin a ≤ (tr adj x 3 : ℚ) := by
        have := tMin_le_inside hT (Oset adj x)
        rw [hOa] at this
        unfold tr; rw [show 3 - 3 = 0 from rfl, TS_three hT x]; exact this
      have h2 := tMin_ge a
      have e : (1 - UU (t : ℚ) (κ : ℚ) uO 3) * NN (t : ℚ) (κ : ℚ) uO 3 = (a : ℚ) * (a - 1) * (a - 3) / 8 := by
        show (1 - (aa (t : ℚ) (κ : ℚ) uO + 1) / (4 * (aa (t : ℚ) (κ : ℚ) uO - 2))) *
          (aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * (aa (t : ℚ) (κ : ℚ) uO - 2) / 6) = _
        rw [← ha_q]
        have : (a : ℚ) - 2 ≠ 0 := by linarith
        field_simp; ring
      rw [e]; linarith
  have hhi : ∀ i ∈ range 4, ff adj x i ≤ 1 := by
    intro i hi
    rw [hff i hi, div_le_one (hNpos i hi), ← hNq i hi]
    exact htrle i
  have hL : LL (t : ℚ) (κ : ℚ) uO ≤ ∑ i ∈ range 4, NN (t : ℚ) (κ : ℚ) uO i * ff adj x i := by
    have e1 : ∑ i ∈ range 4, NN (t : ℚ) (κ : ℚ) uO i * ff adj x i = ∑ i ∈ range 4, (tr adj x i : ℚ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hff i hi]; field_simp [(hNpos i hi).ne']
    rw [e1, ← Nat.cast_sum, ← sum_tr hT x]
    have hv : ∀ v, v ≠ x → (6 * t + 10) + 1 + (a - (6 * t + 11)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 11)) ≤ 6 * t + 10 := by
      intro v _
      have h := hbal v
      have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - ((12 * t + 22 : ℕ) - 1) := by push_cast; omega
      rw [abs_of_nonneg hpos] at h
      rcases le_abs'.1 h with h | h <;> push_cast at h <;> omega
    have := trans_avoid_ge hT x (6 * t + 10) (a - (6 * t + 11)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 11) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 11 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [LL, mm]
    push_cast; ring
  have hsumW' : ∑ i ∈ range 4, W i = rho (t : ℚ) * ∑ i ∈ range 4, NN (t : ℚ) (κ : ℚ) uO i := by
    rw [hsumW, sumNN, rho, div_mul_cancel₀ _ (Ntot_pos _ ht0).ne']
  have hLP := lp_bound (ff adj x) (NN (t : ℚ) (κ : ℚ) uO) W (UU (t : ℚ) (κ : ℚ) uO) (rho (t : ℚ))
    (LL (t : ℚ) (κ : ℚ) uO) hlo hhi (rho_nonneg _ ht0) hL hsumW'
  unfold base mm at hcert
  /- Conclusion. -/
  obtain ⟨P, hP, hPc⟩ := hpack p hp
  refine ⟨P, hP, ?_⟩
  have hfin : (((3 * t + 5) * (6 * t + 11) : ℕ) : ℚ) - 1 < ((6 * t + 10 : ℕ) : ℚ) + val p := by
    have hg : (((3 * t + 5) * (6 * t + 11) : ℕ) : ℚ) = gg (t : ℚ) := by
      simp only [gg, mm]; push_cast; ring
    rw [hg]
    push_cast
    linarith
  have hceil : (((3 * t + 5) * (6 * t + 11) : ℕ) : ℤ) - 1 < ⌈((6 * t + 10 : ℕ) : ℚ) + val p⌉ := by
    rw [Int.lt_ceil]; push_cast at hfin ⊢; linarith
  have hfinal : (((3 * t + 5) * (6 * t + 11) : ℕ) : ℤ) ≤ (P.card : ℤ) := by linarith
  exact_mod_cast hfinal

/-! ## The three families of states -/

theorem anchor10 (hB : FSpec (12 * t + 22) B) {adj : Fin (12 * t + 22) → Fin (12 * t + 22) → Prop}
    (hT : IsTournament adj) (x : Fin (12 * t + 22))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 22 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 22 : ℕ) - 1)|)
    (hx : 12 * t + 22 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ (3 * t + 5) * (6 * t + 11) ≤ P.card := by
  have hB' := lemmaB hT x hbal hx
  have ht0 : (0 : ℚ) ≤ t := Nat.cast_nonneg _
  have hcast3 : ((3 * t + 3 : ℕ) : ℚ) = 3 * (t : ℚ) + 3 := by push_cast; ring
  set a := outdeg adj x with ha
  set κ := a / 2 - (3 * t + 3) with hκ
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- `a` even
    have haκ : a = 2 * (3 * t + 3) + 2 * κ + false.toNat := by simp only [Bool.toNat_false]; omega
    have hκ3 : 3 ≤ κ := by omega
    have hκu : 2 * κ ≤ 3 * t + 10 := by omega
    have hk' : ((κ - 3 : ℕ) : ℚ) = (κ : ℚ) - 3 := by rw [Nat.cast_sub hκ3]; norm_num
    refine core10 hB hT x hbal hx false κ haκ {{1, 2, 3}} (κ - 3) (Wst (t : ℚ) ((κ : ℚ) - 3) false)
      ?_ (by omega) ⟨{1, 2, 3}, mem_singleton_self _⟩ ?_ (sumW_st _ _ _ ht0) ?_
    · intro SO hSO; rw [mem_singleton.1 hSO]; exact ⟨by decide, by rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide]; omega⟩
    · intro ψ; rw [hcast3, hk', tab_st_0, card_singleton, Nat.cast_one, one_mul]
    · rw [exprB_eq]
      rcases eq_or_lt_of_le hκ3 with h3 | h4
      · have hk : (κ : ℚ) = 3 := by exact_mod_cast h3.symm
        rw [hk, sub_self]; exact cert_pos_e0_k3 _ ht0 _ _ _ _
      · exact cert_pos_e0_stable _ _ ht0 (by exact_mod_cast (show 4 ≤ κ by omega)) (by exact_mod_cast hκu) _ _ _ _
  · -- `a` odd
    have haκ : a = 2 * (3 * t + 3) + 2 * κ + true.toNat := by simp only [Bool.toNat_true]; omega
    have hκu : 2 * κ ≤ 3 * t + 9 := by omega
    by_cases hκ3 : 3 ≤ κ
    · have hk' : ((κ - 3 : ℕ) : ℚ) = (κ : ℚ) - 3 := by rw [Nat.cast_sub hκ3]; norm_num
      refine core10 hB hT x hbal hx true κ haκ {{1, 2, 3}} (κ - 3) (Wst (t : ℚ) ((κ : ℚ) - 3) true)
        ?_ (by omega) ⟨{1, 2, 3}, mem_singleton_self _⟩ ?_ (sumW_st _ _ _ ht0) ?_
      · intro SO hSO; rw [mem_singleton.1 hSO]; exact ⟨by decide, by rw [show ({1, 2, 3} : Finset ℕ).card = 3 by decide]; omega⟩
      · intro ψ; rw [hcast3, hk', tab_st_1, card_singleton, Nat.cast_one, one_mul]
      · rw [exprB_eq]
        rcases eq_or_lt_of_le hκ3 with h3 | h4
        · have hk : (κ : ℚ) = 3 := by exact_mod_cast h3.symm
          rw [hk, sub_self]; exact cert_pos_e1_k3 _ ht0 _ _ _ _
        · exact cert_pos_e1_stable _ _ ht0 (by exact_mod_cast (show 4 ≤ κ by omega)) (by exact_mod_cast hκu) _ _ _ _
    · have hκ2 : κ = 2 := by omega
      refine core10 hB hT x hbal hx true κ haκ {{0, 1}, {0, 2}, {1, 3}, {2, 3}} 0 (Wk2 (t : ℚ))
        ?_ (by omega) ⟨{0, 1}, by simp⟩ ?_ (sumW_k2 _ ht0) ?_
      · intro SO hSO
        simp only [mem_insert, mem_singleton] at hSO
        rw [hκ2]
        rcases hSO with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      · intro ψ
        rw [hcast3, Nat.cast_zero, tab_k2_1,
          show ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset ℕ)).card = 4 by decide]
        push_cast; ring
      · rw [exprB_eq]
        have hk : (κ : ℚ) = 2 := by exact_mod_cast hκ2
        rw [hk]; exact cert_pos_e1_k2 _ ht0 _ _ _ _

/-! ## The main theorem -/

/-- **`P(n)` for `n ≡ 10 (mod 12)`, `n ≥ 22`, given the design `FSpec n B`.** Every tournament on `n`
vertices has at least `g(n)` arc-disjoint transitive triangles. -/
theorem P_class10 (n : ℕ) (hn : n % 12 = 10) (h22 : 22 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : FSpec n B) : NuLB n (gN n) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 22 := ⟨(n - 22) / 12, by omega⟩
  rw [gN_class10]
  intro adj hT
  obtain ⟨x, -, hxmin⟩ := exists_min_image (univ : Finset (Fin (12 * t + 22)))
    (fun v => |2 * (outdeg adj v : ℤ) - ((12 * t + 22 : ℕ) - 1)|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 22 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 22 : ℕ) - 1)| := fun v => hxmin v (mem_univ v)
  by_cases hx : 12 * t + 22 ≤ 2 * outdeg adj x
  · exact anchor10 hB hT x hbal hx
  · have hr := outdeg_add_rev hT x
    have hbal' : ∀ v, |(2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 22 : ℕ) - 1))| ≤
        |2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 22 : ℕ) - 1)| := by
      intro v
      have hv := outdeg_add_rev hT v
      have e1 : (2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 22 : ℕ) - 1)) =
          -(2 * (outdeg adj x : ℤ) - ((12 * t + 22 : ℕ) - 1)) := by push_cast; omega
      have e2 : (2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 22 : ℕ) - 1)) =
          -(2 * (outdeg adj v : ℤ) - ((12 * t + 22 : ℕ) - 1)) := by push_cast; omega
      rw [e1, e2, abs_neg, abs_neg]
      exact hbal v
    obtain ⟨P, hP, hc⟩ := anchor10 hB hT.rev x hbal' (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

end Tuza32.Margin.C10

end
