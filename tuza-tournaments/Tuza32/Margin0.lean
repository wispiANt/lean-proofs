module

public import Tuza32.C0States
public import Tuza32.C0Table
public import Tuza32.MarginCert0E0
public import Tuza32.MarginCert0E1

@[expose] public section

/-!
# Tuza 32: `P(n)` for every `n ≡ 0 (mod 12)`, `n ≥ 24`, given an `FSpec` design (Lemma D end to end)

Paper: Lemma D (tuza32-w5-opus-redesign/RESULT.md; read tuza32-w6-sol-read/REVIEW.md), the family
`F(n)` and the weak-duality certificate (tuza32-w6-opus-general/RESULT.md §1-2;
tuza32-w7-sol-read/REVIEW.md), Lemma B and the type-count argument (tuza32-w11-opus-lower/RESULT.md
§1-2; tuza32-w12-sol-read/REVIEW.md). Model: lean10's Margin2.lean (`n ≡ 2 (mod 12)`).

The design hypothesis is lean11's `FSpec n B` (DesignSpec.lean) itself: a triangle decomposition of
`K_n` minus the x-edges, the pairs and the cluster leave, with the u-condition and the class-`0` type
counts. `Fill.fdesign` supplies it for every `n ≡ 0 (mod 12)`, `n ≥ 60`; `fdesign_small` for `n = 24`.

`P_class0 t B (hB : FSpec (12t + 24) B)`: every tournament on `12t + 24` vertices has an arc-disjoint
packing of at least `g(n) = ⌈⌊(n-1)²/4⌋/2⌉ = ((n-1)²/4 + 1)/2` transitive triangles.
-/

open Finset
open scoped Classical

noncomputable section

namespace Tuza32.Margin.C0

open Tuza32 Tuza32.Margin Tuza32.Spec Tuza32.Designs

lemma gN_class0 (t : ℕ) : ((12 * t + 24 - 1) ^ 2 / 4 + 1) / 2 = (6 * t + 11) * (6 * t + 12) / 2 := by
  have h1 : (12 * t + 24 - 1) ^ 2 = 4 * ((6 * t + 11) * (6 * t + 12)) + 1 := by
    rw [show 12 * t + 24 - 1 = 12 * t + 23 by omega]; ring
  rw [h1]
  have : (6 * t + 11) * (6 * t + 12) = 2 * (18 * t ^ 2 + 69 * t + 66) := by ring
  rw [this]
  generalize t ^ 2 = T
  omega

/-! ## Copied from lean10 Margin2.lean (block type fractions) -/

variable {n : ℕ} {adj : Fin n → Fin n → Prop}

lemma col_eq_two' (hT : IsTournament adj) {x v : Fin n} : col adj x v = 2 ↔ adj v x := by
  unfold col
  split_ifs with h1 h2
  · subst h1; simp [hT.irrefl]
  · simp [hT.asymm h2]
  · simp only [true_iff]; exact (hT.tour v x h1).2 h2

lemma typeFrac_D' (x : Fin n) (lab : Fin n → Fin 3) (B' : Finset (Fin n)) (i : ℕ)
    (h0 : (B'.filter fun v => lab v = 0).card = 0) (h1 : (B'.filter fun v => lab v = 1).card = i)
    (h2 : (B'.filter fun v => lab v = 2).card = 3 - i) :
    typeFrac adj (col adj x) lab B' = ff adj x i := by
  have : typeSets (col adj x) lab B' = TS adj x i (3 - i) := by
    ext S
    simp only [TS, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have h' : ∀ k : Fin 3, (S.filter fun v => col adj x v = k).card =
          (B'.filter fun v => lab v = k).card := (Finset.mem_filter.1 h).2
      exact ⟨(h' 0).trans h0, (h' 1).trans h1, (h' 2).trans h2⟩
    · rintro ⟨g0, g1, g2⟩
      have key : ∀ k : Fin 3, (S.filter fun v => col adj x v = k).card =
          (B'.filter fun v => lab v = k).card := by
        intro k
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl
        · exact g0.trans h0.symm
        · exact g1.trans h1.symm
        · exact g2.trans h2.symm
      exact Finset.mem_filter.2 ⟨mem_univ _, key⟩
  unfold typeFrac ff
  rw [this]

lemma eq_three_of' {S : Finset (Fin n)} {x v w : Fin n} (hS : S.card = 3) (hx : x ∈ S) (hv : v ∈ S)
    (hw : w ∈ S) (hxv : x ≠ v) (hxw : x ≠ w) (hvw : v ≠ w) : S = {x, v, w} := by
  have hsub : ({x, v, w} : Finset (Fin n)) ⊆ S := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  exact (eq_of_subset_of_card_le hsub (by rw [card_three hxv hxw hvw]; omega)).symm

lemma typeFrac_X' (hT : IsTournament adj) (x : Fin n) (lab : Fin n → Fin 3) (B' : Finset (Fin n))
    (hne : (typeSets (col adj x) lab B').Nonempty) (h0 : (B'.filter fun v => lab v = 0).card = 1)
    (h12 : ((B'.filter fun v => lab v = 1).card = 2 ∧ (B'.filter fun v => lab v = 2).card = 0) ∨
      ((B'.filter fun v => lab v = 1).card = 0 ∧ (B'.filter fun v => lab v = 2).card = 2)) :
    typeFrac adj (col adj x) lab B' = 1 := by
  unfold typeFrac
  have hall : (typeSets (col adj x) lab B').filter (· ∈ transSets adj) = typeSets (col adj x) lab B' := by
    apply filter_true_of_mem
    intro S hS
    replace hS : ∀ k : Fin 3, (S.filter fun v => col adj x v = k).card =
        (B'.filter fun v => lab v = k).card := (Finset.mem_filter.1 hS).2
    have g0 := (hS 0).trans h0
    have g1 := hS 1
    have g2 := hS 2
    have hc := card_three_split (adj := adj) x S
    obtain ⟨y, hy⟩ := card_eq_one.1 g0
    have hyS : y ∈ S.filter fun v => col adj x v = 0 := by rw [hy]; exact mem_singleton_self y
    have hxS : x ∈ S := (col_eq_zero.1 (mem_filter.1 hyS).2) ▸ (mem_filter.1 hyS).1
    rcases h12 with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [k1] at g1; rw [k2] at g2
      obtain ⟨v, w, hvw, hvw'⟩ := card_eq_two.1 g1
      have hv : v ∈ S.filter fun v => col adj x v = 1 := by rw [hvw']; simp
      have hw : w ∈ S.filter fun v => col adj x v = 1 := by rw [hvw']; simp
      have hxv : adj x v := (col_eq_one hT).1 (mem_filter.1 hv).2
      have hxw : adj x w := (col_eq_one hT).1 (mem_filter.1 hw).2
      rw [eq_three_of' (by omega) hxS (mem_filter.1 hv).1 (mem_filter.1 hw).1
        (by rintro rfl; exact hT.irrefl _ hxv) (by rintro rfl; exact hT.irrefl _ hxw) hvw]
      exact trans_of_source hT hvw hxv hxw
    · rw [k1] at g1; rw [k2] at g2
      obtain ⟨v, w, hvw, hvw'⟩ := card_eq_two.1 g2
      have hv : v ∈ S.filter fun v => col adj x v = 2 := by rw [hvw']; simp
      have hw : w ∈ S.filter fun v => col adj x v = 2 := by rw [hvw']; simp
      have hvx : adj v x := (col_eq_two' hT).1 (mem_filter.1 hv).2
      have hwx : adj w x := (col_eq_two' hT).1 (mem_filter.1 hw).2
      rw [eq_three_of' (by omega) hxS (mem_filter.1 hv).1 (mem_filter.1 hw).1
        (by rintro rfl; exact hT.irrefl _ hvx) (by rintro rfl; exact hT.irrefl _ hwx) hvw]
      exact trans_of_sink hT hvw hvx hwx
  rw [hall, div_self]
  exact_mod_cast (card_pos.2 hne).ne'

lemma card_split3' {α : Type*} [DecidableEq α] (f : α → Fin 3) (S : Finset α) :
    S.card = (S.filter fun v => f v = 0).card + (S.filter fun v => f v = 1).card +
      (S.filter fun v => f v = 2).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _), Fin.sum_univ_three]

lemma card_filter_equiv' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β)
    (p : β → Prop) [DecidablePred p] :
    (univ.filter fun a => p (e a)).card = (univ.filter p).card := by
  rw [← card_map e.toEmbedding]
  congr 1
  ext b
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, h, rfl⟩; exact h
  · intro h; exact ⟨e.symm b, by simpa using h, by simp⟩

lemma cast_choose_three' (a : ℕ) : (a.choose 3 : ℚ) = a * (a - 1) * (a - 2) / 6 := by
  rcases a with _ | a
  · simp
  · have h : (a + 1) * a.choose 2 = (a + 1).choose 3 * 3 := Nat.add_one_mul_choose_eq a 2
    have h2 : (a.choose 2 : ℚ) = a * (a - 1) / 2 := Nat.cast_choose_two ℚ a
    have h' : ((a + 1 : ℕ) : ℚ) * (a.choose 2 : ℚ) = ((a + 1).choose 3 : ℚ) * 3 := by exact_mod_cast h
    rw [h2] at h'
    push_cast at h' ⊢
    linear_combination (-1 / 3 : ℚ) * h'

lemma tMin_ge' (a : ℕ) : (a : ℚ) * (a - 1) * (a - 3) / 8 ≤ tMin a := by
  rcases Nat.even_or_odd a with h | h
  · rw [tMin_even h]; nlinarith [(Nat.cast_nonneg a : (0 : ℚ) ≤ a)]
  · rw [tMin_odd h]

lemma lo_div' {tr N lo : ℚ} (hN : 0 < N) (h : lo * N ≤ tr) : lo ≤ tr / N := by
  rw [le_div_iff₀ hN]; exact h

/-! ## The design triangles and the x-triangles -/

section Design

variable {t : ℕ} {B : Finset (Finset (Fin (12 * t + 24)))}

lemma fAdj {N : ℕ} {x y : Fin N} (h : (fGraph N).Adj x y) :
    Req N (min x.val y.val) (max x.val y.val) := h

lemma tri_props (hB : FSpec (12 * t + 24) B) {b : Finset (Fin (12 * t + 24))} (hb : b ∈ B) :
    b.card = 3 ∧ (∀ v ∈ b, v.val ≠ 0) ∧
      (∀ v ∈ b, ∀ w ∈ b, v ≠ w → 2 ≤ v.val → 2 ≤ w.val → pidx v.val ≠ pidx w.val) := by
  obtain ⟨h3, hadj⟩ := hB.td.1 b hb
  refine ⟨h3, ?_, ?_⟩
  · intro v hv h0
    obtain ⟨w, hw, hvw⟩ : ∃ w ∈ b, w ≠ v := by
      by_contra hc
      push Not at hc
      have : b ⊆ {v} := fun w hw => mem_singleton.2 (hc w hw)
      have := card_le_card this
      rw [card_singleton] at this
      omega
    have h := fAdj (hadj v hv w hw hvw.symm)
    unfold Req at h
    have : min v.val w.val = 0 := by rw [h0]; simp
    omega
  · intro v hv w hw hvw h2v h2w hp
    have h := fAdj (hadj v hv w hw hvw)
    unfold Req at h
    rcases le_total v.val w.val with hl | hl
    · rw [min_eq_left hl, max_eq_right hl] at h
      exact h.2.2.2.1 ⟨h2v, hp⟩
    · rw [min_eq_right hl, max_eq_left hl] at h
      exact h.2.2.2.1 ⟨h2w, hp.symm⟩

lemma tri_inter (hB : FSpec (12 * t + 24) B) {b b' : Finset (Fin (12 * t + 24))} (hb : b ∈ B)
    (hb' : b' ∈ B) (hne : b ≠ b') : (b ∩ b').card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxb, hxb'⟩ := mem_inter.1 hx
  obtain ⟨hyb, hyb'⟩ := mem_inter.1 hy
  have hadj := (hB.td.1 b hb).2 x hxb y hyb hxy
  obtain ⟨c, -, hc⟩ := hB.td.2 x y hadj
  exact hne ((hc b ⟨hb, hxb, hyb⟩).trans (hc b' ⟨hb', hxb', hyb'⟩).symm)

/-- The x-triangle on pair `i`: `{x, 2 + 2i, 3 + 2i}`. -/
def Xt (t : ℕ) (i : Fin (6 * t + 11)) : Finset (Fin (12 * t + 24)) :=
  {⟨0, by omega⟩, ⟨2 + 2 * i.val, by omega⟩, ⟨3 + 2 * i.val, by omega⟩}

lemma Xt_inter_tri (hB : FSpec (12 * t + 24) B) {b : Finset (Fin (12 * t + 24))} (hb : b ∈ B)
    (i : Fin (6 * t + 11)) : (Xt t i ∩ b).card ≤ 1 := by
  obtain ⟨-, h0, hp⟩ := tri_props hB hb
  rw [card_le_one]
  intro y hy z hz
  obtain ⟨hyX, hyb⟩ := mem_inter.1 hy
  obtain ⟨hzX, hzb⟩ := mem_inter.1 hz
  simp only [Xt, mem_insert, mem_singleton] at hyX hzX
  have hy0 := h0 y hyb
  have hz0 := h0 z hzb
  by_contra hyz
  have hpp := hp y hyb z hzb hyz
  rcases hyX with rfl | rfl | rfl <;> rcases hzX with rfl | rfl | rfl <;>
    simp_all [pidx] <;> omega

lemma Xt_inter_Xt {i j : Fin (6 * t + 11)} (hij : i ≠ j) : (Xt t i ∩ Xt t j).card ≤ 1 := by
  rw [card_le_one]
  intro y hy z hz
  obtain ⟨hyi, hyj⟩ := mem_inter.1 hy
  obtain ⟨hzi, hzj⟩ := mem_inter.1 hz
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp only [Xt, mem_insert, mem_singleton, Fin.ext_iff] at hyi hyj hzi hzj
  apply Fin.ext
  omega

end Design

/-! ## Counting the out-side labels of a state -/

lemma sum_range_four_mul (f : ℕ → ℕ) (d : ℕ) :
    ∑ i ∈ range (4 * d), f i = ∑ j ∈ range d, ∑ r ∈ range 4, f (4 * j + r) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 4 * (d + 1) = 4 * d + 4 by ring, sum_range_add, ih,
      Finset.sum_range_succ (fun j => ∑ r ∈ range 4, f (4 * j + r)) d]

theorem card_lab1 (t : ℕ) (uO : Bool) (S : Finset ℕ) (Z : Finset (Fin (3 * t + 4)))
    (o : Fin (3 * t + 4) → Bool) :
    (univ.filter fun v : Fin (12 * t + 24) => labL uO S Z o v = 1).card =
      (if uO then 1 else 0) + 2 * ((if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 1 else 0) +
        (if 2 ∈ S then 1 else 0)) + 2 * (3 * t + 4) + 2 * Z.card := by
  set g : ℕ → ℕ := fun i => if i ≠ 0 ∧ sideL uO S Z o i = true then 1 else 0
  have e1 : (univ.filter fun v : Fin (12 * t + 24) => labL uO S Z o v = 1).card =
      ∑ v : Fin (12 * t + 24), g v.val := by
    rw [card_filter]
    refine sum_congr rfl fun v _ => ?_
    simp only [g, labL]
    by_cases h0 : v.val = 0
    · simp [h0]
    · by_cases hs : sideL uO S Z o v.val = true
      · simp [h0, hs]
      · simp [h0, hs, (by decide : ((2 : Fin 3) = 1) = False)]
  rw [e1, Fin.sum_univ_eq_sum_range g, show 12 * t + 24 = 8 + 4 * (3 * t + 4) by ring, sum_range_add,
    sum_range_four_mul]
  have hlow : ∑ i ∈ range 8, g i = (if uO then 1 else 0) + 2 * ((if 0 ∈ S then 1 else 0) +
      (if 1 ∈ S then 1 else 0) + (if 2 ∈ S then 1 else 0)) := by
    simp only [g, sum_range_succ, sum_range_zero, sideL, pidx]
    norm_num
    by_cases a : 0 ∈ S <;> by_cases b : 1 ∈ S <;> by_cases c : 2 ∈ S <;> cases uO <;> simp [a, b, c]
  have hj : ∀ j : Fin (3 * t + 4), ∑ r ∈ range 4, g (8 + (4 * j.val + r)) = 2 + 2 * (if j ∈ Z then 1 else 0) := by
    intro j
    have hd : ∀ r, r < 4 → dj (8 + (4 * j.val + r)) < 3 * t + 4 := by
      intro r hr; unfold dj; have := j.isLt; omega
    have hjj : ∀ r (hr : r < 4), (⟨dj (8 + (4 * j.val + r)), hd r hr⟩ : Fin (3 * t + 4)) = j := by
      intro r hr; apply Fin.ext; unfold dj; simp only; omega
    have hside : ∀ r (hr : r < 4), sideL uO S Z o (8 + (4 * j.val + r)) =
        (decide (j ∈ Z) || (o j == decide (2 ≤ r))) := by
      intro r hr
      unfold sideL
      rw [if_neg (by omega), if_neg (by omega), sideV_eq Z o (hd r hr), hjj r hr]
      congr 2
      unfold dr
      have : (8 + (4 * j.val + r) - 8) / 2 % 2 = 1 ↔ 2 ≤ r := by omega
      simp only [this]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [g]
    rw [hside 0 (by norm_num), hside 1 (by norm_num), hside 2 (by norm_num), hside 3 (by norm_num)]
    by_cases hz : j ∈ Z <;> cases o j <;> simp [hz]
  rw [hlow]
  have hs : ∑ j ∈ range (3 * t + 4), ∑ r ∈ range 4, g (8 + (4 * j + r)) =
      ∑ j : Fin (3 * t + 4), (2 + 2 * (if j ∈ Z then 1 else 0)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ r ∈ range 4, g (8 + (4 * j + r)))]
    exact sum_congr rfl fun j _ => hj j
  rw [hs, sum_add_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    filter_mem_eq_inter, univ_inter]
  push_cast
  ring

lemma card_lab0 (t : ℕ) (uO : Bool) (S : Finset ℕ) (Z : Finset (Fin (3 * t + 4)))
    (o : Fin (3 * t + 4) → Bool) :
    (univ.filter fun v : Fin (12 * t + 24) => labL uO S Z o v = 0).card = 1 := by
  rw [card_eq_one]
  refine ⟨⟨0, by omega⟩, ?_⟩
  ext v
  rw [Finset.mem_singleton]
  constructor
  · intro h
    have h' := (Finset.mem_filter.1 h).2
    by_contra hv
    have hv' : v.val ≠ 0 := fun e => hv (Fin.ext e)
    unfold labL at h'
    rw [if_neg hv'] at h'
    split_ifs at h' <;> exact absurd h' (by decide)
  · rintro rfl
    exact Finset.mem_filter.2 ⟨mem_univ _, by simp [labL]⟩

/-! ## The averaging over the states -/

/-- The weighted average over the minimum-cost states (`AVt` summed over a function of the state). -/
def AVf (d κ : ℕ) (F : Finset ℕ → Finset (Fin d) × (Fin d → Bool) → ℚ) : ℚ :=
  4 * (∑ s ∈ St d (κ - 2), F Sa s + ∑ s ∈ St d (κ - 2), F Sb s + ∑ s ∈ St d (κ - 2), F Sc s) +
    8 * (if 3 ≤ κ then ∑ s ∈ St d (κ - 3), F S3 s else 0)

/-- The support of the state average. -/
def Sup (d κ : ℕ) : Finset (Finset ℕ × (Finset (Fin d) × (Fin d → Bool))) :=
  ({Sa, Sb, Sc} ×ˢ St d (κ - 2)) ∪ (if 3 ≤ κ then {S3} ×ˢ St d (κ - 3) else ∅)

lemma AVf_le (d κ : ℕ) (F : Finset ℕ → Finset (Fin d) × (Fin d → Bool) → ℚ) (M : ℚ)
    (hM : ∀ p ∈ Sup d κ, F p.1 p.2 ≤ M) : AVf d κ F ≤ AVf d κ (fun _ _ => M) := by
  unfold AVf
  beta_reduce
  have h2 : ∀ S ∈ ({Sa, Sb, Sc} : Finset (Finset ℕ)), ∑ s ∈ St d (κ - 2), F S s ≤
      ∑ s ∈ St d (κ - 2), M :=
    fun S hS => sum_le_sum fun s hs => hM (S, s) (mem_union_left _ (mem_product.2 ⟨hS, hs⟩))
  have a := h2 Sa (by simp)
  have b := h2 Sb (by simp)
  have c := h2 Sc (by simp)
  split_ifs with h3
  · have e : ∑ s ∈ St d (κ - 3), F S3 s ≤ ∑ s ∈ St d (κ - 3), M := by
      refine sum_le_sum fun s hs => hM (S3, s) (mem_union_right _ ?_)
      rw [if_pos h3]
      exact mem_product.2 ⟨mem_singleton_self _, hs⟩
    linarith
  · linarith

lemma AVf_const (t κ : ℕ) (hκ : 2 ≤ κ) (hκd : κ ≤ 3 * t + 7) (M : ℚ) :
    (((3 * t + 4 : ℕ) : ℚ) - κ + 3) * AVf (3 * t + 4) κ (fun _ _ => M) =
      ((3 * t + 4).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 4) * Qd ((3 * t + 4 : ℕ) : ℚ) κ * M := by
  unfold AVf Qd
  simp only [sum_const, card_St, nsmul_eq_mul]
  push_cast
  split_ifs with h3
  · have hc := choose_shift (3 * t + 4) κ h3 (by omega)
    push_cast at hc
    linear_combination (8 * 2 ^ (3 * t + 4) * M) * hc
  · have : (κ : ℚ) = 2 := by
      have : κ = 2 := by omega
      exact_mod_cast this
    rw [this]
    ring

/-- The state average of the design sum of `φ(#O-labels)`. -/
theorem AVf_design (t κ : ℕ) (hκ : 2 ≤ κ) (hκd : κ ≤ 3 * t + 7) (hk : (κ : ℚ) < 9 * (t : ℚ) + 17)
    (uO : Bool) (φ : ℕ → ℚ) (B : Finset (Finset (Fin (12 * t + 24)))) (hB : FSpec (12 * t + 24) B) :
    (((3 * t + 4 : ℕ) : ℚ) - κ + 3) * AVf (3 * t + 4) κ
        (fun S s => ∑ b ∈ B, φ (b.filter fun v => labL uO S s.1 s.2 v = 1).card) =
      ((3 * t + 4).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 4) * Qd ((3 * t + 4 : ℕ) : ℚ) κ *
        ∑ i ∈ range 4, WWc (t : ℚ) κ uO i * φ i := by
  have e1 : AVf (3 * t + 4) κ (fun S s => ∑ b ∈ B, φ (b.filter fun v => labL uO S s.1 s.2 v = 1).card) =
      ∑ b ∈ B, AVt (3 * t + 4) κ uO φ b := by
    unfold AVf AVt
    have sc : ∀ (S : Finset ℕ) (κ' : ℕ), ∑ s ∈ St (3 * t + 4) κ', ∑ b ∈ B,
        φ (b.filter fun v => labL uO S s.1 s.2 v = 1).card =
        ∑ b ∈ B, ∑ s ∈ St (3 * t + 4) κ', φ (b.filter fun v => labL uO S s.1 s.2 v = 1).card :=
      fun S κ' => sum_comm
    rw [sc, sc, sc, sc]
    split_ifs
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib]
    · simp only [mul_zero, add_zero]
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  rw [e1, mul_sum]
  rw [sum_congr rfl fun b hb => by
    obtain ⟨h3, h0, hp⟩ := tri_props hB hb
    exact avg_tri t κ hκ hκd uO φ b h3 h0 hp]
  rw [← mul_sum]
  have h12 : (12 * t + 24) % 12 = 0 := by omega
  have htO : tOf (12 * t + 24) = t := by
    unfold tOf; rw [h12]; simp only [schS]; omega
  have hc : ∀ k, ((B.filter fun b => ttype (12 * t + 24) b = k).card : ℤ) =
      evalTab (table 0) (t : ℤ) k := by
    intro k; rw [hB.counts k]; unfold want; rw [h12, htO]
  rw [sum_by_type B (table 0) (t : ℤ) hc (fun k => Gk k uO ((3 * t + 4 : ℕ) : ℚ) κ φ)]
  have hd : ((3 * t + 4 : ℕ) : ℚ) = 3 * (t : ℚ) + 4 := by push_cast; ring
  rw [hd, table0_eval t κ uO φ hk]
  ring

/-! ## The main estimate -/

set_option maxHeartbeats 4000000 in
/-- **Lemma D, residue 0, for a most balanced anchor with `2a ≥ n`.** -/
theorem core0 (t : ℕ) (B : Finset (Finset (Fin (12 * t + 24)))) (hB : FSpec (12 * t + 24) B)
    {adj : Fin (12 * t + 24) → Fin (12 * t + 24) → Prop}
    (hT : IsTournament adj) (x : Fin (12 * t + 24))
    (hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 24 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 24 : ℕ) - 1)|)
    (hx : 12 * t + 24 ≤ 2 * outdeg adj x) :
    ∃ P, IsPacking adj P ∧ (6 * t + 11) * (6 * t + 12) / 2 ≤ P.card := by
  have hLB := lemmaB hT x hbal hx
  have hxr := outdeg_add_rev hT x
  set a := outdeg adj x with ha_def
  generalize huO : decide (a % 2 = 1) = uO
  set κ := a / 2 - (3 * t + 4) with hκ
  have haκ : a = 6 * t + 8 + 2 * κ + (if uO then 1 else 0) := by
    subst huO
    by_cases h : a % 2 = 1 <;> simp [h] <;> omega
  have hκ2 : 2 ≤ κ := by omega
  have hκd : κ ≤ 3 * t + 7 := by omega
  have hκq : (κ : ℚ) < 9 * (t : ℚ) + 17 := by
    have : κ < 9 * t + 17 := by omega
    exact_mod_cast this
  -- class sizes of the anchor's neighbourhoods
  have c0 : (univ.filter fun v => col adj x v = 0).card = 1 := by
    rw [card_eq_one]; exact ⟨x, by ext v; simp [col_eq_zero]⟩
  have c1 : (univ.filter fun v => col adj x v = 1).card = a := card_Oset (adj := adj) x hT
  have c2 : (univ.filter fun v => col adj x v = 2).card + a + 1 = 12 * t + 24 := by
    have h1 := card_O_add_I (adj := adj) x
    have h2 := card_Oset (adj := adj) x hT
    simp only [Oset, Iset] at h1
    omega
  set valS : Finset ℕ → Finset (Fin (3 * t + 4)) × (Fin (3 * t + 4) → Bool) → ℚ := fun S s =>
    ∑ b ∈ B, ff adj x ((b.filter fun v => labL uO S s.1 s.2 v = 1).card) with hvalS
  /- One state: Theorem A averaged over class-respecting relabelings. -/
  have hpack : ∀ p ∈ Sup (3 * t + 4) κ, ∃ P, IsPacking adj P ∧
      ⌈(((6 * t + 11 : ℕ) : ℚ)) + valS p.1 p.2⌉ ≤ (P.card : ℤ) := by
    rintro ⟨S, s⟩ hp
    -- the number of out-side labels is `a`
    have hS1 : (univ.filter fun v : Fin (12 * t + 24) => labL uO S s.1 s.2 v = 1).card = a := by
      rw [card_lab1]
      simp only [Sup, mem_union, mem_product, mem_insert, mem_singleton] at hp
      rcases hp with ⟨hS, hs⟩ | hp
      · have hZ : s.1.card = κ - 2 := (mem_powersetCard.1 (mem_product.1 hs).1).2
        rcases hS with rfl | rfl | rfl <;> rw [haκ] <;> cases uO <;> simp [Sa, Sb, Sc, hZ] <;> omega
      · split_ifs at hp with h3
        · obtain ⟨hS3, hs⟩ := mem_product.1 hp
          rw [Finset.mem_singleton] at hS3
          simp only at hS3
          subst hS3
          have hZ : s.1.card = κ - 3 := (mem_powersetCard.1 (mem_product.1 hs).1).2
          rw [haκ]; cases uO <;> simp [S3, hZ] <;> omega
        · simp at hp
    let lab : Fin (12 * t + 24) → Fin 3 := labL uO S s.1 s.2
    let blk : ({b // b ∈ B} ⊕ Fin (6 * t + 11)) → Finset (Fin (12 * t + 24)) :=
      Sum.elim (fun b => b.1) (fun i => Xt t i)
    have hblk : ∀ i j, i ≠ j → (blk i ∩ blk j).card ≤ 1 := by
      rintro (b | i) (b' | j) hij
      · exact tri_inter hB b.2 b'.2 (fun h => hij (congrArg Sum.inl (Subtype.ext h)))
      · show (b.1 ∩ Xt t j).card ≤ 1
        rw [inter_comm]; exact Xt_inter_tri hB b.2 j
      · exact Xt_inter_tri hB b'.2 i
      · exact Xt_inter_Xt (fun h => hij (congrArg Sum.inr h))
    have hcnt : ∀ k, (univ.filter fun v => lab v = k).card = (univ.filter fun v => col adj x v = k).card := by
      have h0 := card_lab0 t uO S s.1 s.2
      have htot := card_split3' lab (univ : Finset (Fin (12 * t + 24)))
      rw [card_univ, Fintype.card_fin] at htot
      intro k
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · rw [c0]; exact h0
      · rw [c1]; exact hS1
      · have : (univ.filter fun v => lab v = 1).card = a := hS1
        have : (univ.filter fun v => lab v = 0).card = 1 := h0
        omega
    obtain ⟨σ0, hσ0⟩ := exists_perm_fibers lab (col adj x) hcnt
    obtain ⟨σ, -, P, hP, -, hcard⟩ := theoremP hT blk hblk univ (fun _ => 0)
      (fun i hi => (hi (mem_univ i)).elim) (col adj x) lab ⟨σ0, hσ0⟩
    refine ⟨P, hP, ?_⟩
    simp only [compl_univ, sum_empty, zero_add] at hcard
    have hD : ∀ b : {b // b ∈ B}, typeFrac adj (col adj x) lab (blk (Sum.inl b)) =
        ff adj x ((b.1.filter fun v => labL uO S s.1 s.2 v = 1).card) := by
      intro b
      obtain ⟨h3, h0, -⟩ := tri_props hB b.2
      have hsp := card_split3' lab b.1
      have hb0 : (b.1.filter fun v => lab v = 0).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro v hv h
        have := h0 v hv
        simp only [lab, labL] at h
        rw [if_neg this] at h
        split_ifs at h <;> exact absurd h (by decide)
      apply typeFrac_D' x lab
      · exact hb0
      · rfl
      · show (b.1.filter fun v => lab v = 2).card = 3 - (b.1.filter fun v => lab v = 1).card
        omega
    have hXv : ∀ i : Fin (6 * t + 11), typeFrac adj (col adj x) lab (blk (Sum.inr i)) = 1 := by
      intro i
      have hne : (typeSets (col adj x) lab (blk (Sum.inr i))).Nonempty :=
        ⟨(blk (Sum.inr i)).image σ0, mem_filter.2 ⟨mem_univ _, sameProfile_image hσ0 _⟩⟩
      set z0 : Fin (12 * t + 24) := ⟨0, by omega⟩
      set p1 : Fin (12 * t + 24) := ⟨2 + 2 * i.val, by omega⟩
      set p2 : Fin (12 * t + 24) := ⟨3 + 2 * i.val, by omega⟩
      have q1 : z0 ≠ p1 := by simp only [z0, p1, ne_eq, Fin.ext_iff]; omega
      have q2 : z0 ≠ p2 := by simp only [z0, p2, ne_eq, Fin.ext_iff]; omega
      have q3 : p1 ≠ p2 := by simp only [p1, p2, ne_eq, Fin.ext_iff]; omega
      have hz0 : lab z0 = 0 := by simp [lab, labL, z0]
      have hpp : sideL uO S s.1 s.2 (2 + 2 * i.val) = sideL uO S s.1 s.2 (3 + 2 * i.val) := by
        unfold sideL
        have n1 : 2 + 2 * i.val ≠ 1 := by omega
        have n2 : 3 + 2 * i.val ≠ 1 := by omega
        rw [if_neg n1, if_neg n2]
        by_cases hi : 2 + 2 * i.val < 8
        · have hi' : 3 + 2 * i.val < 8 := by omega
          rw [if_pos hi, if_pos hi']
          rw [show pidx (3 + 2 * i.val) = pidx (2 + 2 * i.val) by unfold pidx; omega]
        · have hi' : ¬ 3 + 2 * i.val < 8 := by omega
          rw [if_neg hi, if_neg hi']
          apply sideV_congr
          · unfold dj; omega
          · unfold dr
            rw [show (2 + 2 * i.val - 8) / 2 % 2 = (3 + 2 * i.val - 8) / 2 % 2 by omega]
      have hlp : lab p1 = lab p2 := by
        show labL uO S s.1 s.2 p1 = labL uO S s.1 s.2 p2
        unfold labL
        rw [if_neg (show p1.val ≠ 0 by simp [p1]), if_neg (show p2.val ≠ 0 by simp [p2])]
        rw [show p1.val = 2 + 2 * i.val from rfl, show p2.val = 3 + 2 * i.val from rfl, hpp]
      have hf : ∀ k, ((blk (Sum.inr i)).filter fun v => lab v = k).card =
          (if lab z0 = k then 1 else 0) + (if lab p1 = k then 1 else 0) + (if lab p2 = k then 1 else 0) :=
        fun k => card_filter_three q1 q2 q3 _
      have hp1 : lab p1 = 1 ∨ lab p1 = 2 := by
        show labL uO S s.1 s.2 p1 = 1 ∨ labL uO S s.1 s.2 p1 = 2
        unfold labL
        rw [if_neg (show p1.val ≠ 0 by simp [p1])]
        split_ifs <;> simp
      apply typeFrac_X' hT x lab _ hne
      · rw [hf, hz0, ← hlp]; rcases hp1 with h | h <;> rw [h] <;> decide
      · rw [hf, hf, hz0, ← hlp]; rcases hp1 with h | h <;> rw [h] <;> decide
    have hsum : ∑ i, typeFrac adj (col adj x) lab (blk i) = ((6 * t + 11 : ℕ) : ℚ) + valS S s := by
      rw [Fintype.sum_sum_type, sum_congr rfl fun b _ => hD b, sum_congr rfl fun i _ => hXv i,
        sum_coe_sort B (fun b => ff adj x ((b.filter fun v => labL uO S s.1 s.2 v = 1).card)),
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [hvalS]
      push_cast; ring
    rw [← hsum]; exact hcard
  /- The best state. -/
  have hSup : (Sup (3 * t + 4) κ).Nonempty := by
    have : (St (3 * t + 4) (κ - 2)).Nonempty := by
      rw [← card_pos, card_St]; exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
    obtain ⟨s, hs⟩ := this
    exact ⟨(Sa, s), mem_union_left _ (mem_product.2 ⟨by simp, hs⟩)⟩
  obtain ⟨p, hp, hmax⟩ := exists_max_image (Sup (3 * t + 4) κ) (fun p => valS p.1 p.2) hSup
  have hbest : ∑ i ∈ range 4, WWc (t : ℚ) κ uO i * ff adj x i ≤ valS p.1 p.2 := by
    have h1 := AVf_le (3 * t + 4) κ valS (valS p.1 p.2) (fun q hq => hmax q hq)
    have hpos : (0 : ℚ) < ((3 * t + 4 : ℕ) : ℚ) - κ + 3 := by
      have : (κ : ℚ) + 1 ≤ 3 * t + 7 := by exact_mod_cast (show κ + 1 ≤ 3 * t + 7 by omega)
      push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [hvalS, AVf_design t κ hκ2 hκd hκq uO (ff adj x) B hB] at h2
    rw [AVf_const t κ hκ2 hκd] at h2
    have hC : (0 : ℚ) < ((3 * t + 4).choose (κ - 2) : ℚ) * 2 ^ (3 * t + 4) * Qd ((3 * t + 4 : ℕ) : ℚ) κ := by
      have h1 : (0 : ℚ) < ((3 * t + 4).choose (κ - 2) : ℚ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have h2 : (0 : ℚ) < Qd ((3 * t + 4 : ℕ) : ℚ) κ := by
        unfold Qd
        have : (κ : ℚ) ≤ 3 * t + 7 := by exact_mod_cast hκd
        have : (2 : ℚ) ≤ κ := by exact_mod_cast hκ2
        push_cast; linarith
      positivity
    exact le_of_mul_le_mul_left h2 hC
  /- The LP bounds on the transitive fractions. -/
  have hb_nat := c2
  set b := (univ.filter fun v => col adj x v = 2).card with hb_def
  have ha_q : (a : ℚ) = aa (t : ℚ) (κ : ℚ) uO := by
    have : (a : ℚ) = 6 * (t : ℚ) + 8 + 2 * (κ : ℚ) + (if uO then 1 else 0) := by
      rw [haκ]; push_cast; split_ifs <;> simp
    cases uO <;> simp only [aa] <;> simp at this <;> linarith
  have hb_q : (b : ℚ) = bb (t : ℚ) (κ : ℚ) uO := by
    have e : (b : ℚ) + a + 1 = 12 * (t : ℚ) + 24 := by exact_mod_cast hb_nat
    have : (b : ℚ) = 12 * (t : ℚ) + 23 - a := by linarith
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
        cast_choose_three', hb_q]
      rfl
    · simp only [Nat.choose_one_right, show 3 - 1 = 2 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) (κ : ℚ) uO * bb (t : ℚ) (κ : ℚ) uO * (bb (t : ℚ) (κ : ℚ) uO - 1) / 2
      ring
    · simp only [Nat.choose_one_right, show 3 - 2 = 1 from rfl, Nat.cast_choose_two, ha_q, hb_q]
      show _ = aa (t : ℚ) (κ : ℚ) uO * (aa (t : ℚ) (κ : ℚ) uO - 1) * bb (t : ℚ) (κ : ℚ) uO / 2
      ring
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, show 3 - 3 = 0 from rfl,
        cast_choose_three', ha_q]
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
    apply lo_div' (hNpos i hi)
    have hA := ha3
    have hBb := hb3
    rw [mem_range] at hi
    interval_cases i
    · have h1 : tMin b ≤ (tr adj x 0 : ℚ) := by
        have := tMin_le_inside hT (Iset adj x)
        unfold tr; rw [show 3 - 0 = 3 from rfl, TS_zero hT x]; exact this
      have h2 := tMin_ge' b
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
      have h2 := tMin_ge' a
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
    have hv : ∀ v, v ≠ x → 6 * t + 11 + 1 + (a - (6 * t + 12)) ≤ outdeg adj v ∨
        outdeg adj v + (a - (6 * t + 12)) ≤ 6 * t + 11 := by
      intro v _
      have h := hbal v
      have hpos : (0 : ℤ) ≤ 2 * (a : ℤ) - ((12 * t + 24 : ℕ) - 1) := by push_cast; omega
      rw [abs_of_nonneg hpos] at h
      rcases le_abs'.1 h with h | h <;> push_cast at h <;> omega
    have := trans_avoid_ge hT x (6 * t + 11) (a - (6 * t + 12)) (by ring) hv
    refine le_trans (le_of_eq ?_) this
    have hδ : ((a - (6 * t + 12) : ℕ) : ℚ) = (a : ℚ) - 6 * (t : ℚ) - 12 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hδ, ha_q]
    simp only [LL, mm]
    push_cast; ring
  have ht0 : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
  have hLP := lp_bound (ff adj x) (NN (t : ℚ) (κ : ℚ) uO) (WWc (t : ℚ) (κ : ℚ) uO) (UU (t : ℚ) (κ : ℚ) uO)
    (rho (t : ℚ)) (LL (t : ℚ) (κ : ℚ) uO) hlo hhi (rho_nonneg (t : ℚ) ht0) hL
    (sumW (t : ℚ) (κ : ℚ) uO ht0 hκq)
  /- The certificate. -/
  have hcertE : 0 < base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < eps (t : ℚ) (κ : ℚ) uO i then eps (t : ℚ) (κ : ℚ) uO i * UU (t : ℚ) (κ : ℚ) uO i
        else 0) := by
    rw [exprB_eq]
    rcases Nat.lt_or_ge κ 3 with h2 | h3
    · have hk2 : κ = 2 := by omega
      have : (κ : ℚ) = 2 := by rw [hk2]; norm_num
      rw [this]
      cases uO
      · exact cert2_pos_false _ ht0 _ _ _ _
      · exact cert2_pos_true _ ht0 _ _ _ _
    · have hk3 : (3 : ℚ) ≤ κ := by exact_mod_cast h3
      cases uO
      · simp at haκ
        have hk : 4 * κ ≤ 6 * t + 19 := by omega
        exact cert_pos_false _ _ ht0 hk3 (by exact_mod_cast hk) _ _ _ _
      · simp at haκ
        have hk : 4 * κ ≤ 6 * t + 17 := by omega
        exact cert_pos_true _ _ ht0 hk3 (by exact_mod_cast hk) _ _ _ _
  have hcert : 0 < base (t : ℚ) (κ : ℚ) uO - ∑ i ∈ range 4,
      (if 0 < WWc (t : ℚ) (κ : ℚ) uO i - rho (t : ℚ) * NN (t : ℚ) (κ : ℚ) uO i
        then (WWc (t : ℚ) (κ : ℚ) uO i - rho (t : ℚ) * NN (t : ℚ) (κ : ℚ) uO i) *
          UU (t : ℚ) (κ : ℚ) uO i else 0) := hcertE
  unfold base mm at hcert
  /- Conclusion. -/
  obtain ⟨P, hP, hPc⟩ := hpack p hp
  refine ⟨P, hP, ?_⟩
  have hfin : (((6 * t + 11) * (6 * t + 12) / 2 : ℕ) : ℚ) - 1 < ((6 * t + 11 : ℕ) : ℚ) + valS p.1 p.2 := by
    have hg : (((6 * t + 11) * (6 * t + 12) / 2 : ℕ) : ℚ) = gg (t : ℚ) := by
      have : (6 * t + 11) * (6 * t + 12) = 2 * ((6 * t + 11) * (3 * t + 6)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
      simp only [gg, mm]; push_cast; ring
    rw [hg]
    push_cast
    linarith
  have hceil : (((6 * t + 11) * (6 * t + 12) / 2 : ℕ) : ℤ) - 1 <
      ⌈(((6 * t + 11 : ℕ) : ℚ)) + valS p.1 p.2⌉ := by
    rw [Int.lt_ceil]
    have e : (((((6 * t + 11) * (6 * t + 12) / 2 : ℕ) : ℤ) - 1 : ℤ) : ℚ) =
        (((6 * t + 11) * (6 * t + 12) / 2 : ℕ) : ℚ) - 1 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [e]; exact hfin
  have hfinal : (((6 * t + 11) * (6 * t + 12) / 2 : ℕ) : ℤ) ≤ (P.card : ℤ) := by linarith
  exact_mod_cast hfinal

/-- **`P(n)` for `n ≡ 0 (mod 12)`, `n ≥ 24`, given lean11's design `FSpec n B`.** Every tournament on
`12t + 24` vertices has at least `g(12t + 24) = ((n-1)²/4 + 1)/2` arc-disjoint transitive triangles. -/
theorem P_class0 (t : ℕ) (B : Finset (Finset (Fin (12 * t + 24)))) (hB : FSpec (12 * t + 24) B) :
    NuLB (12 * t + 24) (((12 * t + 24 - 1) ^ 2 / 4 + 1) / 2) := by
  rw [gN_class0]
  intro adj hT
  obtain ⟨x, -, hxmin⟩ := exists_min_image (univ : Finset (Fin (12 * t + 24)))
    (fun v => |2 * (outdeg adj v : ℤ) - ((12 * t + 24 : ℕ) - 1)|) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hbal : ∀ v, |(2 * (outdeg adj x : ℤ) - ((12 * t + 24 : ℕ) - 1))| ≤
      |2 * (outdeg adj v : ℤ) - ((12 * t + 24 : ℕ) - 1)| := fun v => hxmin v (mem_univ v)
  by_cases hx : 12 * t + 24 ≤ 2 * outdeg adj x
  · exact core0 t B hB hT x hbal hx
  · have hr := outdeg_add_rev hT x
    have hbal' : ∀ v, |(2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 24 : ℕ) - 1))| ≤
        |2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 24 : ℕ) - 1)| := by
      intro v
      have hv := outdeg_add_rev hT v
      have e1 : (2 * (outdeg (rev adj) x : ℤ) - ((12 * t + 24 : ℕ) - 1)) =
          -(2 * (outdeg adj x : ℤ) - ((12 * t + 24 : ℕ) - 1)) := by push_cast; omega
      have e2 : (2 * (outdeg (rev adj) v : ℤ) - ((12 * t + 24 : ℕ) - 1)) =
          -(2 * (outdeg adj v : ℤ) - ((12 * t + 24 : ℕ) - 1)) := by push_cast; omega
      rw [e1, e2, abs_neg, abs_neg]
      exact hbal v
    obtain ⟨P, hP, hc⟩ := core0 t B hB hT.rev x hbal' (by omega)
    obtain ⟨hP', hc'⟩ := packing_of_rev hP
    exact ⟨_, hP', hc'.symm ▸ hc⟩

/-- `P(n)` for every `n ≡ 0 (mod 12)`, `n ≥ 24`, stated with `n`. -/
theorem P_mod0 (n : ℕ) (hn : n % 12 = 0) (h24 : 24 ≤ n) (B : Finset (Finset (Fin n)))
    (hB : FSpec n B) : NuLB n (((n - 1) ^ 2 / 4 + 1) / 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 12 * t + 24 := ⟨(n - 24) / 12, by omega⟩
  exact P_class0 t B hB

end Tuza32.Margin.C0

end
