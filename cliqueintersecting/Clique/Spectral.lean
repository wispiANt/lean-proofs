module
public import Clique.Pilot
@[expose] public section
noncomputable section
open Finset
namespace Clique
variable {E I : Type} [DecidableEq E] [Fintype E]

lemma deltaSum (G H : Finset E) :
    ∑ S, chi G S * chi H S = if G = H then (2:ℝ)^Fintype.card E else 0 := by
  simpa using ortho univ G H

def raw (F : Finset (Finset E)) (S : Finset E) := ∑ G ∈ F, chi G S

lemma inverseRaw (F : Finset (Finset E)) (R : Finset E) :
    ∑ S, raw F S * chi R S = if R ∈ F then (2:ℝ)^Fintype.card E else 0 := by
  simp only [raw, sum_mul]
  rw [sum_comm]
  simp [deltaSum]

lemma energy (F : Finset (Finset E)) (g : Finset E → ℝ) :
    ∑ S, g S * raw F S ^ 2 =
      ∑ G ∈ F, ∑ H ∈ F, ∑ S, g S * (chi G S * chi H S) := by
  simp only [raw, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun H _ => sum_congr rfl fun S _ => by rw [mul_comm (chi H S)]

def agree (G H : Finset E) := univ.filter fun x => (x ∈ G ↔ x ∈ H)

lemma sign_agree (G H S : Finset E) :
    chi (agree G H) S = (-1:ℝ)^S.card * (chi G S * chi H S) := by
  induction S using Finset.induction_on with
  | empty => simp [chi]
  | @insert x S hx ih =>
    rw [chi_insert _ _ _ hx, chi_insert _ _ _ hx, chi_insert _ _ _ hx,
      ih, card_insert_of_notMem hx, pow_succ]
    by_cases hg : x ∈ G <;> by_cases hh : x ∈ H <;> simp [agree,hg,hh]

lemma least_small (C : I → Finset E) (F : Finset (Finset E)) (M : Finset E)
    (hM : M ∈ F) (hmin : ∀ G ∈ F, M.card ≤ G.card)
    (hs : ∀ S, ¬ small C S → raw F S = 0) : small C M := by
  by_contra h
  have hz : ∑ R ∈ M.powerset, (∑ S, raw F S * chi R S) * chi M R = 0 := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun S _ => ?_
    simp_rw [show ∀ R, raw F S * chi R S * chi M R =
      raw F S * (chi S R * chi M R) by intro R; rw [chi_comm R S, mul_assoc]]
    rw [← mul_sum, ortho, inter_self]
    split
    next he =>
      rw [hs S (fun ⟨i,hi⟩ => h ⟨i, Subset.trans (by rw [← he]; exact inter_subset_left) hi⟩),
        zero_mul]
    next => exact mul_zero _
  rw [sum_eq_single_of_mem M (mem_powerset.mpr (Subset.refl _))] at hz
  · rw [inverseRaw, ite_eq_left hM] at hz
    exact (mul_ne_zero (by positivity) (by unfold chi; exact pow_ne_zero _ (by norm_num))) hz
  · intro R hr hne
    have hn : R ∉ F := fun hf => hne (eq_of_subset_of_card_le (mem_powerset.mp hr) (hmin R hf))
    simp [inverseRaw, hn]

lemma count_up (M : Finset E) :
    (univ.filter fun G : Finset E => M ⊆ G).card = 2^(Fintype.card E - M.card) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ M), ← card_powerset]
  refine card_bij (fun G _ => G \ M) ?_ ?_ ?_
  · intro G _
    simp only [mem_powerset]
    exact sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  · simp only [mem_filter, mem_univ, true_and]
    intro G hg H hh he
    ext x
    have := Finset.ext_iff.mp he x
    simp only [mem_sdiff] at this
    grind
  · intro G hg
    refine ⟨G ∪ M, by simp, ?_⟩
    have hh := mem_powerset.mp hg
    ext x
    simp only [mem_sdiff,mem_union]
    grind

lemma spectral (C : I → Finset E) [Nonempty I] (m : ℕ) (hc : ∀ i, (C i).card = m)
    (F : Finset (Finset E)) (hF : ∀ G ∈ F, ∀ H ∈ F, ∃ i, C i ⊆ G ∩ H)
    (f : Finset E → ℝ) (hv : ∀ S, small C S → f S = value m S.card)
    (hb : ∀ S, ¬ small C S → |f S| < 1)
    (hw : ∀ T, (∃ i, C i ⊆ T) → walsh f T = 0) :
    F.card ≤ 2^(Fintype.card E - m) ∧
    (F.card = 2^(Fintype.card E - m) ↔ ∃ i, ∀ G, G ∈ F ↔ C i ⊆ G) := by
  let g := fun S : Finset E => f S * (-1:ℝ)^S.card
  have h0 : ∑ S, g S * raw F S ^ 2 = 0 := by
    rw [energy]
    refine sum_eq_zero fun G hG => sum_eq_zero fun H hH => ?_
    obtain ⟨i, hi⟩ := hF G hG H hH
    have he := hw (agree G H) ⟨i, fun x hx => by
      obtain ⟨hg,hh⟩ := mem_inter.mp (hi hx)
      simp [agree,hg,hh]⟩
    simpa only [walsh, sign_agree, g, mul_assoc] using he
  have hp : ∑ S, raw F S ^ 2 = (2:ℝ)^Fintype.card E * F.card := by
    have h := energy F (fun _ => 1)
    simp only [one_mul, deltaSum] at h
    rw [h]
    simp [mul_comm]
  let b := fun S : Finset E => (1 + g S - (if S = ∅ then (2:ℝ)^m else 0)) * raw F S ^ 2
  have hs : ∑ S, b S = (2:ℝ)^Fintype.card E * F.card - 2^m * (F.card:ℝ)^2 := by
    simp only [b, sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib, hp, h0,
      ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    simp [raw, chi]
  have hpos : ∀ S, ¬ small C S → 0 < 1 + g S := by
    intro S hn
    have h : |g S| < 1 := by simpa [g, abs_mul, abs_pow] using hb S hn
    linarith [(abs_lt.mp h).1]
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have he : small C ∅ := ⟨i₀, empty_subset _⟩
  have hn : ∀ S ∈ (univ : Finset (Finset E)), 0 ≤ b S := by
    intro S _
    apply mul_nonneg _ (sq_nonneg _)
    by_cases hz : S = ∅
    · subst S; simp [g,hv ∅ he,value]
    rw [ite_eq_right hz, sub_zero]
    by_cases h : small C S
    · simp only [g, hv S h, value, ite_eq_right (mt card_eq_zero.mp hz), neg_mul,
        ← mul_pow, one_mul]
      norm_num
    exact (hpos S h).le
  have hm : m ≤ Fintype.card E := (hc i₀) ▸ card_le_univ (C i₀)
  have hD : (2:ℝ)^Fintype.card E = 2^m * 2^(Fintype.card E - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [hD] at hs
  constructor
  · by_contra! ht
    have htr : (2:ℝ)^(Fintype.card E - m) < F.card := by exact_mod_cast ht
    have ht' := mul_lt_mul_of_pos_left htr
      (show 0 < (2:ℝ)^m * F.card from mul_pos (by positivity) (lt_trans (by positivity) htr))
    linarith [sum_nonneg hn]
  constructor
  · intro hcard
    have hz : ∑ S, b S = 0 := by rw [hs,hcard]; push_cast; ring
    have hr : ∀ S, ¬ small C S → raw F S = 0 := by
      intro S h
      have hb' := (sum_eq_zero_iff_of_nonneg hn).mp hz S (mem_univ _)
      have hne : S ≠ ∅ := by rintro rfl; contradiction
      simp only [b, ite_eq_right hne, sub_zero] at hb'
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hb').resolve_left (hpos S h).ne')
    obtain ⟨M,hM,hmin⟩ := exists_min_image F Finset.card (card_pos.mp (by rw [hcard]; positivity))
    obtain ⟨i,hi⟩ := least_small C F M hM hmin hr
    have sub : F ⊆ univ.filter (fun G => C i ⊆ G) := by
      intro G hG
      obtain ⟨j,hj⟩ := hF M hM G hG
      have e := eq_of_subset_of_card_le ((hj.trans inter_subset_left).trans hi)
        (by rw [hc,hc])
      exact mem_filter.mpr ⟨mem_univ _, e ▸ hj.trans inter_subset_right⟩
    have eq := eq_of_subset_of_card_le sub (by rw [count_up,hc,hcard])
    exact ⟨i,fun G => by rw [eq]; simp⟩
  · rintro ⟨i,hi⟩
    have e : F = univ.filter (fun G => C i ⊆ G) := by ext; simp [hi]
    rw [e,count_up,hc]
end Clique
