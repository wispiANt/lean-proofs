module

public import PachTardos.CrossSections

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {P M Q N : Finset (Finset α)} {r j l : ℕ} {B : ℝ}

lemma free_sections (h : Pair I r P M Q N) : Pair I r P P N N :=
  ⟨h.left,fun F hf => h.right F (h.subRight hf),Subset.refl _,Subset.refl _,
    fun E he F hf => (h.strictRight E he F hf).le,h.strictRight,h.strictRight⟩

lemma free_product (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N) :
    (1+B)^2 * weight w P * weight w N ≤ mass₂ w B P M * mass₂ w B Q N := by
  have hh := ho _ _ _ _ (free_sections h)
  unfold mass₂ at *
  linarith only [hh]

lemma activity_scalar {p m q n : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ m) (hpm : m < p)
    (hz : 0 < q+B*n)
    (h1 : (1+B)^2*p*n ≤ (p+B*m)*(q+B*n))
    (h2 : (1+B)^2*q*m ≤ (q+B*n)*(p+B*m)) : B^2*m ≤ p := by
  have hp := hm.trans hpm.le
  have hh : (1+B)^2*p*m ≤ (p+B*m)^2 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hb hm),
      mul_le_mul_of_nonneg_right h2 hp]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hpm)
  linarith only [hh]

lemma active_bound (hw : ∀ i ∈ I, 1 ≤ w i) (hb : 0 ≤ B)
    (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N)
    (hne : (P \ M).Nonempty) (hq : 0 < mass₂ w B Q N) :
    B^2 * weight w M ≤ weight w P := by
  have hpos : 0 < weight w (P \ M) :=
    sum_pos (fun E he => wt_pos hw (h.left E (mem_sdiff.mp he).1)) hne
  have heq : weight w (P \ M) + weight w M = weight w P := sum_sdiff h.subLeft
  have hm : 0 ≤ weight w M :=
    sum_nonneg fun E he => (wt_pos hw (h.left E (h.subLeft he))).le
  exact activity_scalar hb hm (by linarith) hq (free_product h ho) (free_product h.symm ho.symm)

lemma partner (hw : ∀ i ∈ I, 1 ≤ w i) (hb : 0 < B)
    (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N)
    (hd : below P M) (hq : 0 < mass₂ w B Q N)
    {E : Finset α} (he : E ∈ P \ M) :
    ∃ F ∈ Q \ N, Disjoint E F ∧ E.card + F.card = r := by
  obtain ⟨hep,hem⟩ := mem_sdiff.mp he
  have hex : ∃ F ∈ Q, (E ∪ F).card = r := by
    by_contra! hn
    have hh : Pair I r P (insert E M) Q N := by
      refine ⟨h.left,h.right,insert_subset hep h.subLeft,h.subRight,h.budget,?_,h.strictRight⟩
      intro S hs F hf
      rcases mem_insert.mp hs with rfl | hm
      · exact lt_of_le_of_ne (h.budget S hep F hf) (hn F hf)
      · exact h.strictLeft S hm F hf
    have hle := le_of_mul_le_mul_right (ho _ _ _ _ hh) hq
    unfold mass₂ weight at hle
    rw [sum_insert hem,mul_add] at hle
    linarith only [hle,mul_pos hb (wt_pos hw (h.left E hep))]
  obtain ⟨F,hf,heq⟩ := hex
  have hdis : Disjoint E F := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have hlt := h.strictLeft _ (hd E hep _ (erase_ssubset hx)) F hf
    have hu : E.erase x ∪ F = E ∪ F := by
      ext y
      by_cases hy : y = x
      · simp [hy,hx']
      · simp [hy]
    rw [hu,heq] at hlt
    exact lt_irrefl _ hlt
  exact ⟨F,mem_sdiff.mpr ⟨hf,fun hn => (h.strictRight E hep F hn).ne heq⟩,
    hdis,(card_union_of_disjoint hdis).symm.trans heq⟩
end PT.Rank

namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I J : Finset α} {w : α → ℝ}
  {P M Q N : Finset (Finset α)} {r : ℕ}

/-- Exclusion of a non-symmetric active segment given the first-outside
price, lengths, and at least two tail entries before the final point. -/
theorem no_priced_segment {A : ℝ} {B W u v : ℕ}
    (ha : 1 ≤ A) (hab : A ≤ (B : ℝ)) (hB : 2 ≤ B)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hb : ∀ i ∈ I, w i ≤ B)
    (hs : J ⊆ I) (hd : 2 ≤ J.card)
    (hlen : u+v+J.card < r) (huv : u ≤ v)
    (hv : v ≤ (I \ J).card) (hW : (∑ i ∈ I \ J, w i) = W)
    (hp : (ratio w (I \ J) u - 1) * ratio w (I \ J) v < A*(A+1))
    (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N)
    (hm : below P M) (hn : below Q N)
    (hz : 0 < mass₂ w B P M) (hz' : 0 < mass₂ w B Q N)
    (hne : (P \ M).Nonempty) : False := by
  have h1 : 1 < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  obtain ⟨E,he⟩ := hne
  obtain ⟨T,ht,_,htot⟩ := partner hw (zero_lt_one.trans h1) h ho hm hz' he
  rcases le_total T.card E.card with hle | hle
  · let j := E.card - 1
    have hj : j+1 = E.card := by unfold j; omega
    have hlarge := pair_large hw h1 h ho hm hn hz hz' (show j+1+T.card = r by omega)
      ⟨E,mem_filter.mpr ⟨he,hj.symm⟩⟩
    exact incompatible ha hab hB hw hb hs hd (by omega) huv hv hW hp hlarge
  · let j := T.card - 1
    have hj : j+1 = T.card := by unfold j; omega
    have hlarge := pair_large hw h1 h.symm ho.symm hn hm hz' hz (show j+1+E.card = r by omega)
      ⟨T,mem_filter.mpr ⟨ht,hj.symm⟩⟩
    exact incompatible ha hab hB hw hb hs hd (by omega) huv hv hW hp hlarge
end PT.Rank
