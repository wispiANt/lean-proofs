module

public import PachTardos.Symmetry

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {c : ℝ} {n : ℕ}

lemma strict_prev (hw : ∀ i ∈ I, 1 ≤ w i) (hc : 1 < c)
    (h : 0 ≤ growth w I c (n+1)) : 0 < growth w I c n := by
  induction I using Finset.induction_on generalizing n with
  | empty =>
    rw [growth_empty] at h
    linarith
  | @insert x I hx ih =>
    have h0 : ∀ i ∈ insert x I, 0 ≤ w i := fun _ hi => zero_le_one.trans (hw _ hi)
    have h1 := growth_remove h0 (mem_insert_self x I) h
    rw [erase_insert hx] at h1
    cases n with
    | zero => simp
    | succ n =>
      rw [growth_insert hx]
      exact add_pos_of_nonneg_of_pos h1 (mul_pos
        (zero_lt_one.trans_le (hw _ (mem_insert_self _ _)))
        (ih (fun i hi => hw i (mem_insert_of_mem hi)) h1))

lemma strict_earlier (hw : ∀ i ∈ I, 1 ≤ w i) (hc : 1 < c)
    (h : 0 ≤ growth w I c n) {j} (hj : j < n) : 0 < growth w I c j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' := strict_prev hw hc h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hh
    · exact h'
    · exact ih h'.le hh

lemma improve_balance (hw : ∀ i ∈ I, 1 ≤ w i) {a b : ℕ} (hab : a+1 < b)
    (hb : b ≤ I.card) : F w I (a+1) * F w I (b+1) < F w I (a+2) * F w I b := by
  have hp : 0 < F w I b := by
    cases b with
    | zero => omega
    | succ n => exact prefix_pos hw n
  let c := F w I (b+1) / F w I b
  have hc : 1 < c := by
    rw [show c = _ from rfl,lt_div_iff₀ hp,one_mul,F_succ]
    exact lt_add_of_pos_right _ (total_pos hw hb)
  have hg : 0 ≤ growth w I c b := by
    unfold growth c
    rw [div_mul_cancel₀ _ hp.ne',sub_self]
  have h1 := strict_earlier hw hc hg hab
  unfold growth c at h1
  rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ hp,mul_comm] at h1
  exact h1
end PT.Rank

namespace PT.Height
open Finset PT.Rank

variable {α : Type*} [LinearOrder α] {I : Finset α} {w : α → ℝ}
  {A D : Finset (Finset α)} {r a b : ℕ}

def cap (I : Finset α) (a : ℕ) := I.powerset.filter fun E => E.card ≤ a

omit [LinearOrder α] in
lemma cap_iff {E : Finset α} : E ∈ cap I a ↔ E ⊆ I ∧ E.card ≤ a := by
  simp [cap]

omit [LinearOrder α] in
lemma cap_weight (w : α → ℝ) (I : Finset α) (a : ℕ) :
    weight w (cap I a) = F w I (a+1) := by
  have h := cut_sum w I (a : ℤ)
  simpa [weight,cap,sum_filter,cutMass] using h

lemma cap_pair (hh : a+b ≤ r) : admissible r (cap I a) (cap I b) := by
  intro E he F hf
  exact (card_union_le _ _).trans ((Nat.add_le_add (cap_iff.mp he).2 (cap_iff.mp hf).2).trans hh)

lemma symmetric_cap (hs : symmetric I ∅ A) (ha : A ⊆ I.powerset)
    (hd : downset A) (hp : 0 < weight w A) :
    ∃ a ≤ I.card, A = cap I a := by
  have hn : A.Nonempty := by
    by_contra h
    simp [weight,not_nonempty_iff_eq_empty.mp h] at hp
  obtain ⟨E,he,hmax⟩ := exists_max_image A Finset.card hn
  refine ⟨E.card,card_le_card (mem_powerset.mp (ha he)),Subset.antisymm ?_ ?_⟩
  · exact fun F hf => cap_iff.mpr ⟨mem_powerset.mp (ha hf),hmax F hf⟩
  intro F hf
  obtain ⟨hF,hc⟩ := cap_iff.mp hf
  obtain ⟨G,hG,hg⟩ := exists_subset_card_eq hc
  have hg' := hG.trans (mem_powerset.mp (ha he))
  exact hs G (hd E he G hG) F (hF.trans subset_union_left)
    (by simp [left,inter_eq_right.mpr hF,inter_eq_right.mpr hg',hg])

lemma caps_bound (hr : r < I.card) (ha : a ≤ I.card) (hb : b ≤ I.card)
    (ht : admissible r (cap I a) (cap I b)) : a+b ≤ r := by
  obtain ⟨F,hf,hfc⟩ := exists_subset_card_eq hb
  obtain ⟨E,he,hec,hu⟩ := pack hf ha
  have := ht E (cap_iff.mpr ⟨he,hec.le⟩) F (cap_iff.mpr ⟨hf,hfc.le⟩)
  omega

lemma caps_tight (hr : r < I.card) (ha : a ≤ I.card) (hb : b ≤ I.card)
    (h : ActivePair w I r (cap I a) (cap I b)) : a+b = r := by
  have hh := caps_bound hr ha hb h.feasible
  by_contra hn
  obtain ⟨E,he,hec⟩ := exists_subset_card_eq (show a+1 ≤ I.card by omega)
  have hs := cap_pair (I := I) (show a+1+b ≤ r by omega)
  have hmem := augment h.unit h.left h.right h.optimal h.feasible h.positive' he
    (hs _ (cap_iff.mpr ⟨he,hec.le⟩))
  have := (cap_iff.mp hmem).2
  omega

lemma caps_close (hw : ∀ i ∈ I, 1 ≤ w i) (hb : b ≤ I.card)
    (hh : a+b = r) (ho : Rank.best w I r (cap I a) (cap I b)) : b ≤ a+1 := by
  by_contra! h
  have hopt := ho (cap I (a+1)) (cap I (b-1)) (filter_subset _ _) (filter_subset _ _)
    (cap_pair (by omega))
  simp only [cap_weight,show b-1+1 = b by omega] at hopt
  exact (improve_balance hw h hb).not_ge hopt

theorem ActivePair.cuts (h : ActivePair w I r A D) (hr : r < I.card) :
    (A = cap I (r/2) ∧ D = cap I (r-r/2)) ∨
    (D = cap I (r/2) ∧ A = cap I (r-r/2)) := by
  obtain ⟨hl,hr'⟩ := h.symmetric hr
  obtain ⟨a,ha,rfl⟩ := symmetric_cap hl h.left h.down h.positive
  obtain ⟨b,hb,rfl⟩ := symmetric_cap hr' h.right h.symm.down h.positive'
  have he := caps_tight hr ha hb h
  have h1 := caps_close h.unit hb he h.optimal
  have h2 := caps_close h.unit ha ((Nat.add_comm b a).trans he) h.symm.optimal
  rcases le_total a b with hab | hab
  · left
    rw [show r/2 = a by omega,show r-a = b by omega]
    exact ⟨rfl,rfl⟩
  · right
    rw [show r/2 = b by omega,show r-b = a by omega]
    exact ⟨rfl,rfl⟩
end PT.Height
