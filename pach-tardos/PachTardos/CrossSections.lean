module

public import PachTardos.Shadow

@[expose] public section

noncomputable section
namespace PT.Rank
open Finset
variable {α : Type*} [DecidableEq α] {I : Finset α} {w : α → ℝ}
  {P M Q N : Finset (Finset α)} {r j l : ℕ} {B : ℝ}

structure Pair (I : Finset α) (r : ℕ) (P M Q N : Finset (Finset α)) : Prop where
  left : ∀ E ∈ P, E ⊆ I
  right : ∀ F ∈ Q, F ⊆ I
  subLeft : M ⊆ P
  subRight : N ⊆ Q
  budget : ∀ E ∈ P, ∀ F ∈ Q, (E ∪ F).card ≤ r
  strictLeft : ∀ E ∈ M, ∀ F ∈ Q, (E ∪ F).card < r
  strictRight : ∀ E ∈ P, ∀ F ∈ N, (E ∪ F).card < r

lemma Pair.symm (h : Pair I r P M Q N) : Pair I r Q N P M :=
  ⟨h.right,h.left,h.subRight,h.subLeft,
   fun F hf E he => by rw [union_comm]; exact h.budget E he F hf,
   fun F hf E he => by rw [union_comm]; exact h.strictRight E he F hf,
   fun F hf E he => by rw [union_comm]; exact h.strictLeft E he F hf⟩

def mass₂ (w : α → ℝ) (B : ℝ) (P M : Finset (Finset α)) := weight w P + B*weight w M

def BestPair (w : α → ℝ) (B : ℝ) (I : Finset α) (r : ℕ)
    (P M Q N : Finset (Finset α)) : Prop :=
  ∀ P' M' Q' N', Pair I r P' M' Q' N' →
    mass₂ w B P' M' * mass₂ w B Q' N' ≤ mass₂ w B P M * mass₂ w B Q N

lemma BestPair.symm (h : BestPair w B I r P M Q N) : BestPair w B I r Q N P M := by
  intro Q' N' P' M' hp
  rw [mul_comm,mul_comm (mass₂ w B Q N)]
  exact h _ _ _ _ hp.symm

def piv (P M : Finset (Finset α)) (j : ℕ) := (P \ M).filter fun E => E.card = j

lemma Pair.change (h : Pair I r P M Q N) (hd : below P M) (hr : j+l = r) :
    Pair I r P (M ∪ piv P M j) (Q \ piv Q N l) N := by
  refine ⟨h.left,fun F hf => h.right F (mem_sdiff.mp hf).1, union_subset h.subLeft
    (fun E he => (mem_sdiff.mp (mem_filter.mp he).1).1), ?_,
    fun E he F hf => h.budget E he F (mem_sdiff.mp hf).1, ?_, h.strictRight⟩
  · intro F hf
    exact mem_sdiff.mpr ⟨h.subRight hf,fun hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hf⟩
  intro E he F hf
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hf
  rcases mem_union.mp he with hm | he
  · exact h.strictLeft E hm F hq
  obtain ⟨he,hc⟩ := mem_filter.mp he
  have hp := (mem_sdiff.mp he).1
  refine lt_of_le_of_ne (h.budget E hp F hq) ?_
  intro heq
  have hdis : Disjoint E F := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have hlt := h.strictLeft _ (hd E hp _ (erase_ssubset hx)) F hq
    have hu : E.erase x ∪ F = E ∪ F := by
      ext y
      by_cases hy : y = x
      · simp [hy,hx']
      · simp [hy]
    rw [hu,heq] at hlt
    exact lt_irrefl _ hlt
  have hf' : F ∉ N := fun hh => (h.strictRight E hp F hh).ne heq
  rw [card_union_of_disjoint hdis] at heq
  exact hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,hf'⟩,by omega⟩)

lemma change_product (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N)
    (hd : below P M) (hr : j+l = r) (hp : 0 < mass₂ w B P M) (hq : 0 < mass₂ w B Q N) :
    (1+B*(weight w (piv P M j) / mass₂ w B P M)) *
      (1-weight w (piv Q N l) / mass₂ w B Q N) ≤ 1 := by
  have h1 := ho _ _ _ _ (h.change hd hr)
  have hd' : Disjoint M (piv P M j) :=
    disjoint_left.mpr fun _ hm hh => (mem_sdiff.mp (mem_filter.mp hh).1).2 hm
  have hs : piv Q N l ⊆ Q := fun _ hh => (mem_sdiff.mp (mem_filter.mp hh).1).1
  have he : mass₂ w B P (M ∪ piv P M j) = mass₂ w B P M + B*weight w (piv P M j) := by
    unfold mass₂ weight
    rw [sum_union hd',mul_add,add_assoc]
  have he' : mass₂ w B (Q \ piv Q N l) N = mass₂ w B Q N - weight w (piv Q N l) := by
    unfold mass₂ weight
    linarith only [sum_sdiff (f := wt w) hs]
  rw [he,he'] at h1
  field_simp
  linarith only [h1]

lemma piv_rank (h : Pair I r P M Q N) : piv P M j ⊆ I.powersetCard j :=
  fun E he => mem_powersetCard.mpr
    ⟨h.left E (mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩

theorem pair_large (hw : ∀ i ∈ I, 1 ≤ w i) (hB : 1 < B)
    (h : Pair I r P M Q N) (ho : BestPair w B I r P M Q N)
    (hd : below P M) (hd' : below Q N)
    (hp : 0 < mass₂ w B P M) (hq : 0 < mass₂ w B Q N)
    (hr : j+1+l = r) (hne : (piv P M (j+1)).Nonempty) :
    (B^2-1)*F w I (j+1) ≤ total w I (j+1) := by
  have hs : piv P M (j+1) ⊆ P \ M := filter_subset _ _
  have hc := piv_rank (j := j+1) h
  have hj := powersetCard_nonempty.mp (hne.mono hc)
  have hm (E) (he : E ∈ M) (T) (ht : T ⊆ E) : T ∈ M := by
    rcases eq_or_ne T E with rfl | hn
    · exact he
    · exact hd E (h.subLeft he) T (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hn⟩)
  refine terminal_large hw hj hc (fun E he => hd E (mem_sdiff.mp (hs he)).1) hm
    h.left h.subLeft hs hne hB (change_product h ho hd hr hp hq) ?_
  rw [mul_comm]
  exact change_product h.symm ho.symm hd' (show l+(j+1) = r by omega) hq hp
end PT.Rank
