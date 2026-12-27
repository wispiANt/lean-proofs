module

public import PachTardos.Local

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

@[simp] lemma mem_lengths : m ∈ lengths p t ↔ winsPair p t m := by
  classical
  rw [lengths,mem_filter,mem_range]
  exact and_iff_right_of_imp fun h => Nat.lt_succ_of_le h.2.1

lemma no_odd (hp : capped p) (hn : t ≤ n) (ho : ∀ k, ¬winsPair p t (t+2*k+1)) :
    winsPair p t (t+2*s) ↔ wins p t s := by
  refine ⟨winsPair.single hp,fun hw => ?_⟩
  obtain ⟨j,hj⟩ := pair_exists p hn
  rcases split_length hj.1 with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · have he : P p t (t+2*k) = P p t (t+2*s) := by
      rw [P_even,P_even,(hj.single hp).eq hw]
    exact ⟨by omega,hw.1,fun j h h' => (hj.2.2 j h h').trans he.le⟩
  exact (ho _ hj).elim

lemma few_even (hp : capped p) (ht : 2 ≤ t) (hn : t ≤ n)
    (ho : ∀ k, ¬winsPair p t (t+2*k+1)) : (lengths p t).card ≤ 2 := by
  obtain ⟨j,hj⟩ := pair_exists p hn
  have hh : (lengths p t).Nonempty := ⟨j,mem_lengths.mpr hj⟩
  let m := (lengths p t).min' hh
  have hm : winsPair p t m := mem_lengths.mp (min'_mem _ hh)
  have hs : lengths p t ⊆ {m,m+2} := by
    intro k hk
    have hv : m ≤ k := min'_le _ _ hk
    have hw := mem_lengths.mp hk
    rcases split_length hm.1 with ⟨u,hu⟩ | ⟨u,hu⟩
    · rcases split_length hw.1 with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · rw [hu] at hm
        have := singleTies_proof p t hp ht hn v u (hw.single hp) (hm.single hp)
        simp;omega
      exact (ho _ hw).elim
    exact (ho u (hu ▸ hm)).elim
  exact (card_le_card hs).trans (by simp)

lemma odd_subset (hp : capped p) (ht : 2 ≤ t) (hw : winsPair p t (t+2*s+1)) :
    lengths p t ⊆ {t+2*s,t+2*s+1,t+2*s+2} := by
  intro j hj
  have := hw.dominates.bounds hp ht (mem_lengths.mp hj)
  simp; omega

lemma card_three (m : ℕ) : ({m,m+1,m+2} : Finset ℕ).card = 3 := by simp

theorem pairTies_proof : PairTies := by
  intro n p t hp ht hn
  refine ⟨?_,?_,fun ho _ => no_odd hp hn ho⟩
  · by_cases ho : ∃ k, winsPair p t (t+2*k+1)
    · obtain ⟨k,hk⟩ := ho
      exact (card_le_card (odd_subset hp ht hk)).trans (card_three _).le
    exact (few_even hp ht hn (not_exists.mp ho)).trans (by decide)
  intro k
  dsimp only
  intro hk
  rw [Nat.add_sub_cancel]
  refine ⟨⟨fun h => ⟨h.dominates.2.1,fun hh => h.2.2 _ (by omega) hh⟩,?_⟩,?_⟩
  · rintro ⟨hl,hr⟩
    apply Dominates.win hp ht
    exact ⟨hk,hl,fun h => by rw [show t+2*(k+1) = t+2*k+1+1 by omega];exact hr (by omega)⟩
  intro h j hj
  have := h.dominates.bounds hp ht hj
  omega

def Triple (p : Prob n) (t s : ℕ) := winsPair p t (t+2*s) ∧
  winsPair p t (t+2*s+1) ∧ winsPair p t (t+2*s+2)

lemma Triple.list (hp : capped p) (ht : 2 ≤ t) (h : Triple p t s) :
    lengths p t = {t+2*s,t+2*s+1,t+2*s+2} := by
  refine Subset.antisymm (odd_subset hp ht h.2.1) ?_
  exact insert_subset (mem_lengths.mpr h.1) (insert_subset (mem_lengths.mpr h.2.1)
    (singleton_subset_iff.mpr (mem_lengths.mpr h.2.2)))

lemma three_iff (hp : capped p) (ht : 2 ≤ t) (hn : t ≤ n) :
    (lengths p t).card = 3 ↔ ∃ s, Triple p t s := by
  constructor
  · intro he
    by_cases ho : ∃ k, winsPair p t (t+2*k+1)
    · obtain ⟨k,hk⟩ := ho
      have h := eq_of_subset_of_card_le (odd_subset hp ht hk) ((card_three _).le.trans he.ge)
      exact ⟨k,mem_lengths.mp (by rw [h];simp),hk,mem_lengths.mp (by rw [h];simp)⟩
    have := few_even hp ht hn (not_exists.mp ho)
    omega
  rintro ⟨s,h⟩
  rw [h.list hp ht,card_three]
end PT
