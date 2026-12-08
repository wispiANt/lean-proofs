module

public import FracTT4.Defs

@[expose] public section

/-! Every tournament on at least 8 vertices has a TT4 (`exists_TT4`). -/

namespace FracTT4.Exact
open Finset

private theorem side {n : ℕ} (T : Tournament n) (S : Finset (Fin n))
    (a : Fin n) (k : ℕ) (hS : 2 * k ≤ (S.erase a).card + 1) :
    ∃ R : Finset (Fin n), k ≤ R.card ∧ R ⊆ S.erase a ∧
      ((∀ b ∈ R, T.adj a b) ∨ (∀ b ∈ R, T.adj b a)) := by
  classical
  let P := (S.erase a).filter (T.adj a)
  let M := (S.erase a).filter fun b => ¬ T.adj a b
  have hdis : Disjoint P M := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hun : P ∪ M = S.erase a := by
    ext x
    by_cases hx : T.adj a x <;> simp [P, M, hx]
  have h : P.card + M.card = (S.erase a).card := by
    rw [← card_union_of_disjoint hdis, hun]
  by_cases hk : k ≤ P.card
  · exact ⟨P, hk, filter_subset _ _, Or.inl fun _ hb => (mem_filter.mp hb).2⟩
  · refine ⟨M, by omega, filter_subset _ _, Or.inr fun b hb => ?_⟩
    obtain ⟨hm, hn⟩ := mem_filter.mp hb
    exact (T.tour b a (mem_erase.mp hm).1).mpr hn

private def TransOn {n : ℕ} (T : Tournament n) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, T.adj a b → T.adj b c → T.adj a c

private theorem insert_trans {n : ℕ} {T : Tournament n} {S : Finset (Fin n)}
    {v : Fin n} (hn : v ∉ S) (h : TransOn T S)
    (dir : (∀ u ∈ S, T.adj v u) ∨ (∀ u ∈ S, T.adj u v)) : TransOn T (insert v S) := by
  have opp : ∀ u ∈ S, ¬ (T.adj v u ∧ T.adj u v) := by
    intro u hu hh
    exact (T.tour v u (fun he => hn (he ▸ hu))).mp hh.1 hh.2
  intro a ha b hb c hc hab hbc
  simp only [mem_insert] at ha hb hc
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> rcases hc with rfl | hc
  · exact (T.irrefl _ hab).elim
  · exact (T.irrefl _ hab).elim
  · exact (opp _ hb ⟨hab,hbc⟩).elim
  · rcases dir with hout | hin
    · exact hout _ hc
    · exact (opp _ hb ⟨hab, hin _ hb⟩).elim
  · exact (T.irrefl _ hbc).elim
  · rcases dir with hout | hin
    · exact (opp _ ha ⟨hout _ ha, hab⟩).elim
    · exact (opp _ hc ⟨hbc, hin _ hc⟩).elim
  · rcases dir with hout | hin
    · exact (opp _ hb ⟨hout _ hb, hbc⟩).elim
    · exact hin _ ha
  · exact h a ha b hb c hc hab hbc

theorem exists_TT4 {n : ℕ} (hn : 8 ≤ n) (T : Tournament n) : ∃ Q, IsTT4 T Q := by
  classical
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨S, hS, hs, hds⟩ := side T univ v 4 (by simp; omega)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨R, hR, hr, hdr⟩ := side T S a 2 (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (R.erase b).card by rw [card_erase_of_mem hb]; omega)
  obtain ⟨hcb, hcR⟩ := mem_erase.mp hc
  have hcS := hr hcR
  have hbS := hr hb
  have haR : a ∉ R := fun h => (mem_erase.mp (hr h)).1 rfl
  let P : Finset (Fin n) := {b, c}
  have hp : P ⊆ R := by intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have trP : TransOn T P := by
    apply insert_trans (S := {c}) (v := b)
    · simpa using hcb.symm
    · intro x hx y hy z hz hxy _
      simp only [mem_singleton] at hx hy hz
      subst x; subst y; subst z
      exact (T.irrefl _ hxy).elim
    · by_cases h : T.adj b c
      · exact Or.inl (by simpa using h)
      · have h' := (T.tour c b hcb).mpr h
        exact Or.inr (by simpa using h')
  have trA : TransOn T (insert a P) := insert_trans (fun h => haR (hp h)) trP
    (hdr.imp (fun h x hx => h x (hp hx)) (fun h x hx => h x (hp hx)))
  have sub : insert a P ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · exact (mem_erase.mp (hr (hp hx))).2
  have hv : v ∉ insert a P := fun h => (mem_erase.mp (hs (sub h))).1 rfl
  have trV := insert_trans hv trA
    (hds.imp (fun h x hx => h x (sub hx)) (fun h x hx => h x (sub hx)))
  refine ⟨insert v (insert a P), ?_, trV⟩
  have hap : a ∉ P := fun h => haR (hp h)
  rw [card_insert_of_notMem hv, card_insert_of_notMem hap]
  simp [P, hcb.symm]

end FracTT4.Exact
