module

public import PachTardos.Tiny

@[expose] public section
noncomputable section
namespace PT
open Finset Rank
variable {n t m k r s : ℕ} {p : Prob n} {A B : Family n}
  {I J : Finset (Fin n)} {a b : Fin n}

def traceLift (p : Prob n) (A : Family n) := cylinder (support p) A
@[simp] lemma mem_trace {X : Finset (Fin n)} :
    X ∈ traceLift p A ↔ X ∩ support p ∈ A := by simp [traceLift,cylinder]

lemma trace_part : traceLift p A ∩ (support p).powerset = A ∩ (support p).powerset := by
  ext X
  by_cases hs : X ⊆ support p
  · simp [inter_eq_left.mpr hs,hs]
  simp [hs]

lemma trace_cross (hc : cross t A A) : cross t (traceLift p A) (traceLift p A) := by
  intro X hx Y hy
  exact (hc _ (mem_trace.mp hx) _ (mem_trace.mp hy)).trans
    (card_le_card (inter_subset_inter inter_subset_left inter_subset_left))

lemma trace_insert {X : Finset (Fin n)} (hc : cross t A A) (hx : X ∈ A) :
    cross t (insert X (traceLift p A)) (insert X (traceLift p A)) := by
  have aux (Y) (hy : Y ∈ insert X (traceLift p A)) : ∃ Z ∈ A, Z ⊆ Y := by
    rcases mem_insert.mp hy with rfl | e
    · exact ⟨_,hx,Subset.rfl⟩
    exact ⟨_,mem_trace.mp e,inter_subset_left⟩
  intro U hu V hv
  obtain ⟨Y,hy,hY⟩ := aux _ hu
  obtain ⟨Z,hz,hZ⟩ := aux _ hv
  exact (hc Y hy Z hz).trans (card_le_card (inter_subset_inter hY hZ))

lemma Closed.trace_mass (h : Closed p) (A : Family n) : mass p (traceLift p A) = mass p A := by
  rw [h.restrict,trace_part,← h.restrict]

lemma forced (hp : capped p) (hw : wins p t s) (ht : 1 ≤ t)
    (he : mass p B = G p t s) (hc : ∀ X ∈ A, cross t (insert X B) (insert X B)) : A ⊆ B := by
  have hh := ((oneFamily_proof p t hp ht (by have := hw.1;omega)).2.1 s hw).1
  intro X hx
  by_contra hn
  have h := (hh.2 ⟨_,hc X hx,rfl⟩).trans he.ge
  unfold mass at h
  rw [sum_insert hn] at h
  exact (atom_pos (interior hp) univ X).not_ge (by
    unfold atom; linarith only [h])

namespace Extension
variable {q : Prob n} (h : Extension p q)
include h

lemma trace_value (A : Family n) : mass p A = mass q (traceLift p A) :=
  (h.base.trace_mass A).symm.trans ((depends_cylinder _ _).mass_eq h.same)

lemma greatest (ht : 1 ≤ t) (hs : t ≤ (support p).card) (hw : wins q t s) :
    wins p t s ∧ IsGreatest {v | ∃ A, cross t A A ∧ mass p A = v} (G p t s) := by
  have hn : t ≤ n := by have := hw.1;omega
  have hh := ((oneFamily_proof q t h.cap ht hn).2.1 s hw).1
  have hv := h.candidate (h.supported ht hs hw)
  have hl (X) (hc : cross t X X) : mass p X ≤ G p t s := by
    rw [h.trace_value,hv]
    exact hh.2 ⟨_,trace_cross hc,rfl⟩
  refine ⟨⟨hw.1,fun k hk => hl _ (cut_cross (by rw [first_card hk];omega))⟩,
    ⟨_,cut_cross (by rw [first_card hw.1];omega),rfl⟩,?_⟩
  rintro v ⟨X,hc,rfl⟩
  exact hl X hc

lemma descend (ht : 1 ≤ t) (hs : t ≤ (support p).card) (ha : shape q t A) : shape p t A := by
  rw [shape] at ha ⊢
  split <;> rename_i e
  · rw [if_pos e] at ha
    rw [h.same_fair]
    split
    · rename_i f
      rw [if_pos f] at ha
      obtain ⟨j,hj,hA⟩ := ha
      exact ⟨j,(h.winner_top (card_pos.mp (by omega)) hj).2,hA⟩
    · rename_i f; rwa [if_neg f] at ha
  rw [if_neg e] at ha
  obtain ⟨k,I,hk,hI,hA⟩ := ha
  exact ⟨k,I,(h.greatest ht hs hk).1,(h.best (h.supported ht hs hk) hI).2,hA⟩

lemma shape_value (ht : 1 ≤ t) (hs : t ≤ (support p).card) (hw : wins q t s)
    (ha : shape p t A) : cross t A A ∧ mass p A = G p t s := by
  have hw' := (h.greatest ht hs hw).1
  rw [shape] at ha
  split at ha
  · rename_i e;subst t
    obtain ⟨j,hj⟩ := top_exists h.cap (by have := hw.1;omega)
    obtain ⟨hjs,hjp⟩ := h.winner_top (card_pos.mp hs) hj
    have hv : G p 1 s = p j := by
      rw [h.candidate (h.supported ht hs hw),h.same _ hjs]
      exact ((oneFamily_proof q 1 h.cap ht (by have := hw.1;omega)).2.1 s hw).2.2 rfl j hj
    rw [hv]
    split at ha
    · obtain ⟨i,hi,rfl⟩ := ha
      exact ⟨star_cross _,by rw [star_mass];exact le_antisymm (hjp i) (hi j)⟩
    · rename_i f
      have hq : shape q 1 A := by rw [shape,if_pos rfl,← h.same_fair,if_neg f];exact ha
      obtain ⟨hc,he⟩ := (one_shape h.cap hj).mpr hq
      obtain ⟨D,_,rfl,_⟩ := ha
      have hh : fair p ⊆ support p := fun i hi =>
        mem_support.mpr (by rw [mem_fair.mp hi];norm_num)
      rw [((depends_cylinder _ _).mono hh).mass_eq h.same,h.same _ hjs]
      exact ⟨hc,he⟩
  obtain ⟨r,I,hr,hI,rfl⟩ := ha
  exact ⟨cut_cross (by rw [hI.1];omega),
    (best_mass hI (first_best h.base.order hr.1) r).trans (hr.eq hw')⟩
end Extension
end PT
