module

public import CrossUniform.Replace
public import CrossUniform.Shift
public import CrossUniform.Parameters

@[expose] public section

open Finset
namespace CrossUniform
open Orders

structure Frame {n : ℕ} (M N : ℕ) (P Q : ℕ → Fin n) : Prop where
  left : Distinct M P
  right : Distinct N Q
  rev : ∀ i j, i < j → j < M → P j < P i
  inc : ∀ i j, i < j → j < N → Q i < Q j
  before : ∀ x ∈ ground M P, ∀ y ∈ ground N Q, x < y
  cover : ground M P ∪ ground N Q = univ

variable {n M N : ℕ} {P Q : ℕ → Fin n} {A B : Family n}

theorem frame_exists (hn : 0 < n) (he : M+N = n) :
    ∃ P Q : ℕ → Fin n, Frame M N P Q := by
  let P (i : ℕ) : Fin n := ⟨M-1-i,by omega⟩
  let Q (i : ℕ) : Fin n := ⟨if i < N then M+i else 0, by split <;> omega⟩
  refine ⟨P,Q,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j hj h
    have := congrArg Fin.val h
    simp only [P] at this
    omega
  · intro i hi j hj h
    have := congrArg Fin.val h
    simp [Q,hi,hj] at this
    exact this
  · intro i j hij hj
    simp only [P,Fin.mk_lt_mk];omega
  · intro i j hij hj
    simp [Q,hj,hij.trans hj,hij]
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    simp only [P,Q,Fin.mk_lt_mk,ite_eq_left (mem_range.mp hj)]
    have := mem_range.mp hi
    omega
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x.val < M
    · exact mem_union_left _ (mem_image.mpr ⟨M-1-x.val,mem_range.mpr (by omega),
        Fin.ext (by simp only [P];omega)⟩)
    · have hi : x.val-M < N := by omega
      exact mem_union_right _ (mem_image.mpr ⟨x.val-M,mem_range.mpr hi,
        Fin.ext (by simp only [Q,ite_eq_left hi];omega)⟩)

theorem Frame.disj (fr : Frame M N P Q) : Disjoint (ground M P) (ground N Q) :=
  disjoint_left.mpr fun x hx hy => (fr.before x hx x hy).false

def request (J K : Point n) (A : Family n) (X Y : Point n) :=
  ∃ F ∈ A, X ⊆ J \ F ∧ Y ⊆ F ∩ K

theorem Frame.tests (fr : Frame M N P Q) (ha : Shifted A) (hne : A.Nonempty) :
    TestPair M N P Q (request (ground M P) (ground N Q) A) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨F,hF⟩ := hne
    exact ⟨F,hF,empty_subset _,empty_subset _⟩
  · rintro X Y U V hx hy ⟨F,hf,h1,h2⟩
    exact ⟨F,hf,hx.trans h1,hy.trans h2⟩
  · rintro Y i j hij hj X hi hx ⟨F,hf,h1,h2⟩
    have hiP : P i ∈ ground M P := mem_image.mpr ⟨i,mem_range.mpr (hij.trans hj),rfl⟩
    have hjP : P j ∈ ground M P := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    obtain ⟨h3,h4⟩ := insert_subset_iff.mp h1
    by_cases e : P i ∈ F
    · refine ⟨_,ha F hf _ _ (fr.rev i j hij hj) (mem_sdiff.mp h3).2 e,?_,?_⟩
      · intro x hy
        rcases mem_insert.mp hy with rfl|h
        · exact mem_sdiff.mpr ⟨hiP,by simp [(fr.rev i j hij hj).ne']⟩
        obtain ⟨h5,h6⟩ := mem_sdiff.mp (h4 h)
        exact mem_sdiff.mpr ⟨h5,by simp [h6,show x ≠ P j from fun eq => hx (eq ▸ h)]⟩
      · intro x hy
        obtain ⟨h5,h6⟩ := mem_inter.mp (h2 hy)
        have hne : x ≠ P i := fun eq => disjoint_left.mp fr.disj hiP (eq ▸ h6)
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne,h5⟩),h6⟩
    · exact ⟨F,hf,insert_subset (mem_sdiff.mpr ⟨hiP,e⟩) h4,h2⟩
  · rintro X i j hij hj Y hi hy ⟨F,hf,h1,h2⟩
    have hiQ : Q i ∈ ground N Q := mem_image.mpr ⟨i,mem_range.mpr (hij.trans hj),rfl⟩
    obtain ⟨h3,h4⟩ := insert_subset_iff.mp h2
    by_cases e : Q i ∈ F
    · exact ⟨F,hf,h1,insert_subset (mem_inter.mpr ⟨e,hiQ⟩) h4⟩
    refine ⟨_,ha F hf _ _ (fr.inc i j hij hj) e (mem_inter.mp h3).1,?_,?_⟩
    · intro x hx
      obtain ⟨h5,h6⟩ := mem_sdiff.mp (h1 hx)
      have hne : x ≠ Q i := fun eq => disjoint_left.mp fr.disj (eq ▸ h5) hiQ
      exact mem_sdiff.mpr ⟨h5,by simp [hne,h6]⟩
    · apply insert_subset (mem_inter.mpr ⟨mem_insert_self _ _,hiQ⟩)
      intro x hx
      obtain ⟨h5,h6⟩ := mem_inter.mp (h4 hx)
      have hne : x ≠ Q j := fun eq => hy (eq ▸ hx)
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne,h5⟩),h6⟩

end CrossUniform
