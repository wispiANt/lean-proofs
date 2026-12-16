module

public import Duchi.Short
public import Duchi.NegativeFour
public import Duchi.Long

@[expose] public section

/-! Main finite results for Duchi’s comparison. The test list l has distinct
labels, and the operators indexed by those labels may coincide. -/

noncomputable section
namespace Duchi
open Equiv
variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def W (m : ℕ) (f : List (Fin n) → ℝ) := iid m f / (n:ℝ)^m
def D (l : List (Fin n)) (f : List (Fin n) → ℝ) :=
  shuffle l f / Fintype.card (Perm (Fin n))

lemma means (hn : 0 < n) (l : List (Fin n)) (f : List (Fin n) → ℝ) :
    comparison l f ↔ D l f ≤ W l.length f := by
  have cp : (0:ℝ) < Fintype.card (Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  unfold comparison D W
  rw [Fintype.card_fin,div_le_div_iff₀ cp (by positivity),mul_comm (shuffle _ _),mul_comm (iid _ _)]

theorem psd_short (A : Fin n → Op E) (P : ∀ i, PSD (A i))
    (l : List (Fin n)) (hl : l.Nodup) (hm : l.length ≤ 3) (hn : 0 < n) :
    D l (score A) ≤ W l.length (score A) := by
  rw [← means hn]
  match l with
  | [] => simp [comparison,iid,shuffle]
  | [a] => exact one_draw A a
  | [a,b] => exact two_draws A a b P (by simpa using hl)
  | [a,b,c] =>
    simp at hl
    exact three_draws A a b c P hl.1.1 hl.1.2 hl.2
  | _::_::_::_::_ => simp at hm; omega

def positive (m n : ℕ) := m ≤ 3 ∨ (m = 4 ∧ n ≤ 7)

theorem proj_positive (A : Fin n → Op E) (P : ∀ i, Proj (A i))
    (l : List (Fin n)) (hl : l.Nodup) (hm : positive l.length n) (hn : 0 < n) :
    D l (score A) ≤ W l.length (score A) := by
  rcases hm with h|⟨h,u⟩
  · exact psd_short A (fun i => (P i).psd) l hl h hn
  rw [← means hn]
  have v := hl.length_le_card
  rw [Fintype.card_fin,h] at v
  match l with
  | [a,b,c,d] =>
    simp at hl
    exact four_to_seven A a b c d P hl.1.1 hl.1.2.1 hl.1.2.2 hl.2.1.1 hl.2.1.2 hl.2.2 (by simpa using v) (by simpa using u)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h

theorem proj_negative (hm : m ≤ n) (h : ¬ positive m n) :
    ∃ (A : Fin n → Op (Space (Fin n))) (l : List (Fin n)),
      l.Nodup ∧ l.length = m ∧ (∀ i, Proj (A i)) ∧ equalRank A ∧ W m (score A) < D l (score A) := by
  unfold positive at h
  have hn : 0 < n := by omega
  by_cases e : m = 4
  · subst m
    obtain ⟨p,q,r⟩ := negativeP (by omega : 8 ≤ n)
    rw [means hn] at r
    exact ⟨_,first hm,first_ne hm,rfl,p,q,lt_of_not_ge r⟩
  obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  obtain ⟨δ,p,q,r⟩ := long_negative (by omega : 4 ≤ k) hm
  rw [means hn,show (path hm).length = k+1 by simp [path]] at r
  exact ⟨_,path hm,List.nodup_ofFn.mpr (Fin.castLE_injective hm),List.length_ofFn,p,q,
    lt_of_not_ge r⟩

theorem projection_classification (hn : 0 < n) (hm : m ≤ n) :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (A : Fin n → Op V) (l : List (Fin n)), l.Nodup → l.length = m →
      (∀ i, Proj (A i)) → D l (score A) ≤ W m (score A)) ↔ positive m n := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨A,l,d,e,p,_,r⟩ := proj_negative hm hp
    exact r.not_ge (h _ A l d e p)
  · intro good E _ _ _ A l d e p
    subst m
    exact proj_positive A p l d good hn

lemma weighted_contraction (i : Fin n) : ‖family n linesW weightsW i‖ ≤ 1 := by
  have h : score (family n linesW weightsW) [i] ≤ 1 := by
    apply blockUpper (linesW ∘ slot) (pad weightsW) (fun _ => checkW.unit _) checkW.wp
    intro σ
    change pad weightsW (σ i) ≤ 1
    unfold pad
    split
    · exact (checkW.wt _).2
    · norm_num
  simpa [score] using h

theorem psd_negative (hm : m ≤ n) (h : 5 ≤ m ∨ m = 4 ∧ 5 ≤ n) :
    ∃ (A : Fin n → Op (Space (Fin n))) (l : List (Fin n)),
      l.Nodup ∧ l.length = m ∧ (∀ i, PSD (A i) ∧ ‖A i‖ ≤ 1) ∧ W m (score A) < D l (score A) := by
  rcases h with h|⟨rfl,h⟩
  · obtain ⟨A,l,d,e,p,_,r⟩ := proj_negative hm (by unfold positive; omega)
    exact ⟨A,l,d,e,fun i => ⟨(p i).psd, (p i).contract⟩,r⟩
  · obtain ⟨p,r⟩ := negativeW h
    rw [means (by omega)] at r
    exact ⟨_,first hm,first_ne hm,rfl,fun i => ⟨p i,weighted_contraction i⟩,lt_of_not_ge r⟩

end Duchi
