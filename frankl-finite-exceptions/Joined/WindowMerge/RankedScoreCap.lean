module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Sort
public import Joined.WindowMerge.ScoreCap

@[expose] public section

open Set
open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- The clip bottom is always a valid sentinel. Every other point in
the cutoff set passes the parent and the specified rank threshold. -/
def rankedScoreCutoff (pass : ℝ → Prop) (rank : ℝ → ℕ)
    (lo hi : ℝ) (threshold : ℕ) : ℝ :=
  sSup ({lo} ∪ {z | z ∈ Icc lo hi ∧ pass z ∧ threshold ≤ rank z})

def parentClipCutoff (pass : ℝ → Prop) (lo hi : ℝ) : ℝ :=
  sSup ({lo} ∪ {z | z ∈ Icc lo hi ∧ pass z})

theorem ranked_score_cutoff_mem {P : ℝ → Prop} {rank : ℝ → ℕ} {lo hi : ℝ}
    (h : lo ≤ hi) (j : ℕ) : rankedScoreCutoff P rank lo hi j ∈ Icc lo hi := by
  let S := {lo} ∪ {z | z ∈ Icc lo hi ∧ P z ∧ j ≤ rank z}
  have htop : ∀ x ∈ S, x ≤ hi := by
    intro x hx
    rcases hx with hx | hx
    · rwa [mem_singleton_iff.mp hx]
    · exact hx.1.2
  have hl : lo ∈ S := Or.inl rfl
  exact ⟨le_csSup ⟨hi,htop⟩ hl,csSup_le ⟨lo,hl⟩ htop⟩

theorem ranked_score_cutoff_zero (P : ℝ → Prop) (rank : ℝ → ℕ) (lo hi : ℝ) :
    rankedScoreCutoff P rank lo hi 0 = parentClipCutoff P lo hi := by
  simp only [rankedScoreCutoff,parentClipCutoff,Nat.zero_le,and_true]

theorem ranked_score_cutoff_past_last (P : ℝ → Prop) (rank : ℝ → ℕ) (lo hi : ℝ)
    (m : ℕ) (h : ∀ z ∈ Icc lo hi, rank z < m) :
    rankedScoreCutoff P rank lo hi m = lo := by
  have hset : {z | z ∈ Icc lo hi ∧ P z ∧ m ≤ rank z} = ∅ := by
    ext z
    exact ⟨fun hz => (not_le_of_gt (h z hz.1) hz.2.2).elim,fun hz => hz.elim⟩
  rw [rankedScoreCutoff,hset,union_empty,csSup_singleton]

/-- At the selected rank, the private coin decides equality.
At other ranks both cutoff tests make the same decision. -/
def scoreRankTieTest (P : ℝ → Prop) (rank : ℝ → ℕ) (j : ℕ) (coin : Bool) (z : ℝ) : Prop :=
  P z ∧ (j < rank z ∨ (rank z = j ∧ coin = true))

theorem score_rank_tie_test_antitone (P : ℝ → Prop) (rank : ℝ → ℕ) (j : ℕ) (coin : Bool)
    (hP : Antitone P) (hr : Antitone rank) :
    Antitone (scoreRankTieTest P rank j coin) := by
  intro x y hxy hy
  refine ⟨hP hxy hy.1,?_⟩
  rcases hy.2 with h | ⟨h,c⟩
  · exact Or.inl (h.trans_le (hr hxy))
  · have hh : j ≤ rank x := h ▸ hr hxy
    rcases lt_or_eq_of_le hh with hlt | he
    · exact Or.inl hlt
    · exact Or.inr ⟨he.symm,c⟩

theorem score_rank_tie_cutoff (P : ℝ → Prop) (rank : ℝ → ℕ) (j : ℕ) (coin : Bool) (lo hi : ℝ) :
    parentClipCutoff (scoreRankTieTest P rank j coin) lo hi =
      rankedScoreCutoff P rank lo hi (if coin then j else j+1) := by
  unfold parentClipCutoff rankedScoreCutoff
  congr 2
  ext z
  simp only [mem_setOf_eq,scoreRankTieTest]
  cases coin <;> simp only [Bool.false_eq_true,ite_false,ite_true,true_and,false_and,and_false,or_false]
  · exact ⟨fun h => ⟨h.1,h.2.1,Nat.succ_le_iff.2 h.2.2⟩,fun h => ⟨h.1,h.2.1,Nat.succ_le_iff.1 h.2.2⟩⟩
  · exact ⟨fun h => ⟨h.1,h.2.1,(h.2.2.elim Nat.le_of_lt (fun hh => hh.1.symm.le))⟩,
      fun h => ⟨h.1,h.2.1,(lt_or_eq_of_le h.2.2).imp id (fun h => ⟨h.symm,trivial⟩)⟩⟩

/-- The mean of a rank cap on an actual path is attainable by one
common threshold and one tie probability. The coin is sampled
independently of the path and used throughout that path. -/
theorem ranked_score_cap_mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (P : Ω → ℝ → Prop) (rank : Ω → ℝ → ℕ)
    (lo hi μ : ℝ) (m : ℕ) (hm : 0 < m)
    (hw : ∑ x, w x = 1) (hr : ∀ x z, z ∈ Icc lo hi → rank x z < m)
    (hlo : lo ≤ μ) (hhi : μ ≤ ∑ x, w x*parentClipCutoff (P x) lo hi) :
    ∃ j < m, ∃ p : ℝ, p ∈ Icc 0 1 ∧
      (∑ x, w x*((1-p)*parentClipCutoff (scoreRankTieTest (P x) (rank x) j false) lo hi +
        p*parentClipCutoff (scoreRankTieTest (P x) (rank x) j true) lo hi)) = μ := by
  let M (k : ℕ) := ∑ x, w x*rankedScoreCutoff (P x) (rank x) lo hi (m-k)
  have h₀ : M 0 = lo := by
    simp only [M,Nat.sub_zero,ranked_score_cutoff_past_last (P _) (rank _) lo hi m
      (hr _),← Finset.sum_mul,hw,one_mul]
  have h₁ : M m = ∑ x, w x*parentClipCutoff (P x) lo hi := by
    simp only [M,Nat.sub_self,ranked_score_cutoff_zero]
  obtain ⟨k,hkm,p,hp₀,hp₁,hp⟩ :=
    score_cap_mean_interpolate M m hm μ (by rwa [h₀]) (by rwa [h₁])
  let j := m-(k+1)
  have hj : j+1 = m-k := by omega
  refine ⟨j,by omega,p,⟨hp₀,hp₁⟩,?_⟩
  simp only [score_rank_tie_cutoff,Bool.false_eq_true,ite_false,ite_true,hj,mul_add,
    Finset.sum_add_distrib,mul_left_comm (w _) _,← Finset.mul_sum]
  exact hp

def scoreTieTest (P : ℝ → Prop) (W : ℝ → ℝ) (threshold : ℝ) (coin : Bool) (z : ℝ) : Prop :=
  P z ∧ (threshold < W z ∨ (W z = threshold ∧ coin = true))

theorem score_tie_test_antitone (P : ℝ → Prop) (W : ℝ → ℝ) (threshold : ℝ) (coin : Bool)
    (hP : Antitone P) (hW : Antitone W) :
    Antitone (scoreTieTest P W threshold coin) := by
  intro x y hxy hy
  refine ⟨hP hxy hy.1,?_⟩
  rcases hy.2 with h | ⟨h,c⟩
  · exact Or.inl (h.trans_le (hW hxy))
  · have hh : threshold ≤ W x := h ▸ hW hxy
    rcases lt_or_eq_of_le hh with hlt | he
    · exact Or.inl hlt
    · exact Or.inr ⟨he.symm,c⟩

/-- A common real score threshold with a private coin at equality
attains the target mean for paths with values in a finite score set.
The clip itself may be a continuum. -/
theorem real_score_cap_mean {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (P : Ω → ℝ → Prop) (W : Ω → ℝ → ℝ) (scores : Finset ℝ) (hs : scores.Nonempty)
    (lo hi μ : ℝ) (hw : ∑ x, w x = 1) (hW : ∀ x z, z ∈ Icc lo hi → W x z ∈ scores)
    (hlo : lo ≤ μ) (hhi : μ ≤ ∑ x, w x*parentClipCutoff (P x) lo hi) :
    ∃ θ ∈ scores, ∃ p : ℝ, p ∈ Icc 0 1 ∧
      (∑ x, w x*((1-p)*parentClipCutoff (scoreTieTest (P x) (W x) θ false) lo hi +
        p*parentClipCutoff (scoreTieTest (P x) (W x) θ true) lo hi)) = μ := by
  classical
  let E : Fin scores.card ≃o scores := scores.orderIsoOfFin rfl
  let R (x : Ω) (z : ℝ) : ℕ :=
    if hz : W x z ∈ scores then (E.symm ⟨W x z,hz⟩).val else 0
  have hR (x : Ω) (z : ℝ) (hz : z ∈ Icc lo hi) : R x z < scores.card := by
    dsimp only [R]
    rw [dif_pos (hW x z hz)]
    exact (E.symm _).isLt
  obtain ⟨j,hj,p,hp,hmean⟩ :=
    ranked_score_cap_mean w P R lo hi μ scores.card (Finset.card_pos.2 hs) hw hR hlo hhi
  let k : Fin scores.card := ⟨j,hj⟩
  let θ := E k
  have hθ (x : Ω) (z : ℝ) (hz : z ∈ Icc lo hi) :
      ((θ:ℝ) < W x z ↔ j < R x z) ∧ ((θ:ℝ) = W x z ↔ j = R x z) := by
    dsimp only [R]
    rw [dif_pos (hW x z hz)]
    constructor
    · change E k < (⟨W x z,hW x z hz⟩ : scores) ↔ k < E.symm ⟨W x z,hW x z hz⟩
      rw [← E.symm.lt_iff_lt,E.symm_apply_apply]
    · have h := E.symm.injective.eq_iff (a := θ) (b := ⟨W x z,hW x z hz⟩)
      rw [show θ = E k from rfl,E.symm_apply_apply] at h
      exact Subtype.val_injective.eq_iff.trans (h.symm.trans Fin.val_inj.symm)
  have hC (x : Ω) (coin : Bool) :
      parentClipCutoff (scoreTieTest (P x) (W x) θ coin) lo hi =
        parentClipCutoff (scoreRankTieTest (P x) (R x) j coin) lo hi := by
    unfold parentClipCutoff
    congr 2
    ext z
    by_cases hz : z ∈ Icc lo hi
    · simp only [mem_setOf_eq,hz,true_and,scoreTieTest,scoreRankTieTest,(hθ x z hz).1,
        (eq_comm : W x z = (θ:ℝ) ↔ _),(eq_comm : R x z = j ↔ _),(hθ x z hz).2]
    · simp only [mem_setOf_eq,hz,false_and]
  refine ⟨θ,θ.2,p,hp,?_⟩
  simpa only [hC] using hmean


end
end WindowMerge
