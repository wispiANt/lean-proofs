module

public import Joined.TriplePartitionLaw
public import Joined.TriplePartitionRestrict
public import Joined.TripleRestrictLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_clip_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A E : Finset α) (B F : Finset β)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (n₁ n₂ : ℕ) (η P : ℝ)
    (ha : TripleMargins (Fintype.card α) n₁ A.card E.card (l+l) (h+h) η P)
    (hb : TripleMargins (Fintype.card β) n₂ B.card F.card (-(h+h)) (-(l+l)) η P)
    (hac : Disjoint A E) (hbd : Disjoint B F)
    (j k : ℤ → Finset α → Finset β → Bool) (hj : TrialRankTest (l+l) (h+h) A B j)
    (hk : TrialRankTest l h E F k) (hk' : TrialRankTest (l+l) (h+h) E F (tripleExtend l h k)) :
    let T := triplePartitionTest A E B F (l+l) (h+h) j (tripleExtend l h k)
    TrialRankTest (l+l+l) (h+h+h) (A ∪ E) (B ∪ F) T ∧
    ∀ ψ : ℤ → ℝ, trialCutoffAverage (A ∪ E) (B ∪ F) ((l+l)+(l+l)) ((h+h)+(h+h)) T ψ =
      trialCutoffAverage (A ∪ E) (B ∪ F) (l+l+l) (h+h+h) T ψ := by
  intro T
  have hl' := add_nonpos hl hl
  have hh' := add_nonneg hh hh
  obtain ⟨ht,hfit,_⟩ := triple_partition_law A E B F _ _ hl' hh' n₁ n₂ η P ha hb hac hbd j _ hj hk'
  obtain ⟨hA,hE,_⟩ := (triple_margin_reads A E B F _ _ hl' hh' n₁ n₂ η P ha hb).2 0
    (mem_Icc.mpr ⟨add_nonpos hl' hl',add_nonneg hh' hh'⟩)
  unfold TrialReadFits at hA hE
  have hiff := triple_partition_restrict A E B F l h hl hh hA.1 (by omega) j k hj hk
  apply triple_restrict_law _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hfit T ht
  · intro R S hR hS
    rw [card_union_of_disjoint hac,Nat.cast_add] at hR
    rw [card_union_of_disjoint hbd,Nat.cast_add] at hS
    obtain ⟨X,Y,hxy,he,_,_,hx,hy⟩ := triple_outside_split R ∅ ∅ (by simp) (by simp)
      (A.card+(l+l)) (E.card+l) (by simp; omega) (by simp; omega) (by omega)
    obtain ⟨U,V,huv,he',_,_,hu,hv⟩ := triple_outside_split S ∅ ∅ (by simp) (by simp)
      (B.card-(l+l)) (F.card-l) (by simp; omega) (by simp; omega) (by omega)
    exact (hiff _ le_rfl R S).mpr ⟨l+l,left_mem_Icc.mpr (hl'.trans hh'),l,left_mem_Icc.mpr
      (hl.trans hh),rfl,X,Y,U,V,hxy,huv,he,he',hx,hy,hu,hv,hj.1 X U hx hu,hk.1 Y V hy hv⟩
  · intro i hi X U
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨r,hr,s,hs,hz,_⟩ := (hiff i (by omega) X U).mp he
    rw [mem_Icc] at hr hs
    omega

end Window.Pairs
