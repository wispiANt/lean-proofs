module

public import Joined.Local.PairChoice

@[expose] public section

open Finset Window WindowTree WindowRanks WindowLong WindowMean Window.Pairs
open scoped BigOperators Pointwise

namespace WindowLocal

theorem join_strictMono {m N n : ℕ} {σ : Fin m → Fin n} {τ : Fin N → Fin n} (hσ : StrictMono σ)
    (hτ : StrictMono τ) (h : ∀ x y, σ x < τ y) : StrictMono (freeJoin σ τ) := by
  intro x y hxy
  unfold freeJoin
  induction x using Fin.addCases with
  | left x => induction y using Fin.addCases with
    | left y =>
      rw [Fin.addCases_left, Fin.addCases_left]
      exact hσ (show x.val < y.val from hxy)
    | right y => rw [Fin.addCases_left, Fin.addCases_right]; exact h x y
  | right x => induction y using Fin.addCases with
    | left y =>
      exfalso
      have h1 : m + x.val < y.val := hxy
      have := y.isLt
      omega
    | right y =>
      rw [Fin.addCases_right, Fin.addCases_right]
      refine hτ ?_
      have h1 : m + x.val < m + y.val := hxy
      exact Fin.lt_def.mpr (by omega)

theorem prefix_size {n : ℕ} (e : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (orderedPrefix e k).card = k := by
  have h : orderedPrefix e k = (univ.filter fun x : Fin n => x.val < k).map e.toEmbedding := by
    ext x; simp [orderedPrefix, mem_map_equiv]
  rw [h, card_map, Fin.card_filter_val_lt, min_eq_right hk]

theorem prefix_sub {n : ℕ} (e : Equiv.Perm (Fin n)) {k l : ℕ} (hk : k ≤ l) :
    orderedPrefix e k ⊆ orderedPrefix e l := fun x hx =>
  mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans_le hk⟩

theorem fullRow_shift {m N n : ℕ} {σ : Fin m → Fin n} {τ : Fin N → Fin n}
    (hinj : Function.Injective (freeJoin σ τ)) {F : Row n} (hF : ∀ x, freeJoin σ τ x ∉ F)
    (X : Row (m + N)) (x y : Fin (m + N)) :
    fullRow σ τ F (rightShift X x y) =
      rightShift (fullRow σ τ F X) (freeJoin σ τ x) (freeJoin σ τ y) := by
  unfold fullRow rightShift
  rw [image_insert, image_erase hinj, insert_union, erase_union_distrib,
    erase_eq_of_notMem (hF x)]

/-- Validity of the tests of one row. -/
theorem rowTests_valid {r m N K g n M L : ℕ} {σ : Fin m ↪ Fin n} {τ : Fin N ↪ Fin n} {F : Row n}
    {E : Family n} (hmono : StrictMono (freeJoin σ τ)) (hF : ∀ x, freeJoin σ τ x ∉ F)
    (hE : Shifted E) (hrank : ∀ (A : Row m) (B : Row N), TrialRankTest (-(M:ℤ)) L A B
      (nodeTrial σ τ F M E)) (h1 : M ≤ K) (h2 : K + M ≤ m) (h3 : M ≤ g) (h4 : g + M ≤ N)
    (h5 : L ≤ M) : (rowTests r K g σ τ F E M L).Valid := by
  have hinj := hmono.injective
  refine ⟨fun _ => zero_le_one, by change (∑ _ : Fin 1, (1:ℝ)) = 1; simp, fun _ => ?_⟩
  have hg := freeSpl_g r m N K g
  have hN := freeSpl_N r m N K g
  have ht (j X) : (rowTests r K g σ τ F E M L).test (0 : Fin 1) j X = true ↔
      (j = -(M:ℤ) ∨ (j ≤ L ∧ fullRow σ τ F X ∈ E)) := @decide_eq_true_iff _ (Classical.propDecidable _)
  have hle (p q : Prop) [Decidable p] [Decidable q] (h : p → q) :
      (if p then (1:ℝ) else 0) ≤ if q then 1 else 0 := by
    by_cases hp : p
    · rw [ite_eq_left hp, ite_eq_left (h hp)]
    · rw [ite_eq_right hp]; split_ifs <;> norm_num
  refine ⟨freeSpl_le _ _ _ _ _, Nat.le_add_right K g, h1, h2, by rw [hg]; exact h3,
    by rw [hg, hN]; exact h4, by omega, by exact_mod_cast h5, fun j => ⟨fun X _ => ?_, ?_⟩,
    fun X => ite_eq_left ((ht _ _).mpr (Or.inl rfl)), fun j hj X => ?_, fun c j hj hj' => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · intro X _ x hx y hy hxy
    refine hle _ _ fun h => (ht _ _).mpr (((ht _ _).mp h).imp id fun h => ⟨h.1, ?_⟩)
    have h6 := fullRow_shift hinj hF X x y
    refine Eq.subst (motive := fun Z => Z ∈ E) h6.symm (hE _ _ _ h.2 ?_ ?_ (hmono hxy))
    · exact mem_union_left _ (mem_image_of_mem _ hx)
    · intro h7
      rcases mem_union.mp h7 with h7 | h7
      · obtain ⟨w, hw, e⟩ := mem_image.mp h7
        exact hy (hinj e ▸ hw)
      · exact hF y h7
  · refine ite_eq_right fun h => ?_
    rcases (ht _ _).mp h with h | h <;> omega
  · refine hle _ _ fun h => ?_
    rcases hj.eq_or_lt with rfl | hj0
    · exact (ht _ _).mpr (Or.inl rfl)
    have hjL : j + 1 ≤ L := by rcases (ht _ _).mp h with h | h <;> omega
    let A : Row m := orderedPrefix c.inside K
    let e : Fin (freeSpl r m N K g).N ≃ Fin N := finCongr hN
    let B : Row N := (orderedPrefix c.outside g).map e.toEmbedding
    have row (i : ℤ) (hi : i ≤ L) : (rowTests r K g σ τ F E M L).test (0 : Fin 1) i (c.row i) =
        nodeTrial σ τ F M E i (orderedPrefix c.inside ((K:ℤ) + i).toNat)
          ((orderedPrefix c.outside ((g:ℤ) - i).toNat).map e.toEmbedding) := by
      have h8 := chain_row_as_rank_pair (freeSpl_le r m N K g) (c.inside, c.outside) i
      have h9 : ((freeSpl r m N K g).g : ℤ) = g := by exact_mod_cast hg
      rw [h9] at h8
      refine Eq.trans ?_ (rowTest_pair σ τ F E hi _ _).symm
      exact congrArg (rowTest σ τ F E M L i) h8
    have hcin (i : ℤ) (h0 : -(M:ℤ) ≤ i) (h6 : i ≤ M) :
        ((orderedPrefix c.inside ((K:ℤ) + i).toNat).card : ℤ) = A.card + i := by
      have q1 := prefix_size c.inside (k := ((K:ℤ) + i).toNat) (by change _ ≤ m; omega)
      have q2 : A.card = K := prefix_size c.inside (by change _ ≤ m; omega)
      rw [q2]; refine (congrArg Nat.cast q1).trans ?_; omega
    have hcout (i : ℤ) (h0 : -(M:ℤ) ≤ i) (h6 : i ≤ M) :
        (((orderedPrefix c.outside ((g:ℤ) - i).toNat).map e.toEmbedding).card : ℤ) = B.card - i := by
      have q1 := prefix_size c.outside (k := ((g:ℤ) - i).toNat) (by omega)
      have q2 : B.card = g := by rw [card_map]; exact prefix_size c.outside (by omega)
      rw [q2, card_map, q1]; omega
    have h' := (row _ hjL).symm.trans h
    refine (row j (by omega)).trans ?_
    exact (hrank A B).2 j (mem_Icc.mpr ⟨hj, by omega⟩) (j+1) (mem_Icc.mpr ⟨by omega, hjL⟩) (by omega)
      _ _ _ _ (prefix_sub _ (by omega)) (map_subset_map.mpr (prefix_sub _ (by omega)))
      (hcin _ (by omega) (by omega)) (hcin _ (by omega) (by omega)) (hcout _ (by omega) (by omega))
      (hcout _ (by omega) (by omega)) h'

variable {a : Parameters} {b : Split a} {D : Design b} {X : Parts b} {B : Family a.n}
  {p : PrecisionScore a.n} {k : Constants}

/-- **The tests of each row of a leaf are valid**, as `WideStop` asks. -/
theorem leafTests_valid {t : Tree D X B p k} (ht : t.Good) {C : ℝ} (hX : ScoreFacts b B p C)
    {i : RowVertex} (hi : i ∈ t.leaves) {j : ℕ} (hj : j ∈ i.1) (x : D.Outcome) :
    (leafTests t x (t.recipients {j}).card j).Valid := by
  classical
  obtain ⟨hz, hpool, hsplit⟩ := ht.pools i hi
  obtain ⟨hin, hout, hdis, -⟩ := hpool x
  have hsub : t.slots {j} x ⊆ t.slots i.1 x := by
    have := (hsplit i.1 Subset.rfl {j} (i.1 \ {j}) disjoint_sdiff_self_right
      (union_sdiff_of_subset (singleton_subset_iff.mpr hj)) x).1
    rw [this]; exact subset_union_left
  have hout' : Disjoint (univ.map (t.τ x.2) ∪ t.slots {j} x) (initialSegment a.n b.m) :=
    hout.mono_left (union_subset_union_right hsub)
  have hdis' := hdis.mono_right hsub
  have hσI (y) : t.σ x.1 y ∈ initialSegment a.n b.m := hin (mem_map_of_mem _ (mem_univ y))
  have hτI (y) : t.τ x.2 y ∉ initialSegment a.n b.m := fun h =>
    disjoint_left.mp hout' (mem_union_left _ (mem_map_of_mem _ (mem_univ y))) h
  obtain ⟨s1, s2, s3, s4, s5, s6, -⟩ := ht.scales
  have hzj : 4 * (t.recipients {j}).card ≤ b.g := (hz j hj).1
  have hM : lowClip b ≤ 10*k.Q*lowClip b := by omega
  have q1 : 16 * b.K ≤ D.Aᶜ.card := (Nat.mul_le_mul_right _ s1).trans s5
  have q2 : 16 * b.g ≤ a.r * b.g := Nat.mul_le_mul_right _ s1
  refine rowTests_valid (join_strictMono (ht.mono_σ _) (ht.mono_τ _)
    fun y y' => hX.score.1 _ (hσI y) _ (hτI y')) (fun y => ?_)
    (modified_rows_shifted _ _ _ _ _ _ _ _ hX.score hX.shifted)
    (fun A B => node_trial_test _ _ _ _ hin hout' (hdis'.mono_left subset_union_right) _ _ _ _ _ _ _ _ _
      hX.score hX.shifted A B) (by omega) (by omega) (by omega) (by omega) hM
  intro h
  refine disjoint_left.mp hdis' ?_ h
  unfold freeJoin
  induction y using Fin.addCases with
  | left y => rw [Fin.addCases_left]; exact mem_union_left _ (mem_map_of_mem _ (mem_univ y))
  | right y => rw [Fin.addCases_right]; exact mem_union_right _ (mem_map_of_mem _ (mem_univ y))

end WindowLocal
