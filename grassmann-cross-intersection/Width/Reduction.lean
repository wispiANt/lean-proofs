module

public import Width.Shadow

@[expose] public section

/-! Reduce the nonempty inequality and numerical equality to the rectangular
boundary. No geometric equality has to be descended through either operation. -/
noncomputable section
open Module Finset FT
open scoped Classical
namespace Width
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {r d : ℕ} {j : Fin r → ℕ}
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => finrank K V

def CrossUnion (F : ∀ i, Finset (Gr K V (j i))) : Prop :=
  ∀ A : ∀ i, Gr K V (j i), (∀ i, A i ∈ F i) →
    (⨆ i, (A i).val : Submodule K V) ≠ ⊤

structure HasWidth {k : ℕ} (F : Finset (Gr K V k)) (w : ℝ) : Prop where
  lo : ↑k ≤ w
  hi : w ≤ ↑(n)
  count : B q k w = F.card

omit [FiniteDimensional K V] in
lemma HasWidth.ne {k : ℕ} {F : Finset (Gr K V k)} {w : ℝ} (h : HasWidth F w) :
    F.Nonempty := by
  have hp := pos (by linarith [card_ge_two K] : 1 < q) h.lo
  rw [h.count] at hp
  exact card_pos.mp (by exact_mod_cast hp)

lemma exists_width {k : ℕ} {F : Finset (Gr K V k)} (hk : 0 < k) (hf : F.Nonempty) :
    ∃ w, HasWidth F w := by
  obtain ⟨w,a,b,c⟩ := width_exists hk hf
  exact ⟨w,a,b,c⟩

def Rect (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (r d : ℕ) : Prop :=
  ∀ (F : Fin r → Finset (Gr K V d)) (w : Fin r → ℝ),
    CrossUnion (j := fun _ => d) F → (∀ i, HasWidth (F i) (w i)) →
    (r:ℝ)*(↑(finrank K V)-1) ≤ ∑ i, w i → ∀ i, w i = ↑(finrank K V)-1

def Boundary (K : Type) [Field K] [Fintype K] (r d : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    finrank K V = r*d → Rect K V r d

def dropLine : LineMap K (V × K) V where
  f := LinearMap.fst K V K
  onto := fun x => ⟨(x,0),rfl⟩
  line := by
    have h := (LinearMap.fst K V K).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective (LinearMap.fst K V K)
      from fun x => ⟨(x,0),rfl⟩),finrank_top,finrank_prod,finrank_self] at h
    omega

def expand (F : Finset (Gr K V d)) : Finset (Gr K (V × K) d) :=
  univ.filter fun D => ∃ A ∈ F, D.val ≤ A.val.comap dropLine.f

lemma expand_size (hd : 0 < d) {F : Finset (Gr K V d)} {w : ℝ} (h : HasWidth F w) :
    B q d (w+1) ≤ (expand F).card := by
  cases d with
  | zero => omega
  | succ d =>
    have hq : 1 < q := by linarith [card_ge_two K]
    have hs : down d F ⊆ dropLine.link (expand F) := by
      intro D hD
      obtain ⟨A,ha,hl⟩ := (mem_filter.mp hD).2
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,A,ha,Submodule.comap_mono hl⟩⟩
    rw [pascal hq,h.count]
    refine (add_le_add le_rfl ((lower_one F w h.lo h.count).trans
      (Nat.cast_le.mpr (card_le_card hs)))).trans (dropLine.lower F (expand F) ?_)
    intro A ha D hD
    exact mem_filter.mpr ⟨mem_univ _,A,ha,(mem_filter.mp (mem_filter.mp hD).1).2⟩

lemma expand_cross {F : Fin r → Finset (Gr K V d)}
    (hc : CrossUnion (j := fun _ => d) F) :
    CrossUnion (j := fun _ => d) (fun i => expand (F i)) := by
  intro D hD he
  choose A ha hl using fun i => (mem_filter.mp (hD i)).2
  apply hc A ha
  let p : LineMap K (V × K) V := dropLine
  have h : (⨆ i, (D i).val) ≤ (⨆ i, (A i).val).comap p.f :=
    iSup_le fun i => (hl i).trans (Submodule.comap_mono (le_iSup (fun j => (A j).val) i))
  rw [he] at h
  rw [← Submodule.map_comap_eq_of_surjective p.onto (⨆ i, (A i).val),
    top_unique h,Submodule.map_top,LinearMap.range_eq_top.mpr p.onto]

lemma tight {w u : Fin r → ℝ} {t : ℝ} (h : ∀ i, w i ≤ u i)
    (hu : ∀ i, u i = t) (hs : ↑r*t ≤ ∑ i, w i) : ∀ i, w i = t := by
  intro i
  refine le_antisymm ((h i).trans_eq (hu i)) (le_of_not_gt fun hi => ?_)
  have ht := sum_lt_sum (s := univ) (fun j _ => (h j).trans_eq (hu j))
    ⟨i,mem_univ _,hi⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ht.not_ge hs

lemma rectangle (hd : 0 < d) (hn : n ≤ r*d) (base : Boundary K r d) :
    Rect K V r d := by
  generalize he : r*d - n = l
  induction l generalizing V with
  | zero => exact base V (by omega)
  | succ l ih =>
    intro F w hc hw hs
    have hn' : finrank K (V × K) = finrank K V + 1 := by rw [finrank_prod,finrank_self]
    have hq : 1 < q := by linarith [card_ge_two K]
    have hne (i) : (expand (F i)).Nonempty := by
      have hh := (pos hq (show ↑d ≤ w i + 1 by linarith [(hw i).lo])).trans_le
        (expand_size hd (hw i))
      exact card_pos.mp (by exact_mod_cast hh)
    choose u hu using fun i => exists_width hd (hne i)
    have hl (i) : w i + 1 ≤ u i := reflect hq hd (hu i).lo
      ((expand_size hd (hw i)).trans_eq (hu i).count.symm)
    have ht : ↑r*(↑(finrank K (V × K))-1 : ℝ) ≤ ∑ i, u i := by
      refine le_trans ?_ (sum_le_sum fun i _ => hl i)
      rw [hn',Nat.cast_succ,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith
    have heq := ih (V := V × K) (by omega) (by omega) _ u (expand_cross hc) hu ht
    rw [hn',Nat.cast_succ] at heq
    exact tight (u := fun _ => ↑(finrank K V)-1) (fun i => by linarith [hl i,heq i]) (fun _ => rfl) hs

lemma mixed_tight (hd : 0 < d) (hn : n ≤ r*d) (hj : ∀ i, d ≤ j i)
    (base : Boundary K r d) (F : ∀ i, Finset (Gr K V (j i))) (w : Fin r → ℝ)
    (hc : CrossUnion F) (hw : ∀ i, HasWidth (F i) (w i))
    (hs : ↑r*(↑(n)-1 : ℝ) ≤ ∑ i, w i) : ∀ i, w i = ↑(n)-1 := by
  let S := fun i => down d (F i)
  choose u hu using fun i => exists_width hd (down_ne (hj i) (hw i).ne)
  have hl (i) : w i ≤ u i := reflect (by linarith [card_ge_two K] : 1 < q) hd (hu i).lo
    ((lower hd (hj i) _ _ (hw i).lo (hw i).count).trans_eq (hu i).count.symm)
  have hx : CrossUnion (j := fun _ => d) S := by
    intro D hD he
    choose A ha hle using fun i => (mem_filter.mp (hD i)).2
    exact hc A ha (top_unique (he ▸ iSup_mono hle))
  exact tight hl (rectangle hd hn base S u hx hu
    (hs.trans (sum_le_sum fun i _ => hl i))) hs

end Width
