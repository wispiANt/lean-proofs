module
public import Multipartite.Inner
@[expose] public section
namespace Gap.Inner
open Finset
open scoped Classical
variable {X B : Type}

/-- If a bucket has room for L forbidden lines, add at most L repair points
whose individual weights leave at least L choices. -/
theorem repair_bucket {T L : ℕ} (w : X → ℕ) (Y R : Finset X)
    (robust : ∀ J ⊆ Y, J.Nonempty → ∃ x ∈ J, w x + J.card + L ≤ T)
    (size : R.card ≤ L) (light : ∀ x ∈ R, w x + L ≤ T)
    (J : Finset X) (hj : J ⊆ Y ∪ R) (hn : J.Nonempty) :
    ∃ x ∈ J, w x + J.card ≤ T := by
  rcases (J ∩ Y).eq_empty_or_nonempty with he | he
  · have hs : J ⊆ R := by
      intro x hx
      rcases mem_union.mp (hj hx) with hy | hr
      · exact (notMem_empty x (he ▸ mem_inter.mpr ⟨hx,hy⟩)).elim
      · exact hr
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,(Nat.add_le_add_left ((card_le_card hs).trans size) _).trans (light x (hs hx))⟩
  · obtain ⟨x,hx,hw⟩ := robust _ inter_subset_right he
    have hs : J ⊆ (J ∩ Y) ∪ R := by
      intro y hy
      exact mem_union.mpr ((mem_union.mp (hj hy)).imp_left fun h => mem_inter.mpr ⟨hy,h⟩)
    have := (card_le_card hs).trans (card_union_le _ _)
    exact ⟨x,(mem_inter.mp hx).1,by omega⟩

theorem repair {T L : ℕ} (w : X → ℕ) (b : X → B) (Y R : Finset X)
    (robust : ∀ i, ∀ J ⊆ Y.filter (fun x => b x = i), J.Nonempty →
      ∃ x ∈ J, w x + J.card + L ≤ T)
    (size : ∀ i, (R.filter (fun x => b x = i)).card ≤ L)
    (light : ∀ x ∈ R, w x + L ≤ T) :
    ∀ i, ∀ J ⊆ (Y ∪ R).filter (fun x => b x = i), J.Nonempty →
      ∃ x ∈ J, w x + J.card ≤ T := by
  intro i
  rw [filter_union]
  exact repair_bucket w _ _ (robust i) (size i) fun x hx => light x (mem_filter.mp hx).1

/-- Take exactly one point from each occupied bucket. -/
theorem representatives (b : X → B) (S : Finset X) :
    ∃ R ⊆ S, (∀ x ∈ S, ∃ y ∈ R, b y = b x) ∧
      ∀ i, (R.filter (fun x => b x = i)).card ≤ 1 := by
  let C := S.image b
  have h (i : ↥C) := mem_image.mp i.property
  choose f hf hg using h
  refine ⟨C.attach.image f, ?_, ?_, ?_⟩
  · exact image_subset_iff.mpr fun i _ => hf i
  · intro x hx
    let i : ↥C := ⟨b x,mem_image_of_mem _ hx⟩
    exact ⟨f i,mem_image_of_mem _ (mem_attach _ i),hg i⟩
  · intro i
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (Subtype.ext ((hg u).symm.trans (ex.trans (ey.symm.trans (hg v)))))

variable {O D : Type}

noncomputable def trim (b : X → B) (S : Finset X) (H : Finset B) :=
  S.filter fun x => b x ∉ H

theorem mem_trim {b : X → B} {S : Finset X} {H : Finset B} {x : X} :
    x ∈ trim b S H ↔ x ∈ S ∧ b x ∉ H := mem_filter

/-- Repair all exceptional words, allowing any deletion of at most d buckets. -/
theorem repairs {L d : ℕ} (b : X → B) (W : O → Finset X) (M : Finset X)
    (E : Finset O) (small : E.card ≤ L)
    (spread : ∀ o ∈ E, ∀ H : Finset B, H.card ≤ d → (trim b (W o) H \ M).Nonempty) :
    ∃ R : Finset X, Disjoint R M ∧ (∀ i, (R.filter (fun x => b x = i)).card ≤ L) ∧
      ∀ o ∈ E, ∀ H : Finset B, H.card ≤ d → (trim b (W o) H ∩ R).Nonempty := by
  choose f hf hg hh using fun o => representatives b (W o \ M)
  refine ⟨E.biUnion f, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨o,_,ho⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp (hf o ho)).2
  · intro i
    rw [filter_biUnion]
    exact (card_biUnion_le_card_mul _ _ 1 (fun o _ => hh o i)).trans (by simpa)
  · intro o ho H hH
    obtain ⟨x,hx⟩ := spread o ho H hH
    obtain ⟨hx,hxm⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hxb⟩ := mem_trim.mp hx
    obtain ⟨y,hy,ey⟩ := hg o x (mem_sdiff.mpr ⟨hx,hxm⟩)
    exact ⟨y,mem_inter.mpr ⟨mem_trim.mpr ⟨(mem_sdiff.mp (hf o hy)).1,by rwa [ey]⟩,
      mem_biUnion.mpr ⟨o,ho,hy⟩⟩⟩

theorem light_test [Fintype D] [Nonempty D] {h : ℕ} (Y : D → Finset X)
    (hd : Pairwise (fun i j => Disjoint (Y i) (Y j)))
    (M : Finset X) (hm : M.card ≤ Fintype.card D * h) : ∃ i, (Y i ∩ M).card ≤ h := by
  by_contra! hh
  have hp : (↑(univ : Finset D) : Set D).PairwiseDisjoint fun i => Y i ∩ M :=
    fun _ _ _ _ e => (hd e).mono inter_subset_left inter_subset_left
  have ht : (univ.biUnion (fun i => Y i ∩ M)) ⊆ M := by
    intro x hx
    obtain ⟨_,_,hy⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hy).2
  have lt : Fintype.card D * h < (univ.biUnion (fun i => Y i ∩ M)).card := by
    rw [card_biUnion hp]
    calc
      _ = ∑ _ : D, h := by simp
      _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hh i
  exact lt.not_ge ((card_le_card ht).trans hm)

def Robust (w : X → ℕ) (b : X → B) (Y : Finset X) (T L : ℕ) :=
  ∀ i, ∀ J ⊆ Y.filter (fun x => b x = i), J.Nonempty →
      ∃ x ∈ J, w x + J.card + L ≤ T

def Capacity (b : X → B) (Y : Finset X) (t : ℕ) :=
  ∀ i, (Y.filter (fun x => b x = i)).card ≤ t

theorem special [Fintype O] {T L d t c h : ℕ}
    (b : X → B) (W : O → Finset X) (Y M : Finset X) (w : X → ℕ)
    (light : ∀ x ∉ M, w x + L ≤ T)
    (loss : (Y ∩ M).card ≤ h)
    (sparse : ∀ H ⊆ Y, H.card ≤ h →
      (univ.filter (fun o => c ≤ (W o ∩ H).card)).card ≤ L)
    (spread : ∀ o, ∀ H : Finset B, H.card ≤ d → (trim b (W o) H \ M).Nonempty)
    (H : Finset B) (cap : Capacity b (trim b Y H) t)
    (robust : Robust w b (trim b Y H \ M) T L)
    (meetings : ∀ o, ∀ J : Finset B, J.card ≤ d →
      c ≤ (trim b (W o) J ∩ trim b Y H).card) :
    ∃ Z, Capacity b Z (t + L) ∧ Robust w b Z T 0 ∧
      ∀ o, ∀ J : Finset B, J.card ≤ d → (trim b (W o) J ∩ Z).Nonempty := by
  let E := univ.filter (fun o => c ≤ (W o ∩ (Y ∩ M)).card)
  obtain ⟨R,hr,hs,ht⟩ := repairs b W M E (sparse _ inter_subset_left loss) (fun o _ => spread o)
  let Y' := trim b Y H \ M
  refine ⟨Y' ∪ R, ?_, repair w b Y' R robust hs (fun x hx => light x (disjoint_left.mp hr hx)), ?_⟩
  · intro i
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card (filter_subset_filter _ sdiff_subset)).trans (cap i)) (hs i))
  · intro o J hj
    by_cases he : o ∈ E
    · obtain ⟨x,hx⟩ := ht o he J hj
      exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_union_right _ (mem_inter.mp hx).2⟩⟩
    by_contra hn
    apply he
    refine mem_filter.mpr ⟨mem_univ _,(meetings o J hj).trans (card_le_card ?_)⟩
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨(mem_trim.mp hx).1,mem_inter.mpr ⟨(mem_trim.mp hy).1,?_⟩⟩
    by_contra hm
    exact hn ⟨x,mem_inter.mpr ⟨hx,mem_union_left _ (mem_sdiff.mpr ⟨hy,hm⟩)⟩⟩

variable {I A : Type}

/-- Ordinary variants and the full special part. -/
def Eligible (p : O → I) (W : O → Finset X) (b : X → B)
    (t L d : ℕ) (z : Option I × Finset X) : Prop :=
  match z.1 with
  | some i => ∃ o H, p o = i ∧ H.card ≤ d ∧ z.2 = trim b (W o) H ∧ Capacity b z.2 t
  | none => Capacity b z.2 (t+L) ∧
      ∀ o, ∀ J : Finset B, J.card ≤ d → (trim b (W o) J ∩ z.2).Nonempty

abbrev Variant (p : O → I) (W : O → Finset X) (b : X → B) (t L d : ℕ) :=
  {z : Option I × Finset X // Eligible p W b t L d z}

/-- Houses exactly the simultaneous numerical conclusion needed from rounding. -/
def Rounded [Fintype X] (W : O → Finset X) (Y : D → Finset X) (b : X → B)
    (T n t L d m : ℕ) :=
  ∀ (w : X → ℕ) (U : Finset X), (∑ x, w x) + T * U.card < n →
    ∃ M : Finset X, U ⊆ M ∧ M.card ≤ m ∧ (∀ x ∉ M, w x + L ≤ T) ∧
      (∀ o, ∃ H : Finset B, H.card ≤ d ∧ Capacity b (trim b (W o) H) t ∧
        Robust w b (trim b (W o) H \ M) T 0) ∧
      (∀ y, ∃ H : Finset B, H.card ≤ d ∧ Capacity b (trim b (Y y) H) t ∧
        Robust w b (trim b (Y y) H \ M) T L)

variable [Fintype X] [Fintype O] [Fintype D] [Nonempty D]

theorem escape_of_rounded {T n t L d m h c : ℕ}
    (p : O → I) (W : O → Finset X) (Y : D → Finset X) (b : X → B)
    (avg : m ≤ Fintype.card D * h)
    (disj : Pairwise (fun i j => Disjoint (Y i) (Y j)))
    (sparse : ∀ y, ∀ H ⊆ Y y, H.card ≤ h →
      (univ.filter (fun o => c ≤ (W o ∩ H).card)).card ≤ L)
    (spread : ∀ M : Finset X, M.card ≤ m → (∀ o, (W o ∩ M).Nonempty) →
      ∀ o, ∀ H : Finset B, H.card ≤ d → (trim b (W o) H \ M).Nonempty)
    (meetings : ∀ y, ∀ H : Finset B, H.card ≤ d → ∀ o, ∀ J : Finset B, J.card ≤ d →
      c ≤ (trim b (W o) J ∩ trim b (Y y) H).card)
    (rounding : Rounded W Y b T n t L d m) :
    Escape (fun z : Variant p W b t L d => z.val.1) (fun z => z.val.2) b T n := by
  intro w U hw
  obtain ⟨M,hU,hm,light,ord,test⟩ := rounding w U hw
  by_cases hit : ∀ o, (W o ∩ M).Nonempty
  · obtain ⟨y,hy⟩ := light_test Y disj M (hm.trans avg)
    obtain ⟨H,hH,cap,rob⟩ := test y
    obtain ⟨Z,hz,hrob,hmeet⟩ := special b W (Y y) M w light hy (sparse y)
      (spread M hm hit) H cap rob (meetings y H hH)
    exact ⟨⟨(none,Z),hz,hmeet⟩,fun e => (e rfl).elim,hrob⟩
  · obtain ⟨o,ho⟩ := not_forall.mp hit
    obtain ⟨H,hH,cap,rob⟩ := ord o
    have hd : Disjoint (trim b (W o) H) M := by
      exact disjoint_left.mpr fun x hx hx' => ho ⟨x,mem_inter.mpr ⟨(mem_trim.mp hx).1,hx'⟩⟩
    rw [sdiff_eq_self_of_disjoint hd] at rob
    exact ⟨⟨(some (p o), trim b (W o) H),o,H,rfl,hH,rfl,cap⟩,
      fun _ => hd.mono_right hU,rob⟩

omit [Fintype X] [Fintype O] [Fintype D] [Nonempty D] in
theorem cases_variant {p : O → I} {W : O → Finset X} {b : X → B} {t L d : ℕ}
    (z : Variant p W b t L d) :
    (z.val.1 = none ∧ Capacity b z.val.2 (t+L) ∧
      ∀ o, ∀ J : Finset B, J.card ≤ d → (trim b (W o) J ∩ z.val.2).Nonempty) ∨
    (∃ o H, z.val.1 = some (p o) ∧ H.card ≤ d ∧ z.val.2 = trim b (W o) H ∧
      Capacity b z.val.2 t) := by
  rcases z with ⟨⟨_|i,S⟩,hz⟩
  · exact .inl ⟨rfl,hz⟩
  · obtain ⟨o,H,rfl,hH,hS,hc⟩ := hz
    exact .inr ⟨o,H,rfl,hH,hS,hc⟩

/-- End-to-end deterministic transfer from outer words and simultaneous rounding. -/
theorem graph_of_rounded [Fintype A] [Fintype B] [Finite I]
    {T n t L d m h c k r : ℕ} [Fact T.Prime]
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : 0 < n) (hc : 0 < c) (slack : t+L < T)
    (p : O → I) (hp : Function.Surjective p)
    (W : O → Finset X) (Y : D → Finset X) (b : X → B) (a : X → A)
    (merge : Option I → Fin k) (onto : Function.Surjective merge)
    (unique : ∀ o, Set.InjOn a ↑(W o))
    (avg : m ≤ Fintype.card D * h)
    (disj : Pairwise (fun i j => Disjoint (Y i) (Y j)))
    (sparse : ∀ y, ∀ H ⊆ Y y, H.card ≤ h →
      (univ.filter (fun o => c ≤ (W o ∩ H).card)).card ≤ L)
    (spread : ∀ M : Finset X, M.card ≤ m → (∀ o, (W o ∩ M).Nonempty) →
      ∀ o, ∀ H : Finset B, H.card ≤ d → (trim b (W o) H \ M).Nonempty)
    (meetings : ∀ y, ∀ H : Finset B, H.card ≤ d → ∀ o, ∀ J : Finset B, J.card ≤ d →
      c ≤ (trim b (W o) J ∩ trim b (Y y) H).card)
    (cross : ∀ o u, p o ≠ p u → ∀ H J : Finset B, H.card ≤ d → J.card ≤ d →
      (trim b (W o) H ∩ trim b (W u) J).Nonempty)
    (budget : Fintype.card B * T ^ 2 + Fintype.card A * 3 ≤ r)
    (rounding : Rounded W Y b T n t L d m) :
    ∃ G : Graph k r, G.Spanning ∧ n ≤ G.cost := by
  apply prime_transfer hk hr (fun z : Variant p W b t L d => z.val.1) (fun z => z.val.2)
    b a merge _ _ _ _ budget
    (escape_of_rounded p W Y b avg disj sparse spread meetings rounding)
  · obtain ⟨_,_,_,_,ord,test⟩ := rounding (fun _ => 0) ∅ (by simpa)
    intro i
    obtain ⟨_|j,he⟩ := onto i
    · let y := Classical.arbitrary D
      obtain ⟨H,hH,cap,_⟩ := test y
      refine ⟨⟨(none,trim b (Y y) H),?_,?_⟩,he⟩
      · exact fun i => (cap i).trans (Nat.le_add_right _ _)
      · exact fun o J hJ => card_pos.mp (hc.trans_le (meetings y H hH o J hJ))
    · obtain ⟨o,rfl⟩ := hp j
      obtain ⟨H,hH,cap,_⟩ := ord o
      exact ⟨⟨(some (p o),trim b (W o) H),o,H,rfl,hH,rfl,cap⟩,he⟩
  · intro u v e
    suffices (u.val.2 ∩ v.val.2).Nonempty by
      obtain ⟨x,hx⟩ := this
      exact ⟨x,mem_inter.mp hx⟩
    rcases cases_variant u with ⟨hu,_,h⟩ | ⟨o,H,hu,hH,eu,_⟩ <;>
      rcases cases_variant v with ⟨hv,_,g⟩ | ⟨q,J,hv,hJ,ev,_⟩
    · exact (e (hu.trans hv.symm)).elim
    · rw [ev,inter_comm]
      exact h q J hJ
    · rw [eu]
      exact g o H hH
    · rw [eu,ev]
      exact cross o q (fun eq => e (hu.trans ((congrArg some eq).trans hv.symm))) H J hH hJ
  · intro v hv
    rcases cases_variant v with ⟨h,_,_⟩ | ⟨o,H,_,_,e,_⟩
    · exact (hv h).elim
    · rw [e]
      exact (unique o).mono fun _ hx => (mem_trim.mp hx).1
  · intro v i
    rcases cases_variant v with ⟨_,cap,_⟩ | ⟨_,_,_,_,_,cap⟩
    · exact (cap i).trans_lt slack
    · exact (cap i).trans_lt (by omega)
end Gap.Inner
