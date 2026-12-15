module

public import Rainbow.Repair

@[expose] public section

namespace Rainbow
noncomputable section
open Finset

lemma cover_scale (h : ℕ) (hh : 1024 ≤ h) : ∃ i, K i ≤ h ∧ h ≤ K i ^ 2 := by
  have ex : ∃ i, h ≤ K i ^ 2 := ⟨h,(K_large h).le.trans (Nat.le_self_pow (by decide) _)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases hi : Nat.find ex with
  | zero => exact hh
  | succ j =>
    rw [K_succ]
    exact le_of_not_ge (Nat.find_min ex (show j < Nat.find ex by omega))

lemma geom_nat (j a : ℕ) (ha : 0 < a) :
    ∑ i ∈ range (j+1), K i ^ a ≤ 2 * K j ^ a := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [sum_range_succ]
    have h := Nat.pow_le_pow_left (K_grow j) a
    rw [mul_pow] at h
    have hh := (Nat.mul_le_mul_right (K j ^ a) (Nat.le_self_pow ha.ne' 2)).trans h
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def hits (z : V × V) (w : V) (e : Sym2 V) := s(z.1,w) = e ∨ s(z.2,w) = e

def risk (i : ℕ) (e : Sym2 V) : Finset (V × V) := by
  classical
  exact (missing G).filter fun z => (witnesses G z.1 z.2).card ≤ K i ^ 16 ∧
    ∃ w ∈ witnesses G z.1 z.2, hits z w e

variable (M : ℕ → Finset (Sym2 V))

/-- Repeated marks use the largest rate, attained at the first marking scale. -/
def flipRate (e : Sym2 V) : ℚ := by
  classical
  exact if h : ∃ i, e ∈ M i then rate (Nat.find h) else 0

omit [Fintype V] in
lemma marked {e : Sym2 V} {i : ℕ} (he : e ∈ M i) : rate i ≤ flipRate M e := by
  unfold flipRate
  rw [dif_pos (show ∃ i, e ∈ M i from ⟨i,he⟩)]
  exact rate_anti (Nat.find_min' _ he)

omit [Fintype V] in
lemma rate_cases (e : Sym2 V) : flipRate M e = 0 ∨ ∃ i, e ∈ M i ∧ flipRate M e = rate i := by
  unfold flipRate
  split
  · rename_i h
    exact .inr ⟨_,Nat.find_spec h,rfl⟩
  · exact .inl rfl

def early (h : ℕ) := ((range h).filter fun i => K i ^ 16 < h).biUnion M

omit [Fintype V] in
lemma early_bound (hm : ∀ i, (M i).card ≤ K i ^ 11) (h : ℕ) (hh : 1024 ≤ h) :
    2*(early M h).card + 512 ≤ h := by
  let s := (range h).filter fun i => K i ^ 16 < h
  change 2*(s.biUnion M).card + 512 ≤ h
  by_cases hs : s.Nonempty
  · let j := s.max' hs
    have hj : K j ^ 16 < h := (mem_filter.mp (max'_mem _ hs)).2
    have sub : s ⊆ range (j+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_max' _ _ hi))
    have hu : (s.biUnion M).card ≤ 2*K j ^ 11 :=
      card_biUnion_le.trans ((sum_le_sum (fun i _ => hm i)).trans
        ((sum_le_sum_of_subset sub).trans (geom_nat j 11 (by decide))))
    have hl : 8 ≤ K j ^ 5 := (le_trans (by decide) (K_ge j)).trans (Nat.le_self_pow (by decide) _)
    have ht := Nat.mul_le_mul_right (K j ^ 11) hl
    rw [← pow_add, show 5+11 = 16 by decide] at ht
    omega
  · simp only [not_nonempty_iff_eq_empty.mp hs,biUnion_empty,card_empty]
    omega

omit [Fintype V] in
lemma late {h : ℕ} {e : Sym2 V} (he : e ∉ early M h) {i : ℕ} (hi : e ∈ M i) :
    h ≤ K i ^ 16 := by
  by_contra! lt
  exact he (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr
    ((K_large i).trans_le ((Nat.le_self_pow (by decide) _).trans lt.le)),lt⟩,hi⟩)

omit [Fintype V] in
lemma cost_end (x : V) (W : Finset V) (E : Finset (Sym2 V)) :
    (W.filter fun w => s(x,w) ∈ E).card ≤ E.card := by
  apply card_le_card_of_injOn (fun w => s(x,w)) (fun _ hw => (mem_filter.mp hw).2)
  intro u _ v _ he
  rcases Sym2.eq_iff.mp he with h | h
  · exact h.2
  · exact h.2.trans h.1

omit [Fintype V] in
lemma survivors (hm : ∀ i, (M i).card ≤ K i ^ 11) (z : V × V) (W : Finset V)
    (hw : 1024 ≤ W.card) : ∃ u ⊆ W, 512 ≤ u.card ∧
      ∀ w ∈ u, ∀ e, hits z w e → e ∉ early M W.card := by
  let E := early M W.card
  let A := W.filter fun w => s(z.1,w) ∈ E
  let B := W.filter fun w => s(z.2,w) ∈ E
  refine ⟨W \ (A ∪ B),sdiff_subset,?_,?_⟩
  · have h := card_sdiff_add_card_inter W (A ∪ B)
    have h1 : A.card ≤ E.card := cost_end _ _ _
    have h2 : B.card ≤ E.card := cost_end _ _ _
    have h3 := card_le_card (inter_subset_right (s₁:=W) (s₂:=A ∪ B))
    have h4 := card_union_le A B
    have h5 : 2*E.card + 512 ≤ W.card := early_bound M hm _ hw
    omega
  · intro w hw e he h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hw
    apply hb
    rcases he with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)

theorem from_marks (ho : Ore G 1024) (f : V → Bool)
    (few : ∀ i, (defects G f i).card ≤ K i ^ 9)
    (hm : ∀ i, (M i).card ≤ K i ^ 11)
    (safe : ∀ i, ∀ e ∈ M i, (risk G i e).card ≤ 8 * K i ^ 72)
    (cover : ∀ i, ∀ z ∈ defects G f i, ∀ w ∈ witnesses G z.1 z.2,
      s(z.1,w) ∈ M i ∨ s(z.2,w) ∈ M i) : TwoRainbow G := by
  classical
  let L := fun i => (M i).biUnion (risk G i)
  have hw (z) (hz : z ∈ missing G) : 1024 ≤ (witnesses G z.1 z.2).card :=
    codegree G ho (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  apply repair G (f:=f) (p:=flipRate M) (L:=L)
  refine ⟨?_,few,?_,?_,?_⟩
  · intro e
    rcases rate_cases M e with h|⟨i,_,h⟩
    · rw [h]; norm_num
    · rw [h]; exact rate_bounds i
  · intro i
    calc
      _ ≤ ∑ e ∈ M i, (risk G i e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ M i, 8 * K i ^ 72 := sum_le_sum (safe i)
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        apply (Nat.mul_le_mul_right _ (hm i)).trans
        rw [mul_left_comm,← pow_add]
  · intro z hz hd
    obtain ⟨i,h1,h2⟩ := cover_scale _ (hw z hz)
    have hd' : z ∈ defects G f i := mem_filter.mpr ⟨hz,hd,h2⟩
    exact ⟨i,hd',h1,fun w ha => (cover i z hd' w ha).imp (marked M) (marked M)⟩
  · intro z hz _
    let W := witnesses G z.1 z.2
    obtain ⟨u,hu,hn,hl⟩ := survivors M hm z W (hw z hz)
    let P := fun i => ∃ w ∈ u, ∃ e ∈ M i, hits z w e
    by_cases hex : ∃ i, P i
    · right
      let i := Nat.find hex
      obtain ⟨w,hw',e,he,hit⟩ := Nat.find_spec hex
      have hmem : z ∈ L i := mem_biUnion.mpr ⟨e,he,mem_filter.mpr
        ⟨hz,late M (hl w hw' e hit) he,w,hu hw',hit⟩⟩
      refine ⟨i,hmem,u,hu,hn,?_⟩
      intro v hv
      have bound (d) (hd : hits z v d) : flipRate M d ≤ rate i := by
        rcases rate_cases M d with h|⟨j,hj,h⟩
        · rw [h]; exact (rate_bounds i).1
        rw [h]
        exact rate_anti (Nat.find_min' hex (show P j from ⟨v,hv,d,hj,hd⟩))
      exact ⟨bound _ (.inl rfl),bound _ (.inr rfl)⟩
    · left
      obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < u.card by omega)
      have zero (d) (hd : hits z w d) : flipRate M d = 0 := by
        rcases rate_cases M d with h|⟨j,hj,_⟩
        · exact h
        exact False.elim (hex ⟨j,w,hw',d,hj,hd⟩)
      exact ⟨w,hu hw',zero _ (.inl rfl),zero _ (.inr rfl)⟩
