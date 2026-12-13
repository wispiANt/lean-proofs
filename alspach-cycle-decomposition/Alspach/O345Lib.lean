module

public import Alspach.O4

@[expose] public section

/-!
# V §5.2 toolkit

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemmas 29-32. Each builds the decomposition of
`K_n` from one of a smaller complete graph (the inductive hypothesis): a Hamilton cycle `H` of the
small graph is lengthened through the new vertices, one 4- or 5-cycle absorbs two matching edges
and the edge `xy` of `H`, and every other matching edge `ab` gives a 3-cycle `(∞, a, b)`.

This file holds the shared pieces:
* `IsMatchOn A S`: `A` is a matching covering exactly the vertices in `S` (with `union`,
  `image`, `single`, `isOneFactor`, and the count `card_mul_two`);
* `cycle_split`: an even cycle is the union of two matchings on its vertex set (V: "let `{I, I₁}`
  be a decomposition of `C` into two matchings");
* `tris o A`: the 3-cycles `(∞_o, a, b)` for the edges `ab ∈ A`;
* `cycleEdges_splice` / `isCycle_splice`: `H = (x, y, t...)` with `xy` replaced by `x, P..., y`.
-/

namespace Alspach.O345

open Finset Alspach.O4

section Match

variable {U : Type*} [DecidableEq U]

/-- `A` is a matching whose edges cover exactly the vertices in `S`, each once. -/
def IsMatchOn (A : Finset (Sym2 U)) (S : U → Prop) : Prop :=
  (∀ e ∈ A, ¬ e.IsDiag ∧ ∀ v ∈ e, S v) ∧ (∀ v, S v → ∃ e ∈ A, v ∈ e) ∧
    ∀ v e₁ e₂, e₁ ∈ A → e₂ ∈ A → v ∈ e₁ → v ∈ e₂ → e₁ = e₂

variable {A B : Finset (Sym2 U)} {S T : U → Prop}

theorem IsMatchOn.congr (h : IsMatchOn A S) (hST : ∀ v, S v ↔ T v) : IsMatchOn A T :=
  ⟨fun e he => ⟨(h.1 e he).1, fun v hv => (hST v).1 ((h.1 e he).2 v hv)⟩,
    fun v hv => h.2.1 v ((hST v).2 hv), h.2.2⟩

theorem oneFactor_isMatchOn {F : Finset (Sym2 U)} (hF : IsOneFactor F) :
    IsMatchOn F (fun _ => True) := by
  refine ⟨fun e he => ⟨hF.1 e he, fun _ _ => trivial⟩, fun v _ => ?_,
    fun v e₁ e₂ h1 h2 hv1 hv2 => hF.unique h1 hv1 h2 hv2⟩
  obtain ⟨e, ⟨he, hv⟩, -⟩ := hF.2 v
  exact ⟨e, he, hv⟩

theorem IsMatchOn.isOneFactor (h : IsMatchOn A S) (hS : ∀ v, S v) : IsOneFactor A := by
  refine ⟨fun e he => (h.1 e he).1, fun v => ?_⟩
  obtain ⟨e, he, hv⟩ := h.2.1 v (hS v)
  exact ⟨e, ⟨he, hv⟩, fun e' h' => h.2.2 v e' e h'.1 he h'.2 hv⟩

theorem IsMatchOn.mate (h : IsMatchOn A S) {v : U} (hv : S v) : ∃ w, s(v, w) ∈ A := by
  obtain ⟨e, he, hve⟩ := h.2.1 v hv
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve
  exact ⟨w, he⟩

theorem IsMatchOn.ne (h : IsMatchOn A S) {v w : U} (hvw : s(v, w) ∈ A) : v ≠ w :=
  fun hh => (h.1 _ hvw).1 (Sym2.mk_isDiag_iff.2 hh)

theorem IsMatchOn.right (h : IsMatchOn A S) {v w : U} (hvw : s(v, w) ∈ A) : S w :=
  (h.1 _ hvw).2 w (Sym2.mem_mk_right v w)

/-- Two matching edges `aw`, `bw` through `w` have `a = b`. -/
theorem IsMatchOn.eq_of_common (h : IsMatchOn A S) {a b w : U} (ha : s(a, w) ∈ A)
    (hb : s(b, w) ∈ A) : a = b :=
  Sym2.congr_left.1 (h.2.2 w _ _ ha hb (Sym2.mem_mk_right a w) (Sym2.mem_mk_right b w))

theorem IsMatchOn.union (hA : IsMatchOn A S) (hB : IsMatchOn B T) (hd : ∀ v, S v → ¬ T v) :
    IsMatchOn (A ∪ B) (fun v => S v ∨ T v) := by
  refine ⟨fun e he => ?_, fun v hv => ?_, fun v e₁ e₂ h1 h2 hv1 hv2 => ?_⟩
  · rcases Finset.mem_union.1 he with he | he
    · exact ⟨(hA.1 e he).1, fun v hv => Or.inl ((hA.1 e he).2 v hv)⟩
    · exact ⟨(hB.1 e he).1, fun v hv => Or.inr ((hB.1 e he).2 v hv)⟩
  · rcases hv with hv | hv
    · obtain ⟨e, he, hve⟩ := hA.2.1 v hv
      exact ⟨e, Finset.mem_union_left _ he, hve⟩
    · obtain ⟨e, he, hve⟩ := hB.2.1 v hv
      exact ⟨e, Finset.mem_union_right _ he, hve⟩
  · rcases Finset.mem_union.1 h1 with h1 | h1 <;> rcases Finset.mem_union.1 h2 with h2 | h2
    · exact hA.2.2 v e₁ e₂ h1 h2 hv1 hv2
    · exact absurd ((hB.1 e₂ h2).2 v hv2) (hd v ((hA.1 e₁ h1).2 v hv1))
    · exact absurd ((hB.1 e₁ h1).2 v hv1) (hd v ((hA.1 e₂ h2).2 v hv2))
    · exact hB.2.2 v e₁ e₂ h1 h2 hv1 hv2

theorem IsMatchOn.image {W : Type*} [DecidableEq W] (hA : IsMatchOn A S) {f : U → W}
    (hf : Function.Injective f) :
    IsMatchOn (A.image (Sym2.map f)) (fun p => ∃ u, S u ∧ f u = p) := by
  refine ⟨fun e he => ?_, fun p hp => ?_, fun p e₁ e₂ h1 h2 hv1 hv2 => ?_⟩
  · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
    refine ⟨by rw [Sym2.isDiag_map hf]; exact (hA.1 e0 he0).1, fun p hp => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hp
    exact ⟨u, (hA.1 e0 he0).2 u hu, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨e, he, hue⟩ := hA.2.1 u hu
    exact ⟨_, Finset.mem_image_of_mem _ he, Sym2.mem_map.2 ⟨u, hue, rfl⟩⟩
  · obtain ⟨d1, hd1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨d2, hd2, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨u1, hu1, rfl⟩ := Sym2.mem_map.1 hv1
    obtain ⟨u2, hu2, hu⟩ := Sym2.mem_map.1 hv2
    have h12 : u2 = u1 := hf hu
    subst h12
    rw [hA.2.2 _ d1 d2 hd1 hd2 hu1 hu2]

theorem isMatchOn_single {a b : U} (hab : a ≠ b) :
    IsMatchOn {s(a, b)} (fun p => p = a ∨ p = b) := by
  refine ⟨fun e he => ?_, fun p hp => ⟨s(a, b), Finset.mem_singleton_self _, ?_⟩,
    fun p e₁ e₂ h1 h2 _ _ => by rw [Finset.mem_singleton.1 h1, Finset.mem_singleton.1 h2]⟩
  · rw [Finset.mem_singleton.1 he]
    exact ⟨fun h => hab (Sym2.mk_isDiag_iff.1 h), fun p hp => Sym2.mem_iff.1 hp⟩
  · rcases hp with rfl | rfl
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _

/-- A matching on `S` has `|S| / 2` edges. -/
theorem IsMatchOn.card_mul_two [Fintype U] [DecidablePred S] (h : IsMatchOn A S) :
    A.card * 2 = (Finset.univ.filter S).card := by
  have h1 : ∀ e ∈ A, (Finset.univ.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | h p q =>
      have hpq : p ≠ q := fun hh => (h.1 _ he).1 (Sym2.mk_isDiag_iff.2 hh)
      rw [show Finset.univ.filter (fun v => v ∈ s(p, q)) = {p, q} by ext v; simp]
      exact Finset.card_pair_eq_two_iff.2 hpq
  have h2 : ∀ v : U, (A.filter (fun e => v ∈ e)).card = if S v then 1 else 0 := by
    intro v
    split_ifs with hv
    · obtain ⟨e, he, hve⟩ := h.2.1 v hv
      rw [Finset.card_eq_one]
      refine ⟨e, Finset.ext fun e' => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h' => h.2.2 v e' e h'.1 he h'.2 hve, fun h' => by rw [h']; exact ⟨he, hve⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hve
      exact hv ((h.1 e he).2 v hve)
  calc A.card * 2 = ∑ e ∈ A, (Finset.univ.filter (fun v => v ∈ e)).card := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    _ = ∑ v : U, (A.filter (fun e => v ∈ e)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ = ∑ v : U, (if S v then 1 else 0) := Finset.sum_congr rfl (fun v _ => h2 v)
    _ = (Finset.univ.filter S).card := by rw [Finset.card_filter]

theorem IsMatchOn.card_list [Fintype U] {c : List U} (h : IsMatchOn A (· ∈ c)) (hc : c.Nodup) :
    A.card * 2 = c.length := by
  rw [h.card_mul_two, ← List.toFinset_card_of_nodup hc]
  congr 1
  ext v
  simp

/-- `|K_U \ F| + |F| = |K_U|` for a loopless `F`. -/
theorem card_sdiff_add [Fintype U] {F : Finset (Sym2 U)} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (completeEdges U \ F).card + F.card = (Fintype.card U).choose 2 := by
  have hsub : F ⊆ completeEdges U := fun e he => mem_completeEdges.2 (hF e he)
  rw [← card_completeEdges, Finset.card_sdiff_of_subset hsub]
  have := Finset.card_le_card hsub
  omega

theorem edge_ne_of {u u' a b : U} (ha : u ≠ a) (hb : u ≠ b) : s(u, u') ≠ s(a, b) := by
  intro h
  have hm : u ∈ s(a, b) := by rw [← h]; exact Sym2.mem_mk_left u u'
  rcases Sym2.mem_iff.1 hm with h' | h'
  · exact ha h'
  · exact hb h'

end Match

/-! ## An even cycle is two matchings -/

section Pairs

variable {U : Type*} [DecidableEq U]

/-- The edges `l₀l₁, l₂l₃, ...` of the path through `l`. -/
def pairsA : List U → List (Sym2 U)
  | a :: b :: r => s(a, b) :: pairsA r
  | _ => []

@[simp] theorem pairsA_nil : pairsA ([] : List U) = [] := rfl
@[simp] theorem pairsA_single (a : U) : pairsA [a] = [] := rfl
@[simp] theorem pairsA_cons_cons (a b : U) (r : List U) :
    pairsA (a :: b :: r) = s(a, b) :: pairsA r := rfl

theorem pe_cons_sub (b : U) (r : List U) {e : Sym2 U} (he : e ∈ pe r) : e ∈ pe (b :: r) := by
  cases r with
  | nil => simp at he
  | cons c r => rw [pe_cons_cons]; exact List.mem_cons_of_mem _ he

theorem pe_sub_pairs (l : List U) : ∀ e ∈ pe l, e ∈ pairsA l ∨ e ∈ pairsA l.tail := by
  induction l with
  | nil => intro e he; simp at he
  | cons a l ih =>
    cases l with
    | nil => intro e he; simp at he
    | cons b r =>
      intro e he
      rw [pe_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · left; rw [pairsA_cons_cons]; exact List.mem_cons_self ..
      · rcases ih e he with h | h
        · right; exact h
        · left; rw [pairsA_cons_cons]; exact List.mem_cons_of_mem _ h

theorem pairsA_snoc : ∀ (l : List U), l.length % 2 = 0 → ∀ x : U, pairsA (l ++ [x]) = pairsA l
  | [], _, _ => rfl
  | [_], h, _ => by simp at h
  | a :: b :: r, h, x => by
    rw [List.cons_append, List.cons_append, pairsA_cons_cons, pairsA_cons_cons,
      pairsA_snoc r (by simp only [List.length_cons] at h; omega) x]

theorem pairs_sub_pe : ∀ (l : List U) (e : Sym2 U), e ∈ pairsA l → e ∈ pe l
  | [], _, he => by simp at he
  | [_], _, he => by simp at he
  | a :: b :: r, e, he => by
    rw [pairsA_cons_cons, List.mem_cons] at he
    rw [pe_cons_cons]
    rcases he with rfl | he
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (pe_cons_sub b r (pairs_sub_pe r e he))

theorem pairs_ends {l : List U} {e : Sym2 U} (he : e ∈ pairsA l) {v : U} (hv : v ∈ e) :
    v ∈ l := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_pe (pairs_sub_pe l e he)
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact hp
  · exact hq

theorem pairs_nodiag : ∀ (l : List U), l.Nodup → ∀ e ∈ pairsA l, ¬ e.IsDiag
  | [], _, _, he => by simp at he
  | [_], _, _, he => by simp at he
  | a :: b :: r, hnd, e, he => by
    rw [pairsA_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · rw [Sym2.mk_isDiag_iff]
      rintro rfl
      simp at hnd
    · exact pairs_nodiag r (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2 e he

theorem pairs_cover : ∀ (l : List U), l.length % 2 = 0 → ∀ v ∈ l, ∃ e ∈ pairsA l, v ∈ e
  | [], _, v, hv => by simp at hv
  | [_], h, _, _ => by simp at h
  | a :: b :: r, h, v, hv => by
    rw [pairsA_cons_cons]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact ⟨_, List.mem_cons_self .., Sym2.mem_mk_left _ _⟩
    · exact ⟨_, List.mem_cons_self .., Sym2.mem_mk_right _ _⟩
    · obtain ⟨e, he, hve⟩ := pairs_cover r (by simp only [List.length_cons] at h; omega) v hv
      exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

theorem pairs_unique : ∀ (l : List U), l.Nodup → ∀ (v : U) (e₁ e₂ : Sym2 U),
    e₁ ∈ pairsA l → e₂ ∈ pairsA l → v ∈ e₁ → v ∈ e₂ → e₁ = e₂
  | [], _, _, _, _, h1, _, _, _ => by simp at h1
  | [_], _, _, _, _, h1, _, _, _ => by simp at h1
  | a :: b :: r, hnd, v, e₁, e₂, h1, h2, hv1, hv2 => by
    have hab : a ∉ b :: r := (List.nodup_cons.1 hnd).1
    have hr : (b :: r).Nodup := (List.nodup_cons.1 hnd).2
    have hb : b ∉ r := (List.nodup_cons.1 hr).1
    have ha : a ∉ r := fun h => hab (List.mem_cons_of_mem _ h)
    have key : ∀ e ∈ pairsA r, v ∈ e → v ∉ s(a, b) := by
      intro e he hve hvab
      have := pairs_ends he hve
      rcases Sym2.mem_iff.1 hvab with rfl | rfl
      · exact ha this
      · exact hb this
    rw [pairsA_cons_cons, List.mem_cons] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · exact absurd hv1 (key _ h2 hv2)
    · exact absurd hv2 (key _ h1 hv1)
    · exact pairs_unique r (List.nodup_cons.1 hr).2 v e₁ e₂ h1 h2 hv1 hv2

theorem pairs_isMatchOn (l : List U) (hnd : l.Nodup) (hl : l.length % 2 = 0) :
    IsMatchOn (pairsA l).toFinset (· ∈ l) := by
  refine ⟨fun e he => ⟨pairs_nodiag l hnd e (List.mem_toFinset.1 he),
      fun v hv => pairs_ends (List.mem_toFinset.1 he) hv⟩, fun v hv => ?_,
    fun v e₁ e₂ h1 h2 hv1 hv2 =>
      pairs_unique l hnd v e₁ e₂ (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h2) hv1 hv2⟩
  obtain ⟨e, he, hve⟩ := pairs_cover l hl v hv
  exact ⟨e, List.mem_toFinset.2 he, hve⟩

/-- V: "let `{I, I₁}` be a decomposition of `C` into two matchings" (`C` an even cycle). -/
theorem cycle_split {c : List U} (hc : c.Nodup) (hl : c.length % 2 = 0) :
    ∃ A B : Finset (Sym2 U), IsMatchOn A (· ∈ c) ∧ IsMatchOn B (· ∈ c) ∧
      (∀ e ∈ cycleEdges c, e ∈ A ∨ e ∈ B) ∧ (∀ e ∈ A, e ∈ cycleEdges c) ∧
      (∀ e ∈ B, e ∈ cycleEdges c) := by
  rcases c with _ | ⟨a, r⟩
  · have h0 : IsMatchOn (∅ : Finset (Sym2 U)) (· ∈ ([] : List U)) :=
      ⟨fun e he => by simp at he, fun v hv => by simp at hv, fun v e₁ e₂ h1 => by simp at h1⟩
    exact ⟨∅, ∅, h0, h0, fun e he => by simp [cycleEdges] at he, fun e he => by simp at he,
      fun e he => by simp at he⟩
  have hr : (r ++ [a]).Nodup := by
    have h1 : ((a :: r).rotate 1).Nodup := List.nodup_rotate.2 hc
    rwa [rotate_one_cons] at h1
  have hrl : (r ++ [a]).length % 2 = 0 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
  refine ⟨(pairsA (a :: r)).toFinset, (pairsA (r ++ [a])).toFinset, pairs_isMatchOn _ hc hl,
    (pairs_isMatchOn _ hr hrl).congr (fun v => by
      show v ∈ r ++ [a] ↔ v ∈ a :: r
      rw [List.mem_append, List.mem_singleton, List.mem_cons]; exact or_comm), ?_, ?_, ?_⟩
  · intro e he
    rw [cycleEdges_cons] at he
    rcases pe_sub_pairs _ e he with h | h
    · left
      rw [List.mem_toFinset, ← pairsA_snoc (a :: r) hl a]
      exact h
    · right; exact List.mem_toFinset.2 h
  · intro e he
    rw [cycleEdges_cons]
    have h := List.mem_toFinset.1 he
    rw [← pairsA_snoc (a :: r) hl a] at h
    exact pairs_sub_pe _ e h
  · intro e he
    rw [cycleEdges_cons]
    exact pe_cons_sub a _ (pairs_sub_pe _ e (List.mem_toFinset.1 he))

end Pairs

/-! ## Triangles `(∞, a, b)` over a matching -/

section Tri

variable {U X : Type*} [DecidableEq U] [DecidableEq X]

theorem sym2_exists (e : Sym2 U) : ∃ p : U × U, s(p.1, p.2) = e := by
  induction e using Sym2.ind with
  | h a b => exact ⟨(a, b), rfl⟩

/-- The two ends of an edge, in some order. -/
noncomputable def ends (e : Sym2 U) : U × U := Classical.choose (sym2_exists e)

theorem ends_spec (e : Sym2 U) : s((ends e).1, (ends e).2) = e :=
  Classical.choose_spec (sym2_exists e)

/-- The 3-cycle `(∞_o, a, b)` for the edge `e = ab`. -/
noncomputable def tri (o : X) (e : Sym2 U) : List (U ⊕ X) :=
  [Sum.inr o, Sum.inl (ends e).1, Sum.inl (ends e).2]

/-- The 3-cycles `(∞_o, a, b)`, one for each edge `ab ∈ A`. -/
noncomputable def tris (o : X) (A : Finset (Sym2 U)) : List (List (U ⊕ X)) :=
  A.toList.map (tri o)

theorem tri_eq (o : X) (e : Sym2 U) :
    ∃ a b, e = s(a, b) ∧ tri o e = [Sum.inr o, Sum.inl a, Sum.inl b] :=
  ⟨(ends e).1, (ends e).2, (ends_spec e).symm, rfl⟩

theorem tri_isCycle (o : X) {e : Sym2 U} (he : ¬ e.IsDiag) : IsCycleList (tri o e) := by
  obtain ⟨a, b, rfl, h⟩ := tri_eq o e
  rw [h]
  have hab : a ≠ b := fun hh => he (Sym2.mk_isDiag_iff.2 hh)
  exact isCycleList_iff.2 ⟨by simp [hab], by simp⟩

theorem tris_isCycle (o : X) {A : Finset (Sym2 U)} (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    ∀ c ∈ tris o A, IsCycleList c := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  exact tri_isCycle o (hA e (Finset.mem_toList.1 he))

theorem tris_edge (o : X) {A : Finset (Sym2 U)} {e : Sym2 U} (he : e ∈ A) :
    Sym2.map Sum.inl e ∈ edgesOf (tris o A) := by
  refine mem_edgesOf.2 ⟨tri o e, List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩, ?_⟩
  obtain ⟨a, b, rfl, h⟩ := tri_eq o e
  rw [h, cycleEdges_cons]
  simp [Sym2.map_mk]

theorem tris_spoke (o : X) {A : Finset (Sym2 U)} {e : Sym2 U} (he : e ∈ A) {v : U}
    (hv : v ∈ e) : s(Sum.inl v, Sum.inr o) ∈ edgesOf (tris o A) := by
  refine mem_edgesOf.2 ⟨tri o e, List.mem_map.2 ⟨e, Finset.mem_toList.2 he, rfl⟩, ?_⟩
  obtain ⟨a, b, rfl, h⟩ := tri_eq o e
  rw [h, cycleEdges_cons]
  rcases Sym2.mem_iff.1 hv with rfl | rfl <;> simp

theorem tris_lengths (o : X) (A : Finset (Sym2 U)) :
    (tris o A).map List.length = List.replicate A.card 3 := by
  rw [tris, List.map_map, List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
  rfl

/-! ## Splicing a path into a cycle -/

/-- `H = (x, y, t...)` with `xy` replaced by the path `x, P..., y`, written from `y`. -/
theorem cycleEdges_splice (x y : U) (t : List U) (P : List (U ⊕ X)) :
    cycleEdges ((y :: (t ++ [x])).map Sum.inl ++ P) =
      (pe (y :: (t ++ [x]))).map (Sym2.map Sum.inl) ++ pe (Sum.inl x :: (P ++ [Sum.inl y])) := by
  rw [show (y :: (t ++ [x])).map Sum.inl ++ P =
      Sum.inl y :: (t.map Sum.inl ++ Sum.inl x :: P) by simp,
    cycleEdges_cons,
    show (Sum.inl y :: ((t.map Sum.inl ++ Sum.inl x :: P) ++ [Sum.inl y]) : List (U ⊕ X)) =
      (y :: t).map Sum.inl ++ Sum.inl x :: (P ++ [Sum.inl y]) by simp,
    pe_append,
    show ((y :: t).map Sum.inl ++ [Sum.inl x] : List (U ⊕ X)) = (y :: (t ++ [x])).map Sum.inl
      by simp,
    pe_map_to]

theorem isCycle_splice {x y : U} {t : List U} {P : List (U ⊕ X)} (hH : (x :: y :: t).Nodup)
    (hP : P.Nodup) (hP1 : P ≠ []) (hd : ∀ u, Sum.inl u ∈ P → u ∉ x :: y :: t) :
    IsCycleList ((y :: (t ++ [x])).map Sum.inl ++ P) := by
  have hr : (y :: (t ++ [x])).Nodup := by
    have h1 : ((x :: y :: t).rotate 1).Nodup := List.nodup_rotate.2 hH
    rw [rotate_one_cons, List.cons_append] at h1
    exact h1
  refine isCycleList_iff.2 ⟨List.nodup_append.2 ⟨hr.map Sum.inl_injective, hP, ?_⟩, ?_⟩
  · intro a ha b hb hab
    subst hab
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    apply hd u hb
    simp at hu ⊢
    tauto
  · have : P.length ≠ 0 := fun h => hP1 (List.eq_nil_of_length_eq_zero h)
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

end Tri

/-! ## Rotations and list arithmetic -/

section Rot

variable {U : Type*} [DecidableEq U]

theorem exists_rotate_start {H : List U} {x : U} (hx : x ∈ H) (h2 : 2 ≤ H.length) :
    ∃ k y t, H.rotate k = x :: y :: t := by
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hx
  have hl : H.length = l1.length + (l2.length + 1) := by
    rw [hsplit, List.length_append, List.length_cons]
  refine ⟨l1.length, ?_⟩
  cases h : l2 ++ l1 with
  | nil =>
    have h0 := congrArg List.length h
    rw [List.length_append, List.length_nil] at h0
    omega
  | cons y t =>
    exact ⟨y, t, by rw [hsplit, List.rotate_append_length_eq, List.cons_append, h]⟩

theorem exists_rotate_end {H : List U} {v : U} (hv : v ∈ H) (h3 : 3 ≤ H.length) :
    ∃ k x y t, H.rotate k = x :: y :: (t ++ [v]) := by
  obtain ⟨k, x, r, hr⟩ := exists_rotate_start hv (by omega)
  have hlen : (v :: x :: r).length = H.length := by rw [← hr, List.length_rotate]
  obtain ⟨y, t, rfl⟩ : ∃ y t, r = y :: t := by
    rcases r with _ | ⟨y, t⟩
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · exact ⟨y, t, rfl⟩
  refine ⟨k + 1, x, y, t, ?_⟩
  rw [← List.rotate_rotate, hr, rotate_one_cons, List.cons_append, List.cons_append]

theorem rot_facts {H l : List U} {k : ℕ} (hr : H.rotate k = l) (hnd : H.Nodup) :
    l.Nodup ∧ (∀ u, u ∈ H ↔ u ∈ l) ∧ (cycleEdges l).Perm (cycleEdges H) ∧
      l.length = H.length := by
  subst hr
  exact ⟨List.nodup_rotate.2 hnd, fun u => List.mem_rotate.symm, cycleEdges_rotate H k,
    List.length_rotate ..⟩

theorem mem_of_length_eq_card [Fintype U] {H : List U} (hnd : H.Nodup)
    (hlen : H.length = Fintype.card U) (u : U) : u ∈ H := by
  have h1 : H.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen])
  have h2 : u ∈ H.toFinset := by rw [h1]; exact Finset.mem_univ u
  exact List.mem_toFinset.1 h2

end Rot

theorem perm_two (a b : ℕ) (L : List ℕ) : (a :: b :: L).Perm (L ++ [b, a]) :=
  (List.Perm.swap b a L).trans (List.perm_append_comm (l₁ := [b, a]) (l₂ := L))

/-- In an `n`-admissible list containing `M`, with `ν_n(M) = 0`, every entry of `M` is in
`[3, n - 1]`. -/
theorem entries_lt {n : ℕ} {L M : List ℕ} (hA : IsAdmissible n L) (hsub : ∀ m ∈ M, m ∈ L)
    (hM : nu n M = 0) : ∀ m ∈ M, 3 ≤ m ∧ m + 1 ≤ n := by
  intro m hm
  have hb := hA.1 m (hsub m hm)
  have hne : m ≠ n := fun h => (List.count_eq_zero.1 hM) (by rw [← h]; exact hm)
  omega

theorem fin3_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

end Alspach.O345
