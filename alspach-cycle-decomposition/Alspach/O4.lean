module

public import Alspach.IndHyp

@[expose] public section

/-!
# V §5.4: many 4-cycles and one Hamilton cycle

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemmas 37 (`nOddOneHamMany4s`) and 38
(`nEvenOneHamMany4s`). Both build the decomposition of `K_n` from one of `K_{n-2}` given by the
inductive hypothesis (`IndHyp`, file `IndHyp.lean`). Vertices: `U ⊕ Bool`, with `|U| = n - 2`,
`∞₁ = inr false`, `∞₂ = inr true`.

* Odd `n` (Lemma 37): take an `(M, n-3)`-decomposition `D` of `K_U`, its `(n-3)`-cycle
  `H = (x, y, t...)` and the vertex `z ∉ H`. New cycles: `H' = (H - [x,y]) ∪ [x,∞₁,z,∞₂,y]`,
  the 4-cycle `(∞₁, y, x, ∞₂)` and `D₁` = the 4-cycles `(∞₁, t₁, ∞₂, t₂), ...` (`quads t`).
* Even `n` (Lemma 38): take an `(M, 3, n-3)`-decomposition `{I} ∪ D` of `K_U`, its `(n-3)`-cycle
  `H`, its 3-cycle `C`, `z ∉ H`, distinct `w, x ∈ C ∩ H`, `u` the third vertex of `C`, `y` next to
  `x` on `H` (`H` rotated to `(x, y, t...)`). New: `I + ∞₁∞₂`, `H'` as above, `(∞₁, y, x, w)`,
  `(∞₂, x, u, w)` and `D₁ = quads (t - w)`.

Proof method: every edge of the new `K_V - I'` lies on a new cycle (case split on the ends), and the
cycle lengths sum to `|K_V - I'|`; `isDecomp_of_cover` turns that into a decomposition (a covering
list of `|E|` edges has no repeats).

V assumes `n ≥ 15` via Lemma 2; the construction needs only `n ≥ 7` (odd) / `n ≥ 8` (even).
-/

namespace Alspach.O4

open Finset

variable {V : Type*} [DecidableEq V]

/-! ## Generic helpers -/

/-- `pe` commutes with relabelling into another type (`Switch.pe_map` is `V → V` only). -/
theorem pe_map_to {W : Type*} [DecidableEq W] (f : V → W) (l : List V) :
    pe (l.map f) = (pe l).map (Sym2.map f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      simp only [List.map_cons, pe_cons_cons] at ih ⊢
      rw [ih]
      rfl

/-- A list of cycles that covers `E` and whose lengths sum to `|E|` decomposes `E`. -/
theorem isDecomp_of_cover {E : Finset (Sym2 V)} {cs : List (List V)}
    (hc : ∀ c ∈ cs, IsCycleList c) (hcov : ∀ e ∈ E, e ∈ edgesOf cs)
    (hlen : (cs.map List.length).sum = E.card) : IsDecomp E cs := by
  have hsub : E ⊆ (edgesOf cs).toFinset := fun e he => List.mem_toFinset.2 (hcov e he)
  have hl : (edgesOf cs).length = E.card := by rw [length_edgesOf, hlen]
  have h1 := Finset.card_le_card hsub
  have h2 : (edgesOf cs).toFinset.card ≤ (edgesOf cs).length := by
    rw [List.card_toFinset]; exact (List.dedup_sublist _).length_le
  have heq : E = (edgesOf cs).toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnd : (edgesOf cs).Nodup := by
    have h3 : (edgesOf cs).dedup.length = (edgesOf cs).length := by
      rw [← List.card_toFinset]; omega
    rw [← (List.dedup_sublist _).eq_of_length h3]
    exact List.nodup_dedup _
  refine ⟨⟨hc, hnd, fun e he => ?_⟩, hcov⟩
  rw [heq]
  exact List.mem_toFinset.2 he

theorem choose_two_eq {m k : ℕ} (h : m * (m - 1) = k * 2) : m.choose 2 = k := by
  rw [Nat.choose_two_right]
  exact Nat.div_eq_of_eq_mul_left (by norm_num) h

/-- A 1-factor of `K_V` has `|V|/2` edges. -/
theorem card_oneFactor_mul_two [Fintype V] {F : Finset (Sym2 V)} (hF : IsOneFactor F) :
    F.card * 2 = Fintype.card V := by
  have h1 : ∀ e ∈ F, (Finset.univ.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | h p q =>
      have hpq : p ≠ q := fun h => hF.1 _ he (Sym2.mk_isDiag_iff.2 h)
      rw [show Finset.univ.filter (fun v => v ∈ s(p, q)) = {p, q} by ext v; simp]
      exact Finset.card_pair_eq_two_iff.2 hpq
  have h2 : ∀ v : V, (F.filter (fun e => v ∈ e)).card = 1 := by
    intro v
    obtain ⟨e, ⟨he, hv⟩, hu⟩ := hF.2 v
    rw [Finset.card_eq_one]
    refine ⟨e, Finset.ext fun e' => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hu e' h, fun h => by rw [h]; exact ⟨he, hv⟩⟩
  calc F.card * 2 = ∑ e ∈ F, (Finset.univ.filter (fun v => v ∈ e)).card := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    _ = ∑ v : V, (F.filter (fun e => v ∈ e)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ = Fintype.card V := by
        rw [Finset.sum_congr rfl (fun v _ => h2 v), Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_univ]

/-- Any two distinct vertices of a 3-cycle are joined by one of its edges. -/
theorem triangle_edge {c1 c2 c3 p q : V} (hp : p ∈ [c1, c2, c3]) (hq : q ∈ [c1, c2, c3])
    (hpq : p ≠ q) : s(p, q) ∈ cycleEdges [c1, c2, c3] := by
  rw [cycleEdges_cons]
  simp at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | simp

theorem cycleEdges_four (p q r w : V) :
    cycleEdges [p, q, r, w] = [s(p, q), s(q, r), s(r, w), s(w, p)] := by
  rw [cycleEdges_cons]; rfl

/-- A nodup list of `|U| - 1` vertices misses exactly one vertex `z`. -/
theorem exists_miss [Fintype V] {H : List V} (hnd : H.Nodup)
    (hlen : H.length + 1 = Fintype.card V) : ∃ z, z ∉ H ∧ ∀ u, u ≠ z → u ∈ H := by
  have hcard : H.toFinset.card = H.length := List.toFinset_card_of_nodup hnd
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
    by_contra hall
    push Not at hall
    have h1 : (Finset.univ : Finset V) ⊆ H.toFinset := fun u _ => List.mem_toFinset.2 (hall u)
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, hcard] at h2
    omega
  refine ⟨z, hz, fun u hu => ?_⟩
  have hsub : H.toFinset ⊆ Finset.univ.erase z := fun v hv =>
    Finset.mem_erase.2 ⟨fun h => hz (by rw [← h]; exact List.mem_toFinset.1 hv),
      Finset.mem_univ _⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]; omega)
  have h3 : u ∈ H.toFinset := by rw [heq]; exact Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩
  exact List.mem_toFinset.1 h3

/-! ## The new vertices and `D₁` -/

variable {U : Type*} [DecidableEq U]

/-- V's `D₁`: the 4-cycles `(∞₁, u, ∞₂, v)` for consecutive pairs `u, v` of `t`; with `t` of
even length this decomposes `K_{{∞₁,∞₂}, t}`. -/
def quads : List U → List (List (U ⊕ Bool))
  | u :: v :: r => [Sum.inr false, Sum.inl u, Sum.inr true, Sum.inl v] :: quads r
  | _ => []

theorem quads_isCycle : ∀ (t : List U), t.Nodup → ∀ c ∈ quads t, IsCycleList c
  | [], _, c, hc => by cases hc
  | [_], _, c, hc => by cases hc
  | u :: v :: r, ht, c, hc => by
    rw [show quads (u :: v :: r) = _ :: quads r from rfl, List.mem_cons] at hc
    rcases hc with rfl | hc
    · have huv : u ≠ v := by rintro rfl; simp at ht
      exact isCycleList_iff.2 ⟨by simp [huv], by simp⟩
    · exact quads_isCycle r (List.nodup_cons.1 (List.nodup_cons.1 ht).2).2 c hc

theorem quads_mem : ∀ (t : List U), t.length % 2 = 0 → ∀ v ∈ t,
    s(Sum.inr false, Sum.inl v) ∈ edgesOf (quads t) ∧
      s(Sum.inr true, Sum.inl v) ∈ edgesOf (quads t)
  | [], _, v, hv => by simp at hv
  | [_], h, _, _ => by simp at h
  | u :: w :: r, h, v, hv => by
    rw [show quads (u :: w :: r) = _ :: quads r from rfl, edgesOf_cons, cycleEdges_four]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · constructor <;> simp
    · constructor <;> simp
    · have := quads_mem r (by simp only [List.length_cons] at h; omega) v hv
      exact ⟨List.mem_append_right _ this.1, List.mem_append_right _ this.2⟩

theorem quads_lengths : ∀ (t : List U), t.length % 2 = 0 →
    (quads t).map List.length = List.replicate (t.length / 2) 4
  | [], _ => by rw [show quads ([] : List U) = [] from rfl]; simp
  | [_], h => by simp at h
  | u :: w :: r, h => by
    rw [show quads (u :: w :: r) = _ :: quads r from rfl, List.map_cons,
      quads_lengths r (by simp only [List.length_cons] at h; omega),
      show (u :: w :: r).length / 2 = r.length / 2 + 1 by simp only [List.length_cons]; omega]
    rfl

/-- `H' = (H - [x,y]) ∪ [x, ∞₁, z, ∞₂, y]` for `H = (x, y, t...)`, written from `y`. -/
theorem cycleEdges_H' (x y z : U) (t : List U) :
    cycleEdges (Sum.inl y ::
        (t.map Sum.inl ++ [Sum.inl x, Sum.inr false, Sum.inl z, Sum.inr true])) =
      (pe (y :: (t ++ [x]))).map (Sym2.map Sum.inl) ++
        [s(Sum.inl x, Sum.inr false), s(Sum.inr false, Sum.inl z), s(Sum.inl z, Sum.inr true),
          s(Sum.inr true, Sum.inl y)] := by
  rw [cycleEdges_cons,
    show (Sum.inl y :: ((t.map Sum.inl ++ [Sum.inl x, Sum.inr false, Sum.inl z, Sum.inr true]) ++
        [Sum.inl y]) : List (U ⊕ Bool)) =
      (y :: t).map Sum.inl ++ Sum.inl x :: [Sum.inr false, Sum.inl z, Sum.inr true, Sum.inl y]
      by simp,
    pe_append,
    show ((y :: t).map Sum.inl ++ [Sum.inl x] : List (U ⊕ Bool)) =
      (y :: (t ++ [x])).map Sum.inl by simp,
    pe_map_to]
  rfl

theorem cycleEdges_xy (x y : U) (t : List U) :
    cycleEdges (x :: y :: t) = s(x, y) :: pe (y :: (t ++ [x])) := by
  rw [cycleEdges_cons]; rfl

/-- `H'` is a cycle. -/
theorem isCycle_H' {x y z : U} {t : List U} (hxy : x ≠ y) (hxt : x ∉ t) (hyt : y ∉ t)
    (ht : t.Nodup) (hzx : z ≠ x) (hzy : z ≠ y) (hzt : z ∉ t) :
    IsCycleList (Sum.inl y ::
        (t.map Sum.inl ++ [Sum.inl x, Sum.inr false, Sum.inl z, Sum.inr true])) := by
  refine isCycleList_iff.2 ⟨?_, by simp⟩
  refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨ht.map Sum.inl_injective, ?_, ?_⟩⟩
  · simp [hyt, Ne.symm hxy, Ne.symm hzy]
  · simp [Ne.symm hzx]
  · intro p hp q hq hpq
    subst hpq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    simp at hq
    rcases hq with rfl | rfl
    · exact hxt hu
    · exact hzt hu

/-! ## V Lemma 37: `n` odd -/

section Steps

variable [Fintype U]

/-- V Lemma 37, the construction: from a decomposition `H :: D0` of `K_U` (`|U| = n - 2`,
`n = 2i + 7`, `H = (x, y, t...)` an `(n-3)`-cycle) to one of `K_{U ⊕ Bool}` with lengths
`(n, 4, M, 4^{(n-5)/2})`. -/
theorem odd_step {M : List ℕ} {i : ℕ} (hU : Fintype.card U = 2 * i + 5) {x y : U}
    {t : List U} {D0 : List (List U)} (hD : IsDecomp (completeEdges U) ((x :: y :: t) :: D0))
    (hH : (x :: y :: t).length = 2 * i + 4) (hM : D0.map List.length = M) :
    ∃ cs : List (List (U ⊕ Bool)), IsDecomp (completeEdges (U ⊕ Bool)) cs ∧
      cs.map List.length = (2 * i + 7) :: 4 :: (M ++ List.replicate (i + 1) 4) := by
  have hHc : IsCycleList (x :: y :: t) := hD.isCycle _ (List.mem_cons_self ..)
  have htl : t.length = 2 * i + 2 := by simp only [List.length_cons] at hH; omega
  obtain ⟨z, hz, hall⟩ := exists_miss (isCycleList_iff.1 hHc).1 (by rw [hH, hU])
  have hnd := (isCycleList_iff.1 hHc).1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hz
  obtain ⟨⟨hxy, hxt⟩, hyt, ht⟩ := hnd
  obtain ⟨hzx, hzy, hzt⟩ := hz
  obtain ⟨H', hH'⟩ : ∃ H' : List (U ⊕ Bool), H' = Sum.inl y ::
      (t.map Sum.inl ++ [Sum.inl x, Sum.inr false, Sum.inl z, Sum.inr true]) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : List (U ⊕ Bool),
      Q = [Sum.inr false, Sum.inl y, Sum.inl x, Sum.inr true] := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Bool)),
      cs = H' :: Q :: (D0.map (List.map Sum.inl) ++ quads t) := ⟨_, rfl⟩
  have hH'm : H' ∈ cs := by rw [hcs]; exact List.mem_cons_self ..
  have hQm : Q ∈ cs := by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hD0m : ∀ c ∈ D0, c.map Sum.inl ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)))
  have hqm : ∀ c ∈ quads t, c ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  have edge : ∀ c ∈ cs, ∀ e ∈ cycleEdges c, e ∈ edgesOf cs :=
    fun c hc e he => mem_edgesOf.2 ⟨c, hc, he⟩
  have hH'e := cycleEdges_H' x y z t
  rw [← hH'] at hH'e
  have hQe : cycleEdges Q = [s(Sum.inr false, Sum.inl y), s(Sum.inl y, Sum.inl x),
      s(Sum.inl x, Sum.inr true), s(Sum.inr true, Sum.inr false)] := by
    rw [hQ, cycleEdges_four]
  -- cycles
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs] at hc
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with h | h | ⟨c0, hc0, rfl⟩ | hc
    · rw [h, hH']; exact isCycle_H' hxy hxt hyt ht hzx hzy hzt
    · rw [h, hQ]; exact isCycleList_iff.2 ⟨by simp [Ne.symm hxy], by simp⟩
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ hc0)).map Sum.inl_injective
    · exact quads_isCycle t ht c hc
  -- edges at ∞₁, ∞₂
  have hmix : ∀ (u : U) (c : Bool), s(Sum.inl u, Sum.inr c) ∈ edgesOf cs := by
    intro u c
    by_cases huz : u = z
    · subst huz
      cases c <;> exact edge H' hH'm _ (by rw [hH'e]; simp)
    have hu := hall u huz
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · cases c
      · exact edge H' hH'm _ (by rw [hH'e]; simp)
      · exact edge Q hQm _ (by rw [hQe]; simp)
    · cases c
      · exact edge Q hQm _ (by rw [hQe]; simp)
      · exact edge H' hH'm _ (by rw [hH'e]; simp)
    · obtain ⟨h1, h2⟩ := quads_mem t (by omega) u hu
      cases c
      · obtain ⟨c', hc', he'⟩ := mem_edgesOf.1 h1
        exact edge c' (hqm c' hc') _ (by rw [Sym2.eq_swap]; exact he')
      · obtain ⟨c', hc', he'⟩ := mem_edgesOf.1 h2
        exact edge c' (hqm c' hc') _ (by rw [Sym2.eq_swap]; exact he')
  -- every edge is covered
  have hcov : ∀ e ∈ completeEdges (U ⊕ Bool), e ∈ edgesOf cs := by
    intro e he
    rw [mem_completeEdges] at he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | c <;> rcases q with v | d
      · have huv : u ≠ v := by rintro rfl; exact he (Sym2.mk_isDiag_iff.2 rfl)
        have h1 : s(u, v) ∈ edgesOf ((x :: y :: t) :: D0) :=
          hD.cover _ (mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)))
        rw [edgesOf_cons, List.mem_append] at h1
        rcases h1 with h1 | h1
        · rw [cycleEdges_xy, List.mem_cons] at h1
          rcases h1 with h1 | h1
          · refine edge Q hQm _ ?_
            rw [hQe, show s(Sum.inl u, Sum.inl v) = Sym2.map Sum.inl s(u, v) from rfl, h1]
            simp [Sym2.map_mk]
          · refine edge H' hH'm _ ?_
            rw [hH'e]
            exact List.mem_append_left _ (List.mem_map.2 ⟨_, h1, rfl⟩)
        · obtain ⟨c0, hc0, he0⟩ := mem_edgesOf.1 h1
          refine edge _ (hD0m c0 hc0) _ ?_
          rw [cycleEdges_map]
          exact List.mem_map.2 ⟨_, he0, rfl⟩
      · exact hmix u d
      · rw [Sym2.eq_swap]; exact hmix v c
      · cases c <;> cases d
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
        · exact edge Q hQm _ (by rw [hQe]; simp)
        · exact edge Q hQm _ (by rw [hQe]; simp)
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he
  -- lengths
  have hq := quads_lengths t (by omega)
  rw [htl, show (2 * i + 2) / 2 = i + 1 by omega] at hq
  have hH'len : H'.length = 2 * i + 7 := by
    rw [hH']
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega
  have hlens : cs.map List.length = (2 * i + 7) :: 4 :: (M ++ List.replicate (i + 1) 4) := by
    rw [hcs, List.map_cons, List.map_cons, List.map_append, map_length_map, hM, hq, hH'len, hQ]
    rfl
  have hDsum := hD.sum_length
  rw [List.map_cons, List.sum_cons, hM, hH, card_completeEdges, hU,
    choose_two_eq (m := 2 * i + 5) (k := 2 * i * i + 9 * i + 10)
      (by rw [show 2 * i + 5 - 1 = 2 * i + 4 by omega]; ring)] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Bool)).card := by
    rw [hlens, card_completeEdges, Fintype.card_sum, Fintype.card_bool, hU,
      choose_two_eq (m := 2 * i + 5 + 2) (k := 2 * i * i + 13 * i + 21)
        (by rw [show 2 * i + 5 + 2 - 1 = 2 * i + 6 by omega]; ring)]
    simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    linarith
  exact ⟨cs, isDecomp_of_cover hcyc hcov hsum, hlens⟩

/-- `I + ∞₁∞₂`: a 1-factor of `K_U` plus the edge `∞₁∞₂` is a 1-factor of `K_{U ⊕ Bool}`. -/
theorem isOneFactor_extend {F : Finset (Sym2 U)} (hF : IsOneFactor F) :
    IsOneFactor (insert (s(Sum.inr false, Sum.inr true) : Sym2 (U ⊕ Bool))
      (F.image (Sym2.map (Sum.inl : U → U ⊕ Bool)))) := by
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · rcases Finset.mem_insert.1 he with rfl | he
    · simp
    · obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 he
      rw [Sym2.isDiag_map Sum.inl_injective]
      exact hF.1 e0 he0
  · rcases v with u | c
    · obtain ⟨e0, ⟨he0, hu0⟩, huniq⟩ := hF.2 u
      refine ⟨Sym2.map Sum.inl e0, ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he0),
        Sym2.mem_map.2 ⟨u, hu0, rfl⟩⟩, ?_⟩
      rintro e ⟨he, hue⟩
      rcases Finset.mem_insert.1 he with rfl | he
      · simp at hue
      · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨u', hu', hu'eq⟩ := Sym2.mem_map.1 hue
        cases Sum.inl_injective hu'eq
        rw [huniq e1 ⟨he1, hu'⟩]
    · refine ⟨s(Sum.inr false, Sum.inr true), ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
      · cases c <;> simp
      · rintro e ⟨he, hce⟩
        rcases Finset.mem_insert.1 he with rfl | he
        · rfl
        · obtain ⟨e1, -, rfl⟩ := Finset.mem_image.1 he
          obtain ⟨u', -, hu'eq⟩ := Sym2.mem_map.1 hce
          exact absurd hu'eq Sum.inl_ne_inr

/-- V Lemma 38, the construction: from `{F} ∪ (H :: C :: D0)` decomposing `K_U` (`|U| = n - 2`,
`n = 2i + 8`, `H` an `(n-3)`-cycle, `C` a 3-cycle) to `{F'} ∪ cs` decomposing `K_{U ⊕ Bool}` with
lengths `(n, 4, 4, M, 4^{(n-6)/2})`. -/
theorem even_step {M : List ℕ} {i : ℕ} (hU : Fintype.card U = 2 * i + 6)
    {F : Finset (Sym2 U)} (hF : IsOneFactor F) {H C : List U} {D0 : List (List U)}
    (hD : IsDecomp (completeEdges U \ F) (H :: C :: D0))
    (hH : H.length = 2 * i + 5) (hC : C.length = 3) (hM : D0.map List.length = M) :
    ∃ (F' : Finset (Sym2 (U ⊕ Bool))) (cs : List (List (U ⊕ Bool))), IsOneFactor F' ∧
      IsDecomp (completeEdges (U ⊕ Bool) \ F') cs ∧
      cs.map List.length = (2 * i + 8) :: 4 :: 4 :: (M ++ List.replicate (i + 1) 4) := by
  have hHc : IsCycleList H := hD.isCycle _ (List.mem_cons_self ..)
  have hCc : IsCycleList C := hD.isCycle _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨z, hzH, hall⟩ := exists_miss (isCycleList_iff.1 hHc).1 (by rw [hH, hU])
  obtain ⟨c1, c2, c3, rfl⟩ := List.length_eq_three.1 hC
  have hCnd := (isCycleList_iff.1 hCc).1
  have h12 : c1 ≠ c2 := by rintro rfl; simp at hCnd
  have h13 : c1 ≠ c3 := by rintro rfl; simp at hCnd
  have h23 : c2 ≠ c3 := by rintro rfl; simp at hCnd
  -- w, x ∈ C ∩ H distinct, u' the third vertex of C
  obtain ⟨x, w, u', hxw, hxu, hwu, hxz, hwz, hxC, hwC, hCx⟩ : ∃ x w u' : U, x ≠ w ∧ x ≠ u' ∧
      w ≠ u' ∧ x ≠ z ∧ w ≠ z ∧ x ∈ [c1, c2, c3] ∧ w ∈ [c1, c2, c3] ∧
      ∀ c ∈ [c1, c2, c3], c = x ∨ c = w ∨ c = u' := by
    by_cases h1 : c1 = z
    · exact ⟨c2, c3, c1, h23, Ne.symm h12, Ne.symm h13, fun h => h12 (h1.trans h.symm),
        fun h => h13 (h1.trans h.symm), by simp, by simp, by simp⟩
    · by_cases h2 : c2 = z
      · exact ⟨c1, c3, c2, h13, h12, Ne.symm h23, h1, fun h => h23 (h2.trans h.symm),
          by simp, by simp, by simp⟩
      · exact ⟨c1, c2, c3, h12, h13, h23, h1, h2, by simp, by simp, by simp⟩
  -- rotate H to (x, y, t...)
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem (hall x hxz)
  obtain ⟨y, t, hyt⟩ : ∃ y t, l2 ++ l1 = y :: t := by
    cases h : l2 ++ l1 with
    | nil =>
      have h0 := congrArg List.length h
      have hl : H.length = l1.length + (l2.length + 1) := by
        rw [hsplit, List.length_append, List.length_cons]
      rw [List.length_append, List.length_nil] at h0
      omega
    | cons y t => exact ⟨y, t, rfl⟩
  have hrot : H.rotate l1.length = x :: y :: t := by
    rw [hsplit, List.rotate_append_length_eq, List.cons_append, hyt]
  have hrnd : (x :: y :: t).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.2 (isCycleList_iff.1 hHc).1
  have hrlen : (x :: y :: t).length = 2 * i + 5 := by rw [← hrot, List.length_rotate, hH]
  have hrmem : ∀ u, u ∈ H ↔ u ∈ x :: y :: t := fun u => by rw [← hrot, List.mem_rotate]
  have hrE : (cycleEdges (x :: y :: t)).Perm (cycleEdges H) := by
    rw [← hrot]; exact cycleEdges_rotate H l1.length
  have htl : t.length = 2 * i + 3 := by simp only [List.length_cons] at hrlen; omega
  have hz : z ∉ x :: y :: t := fun h => hzH ((hrmem z).2 h)
  have hallr : ∀ u, u ≠ z → u = x ∨ u = y ∨ u ∈ t := fun u hu => by
    have := (hrmem u).1 (hall u hu)
    simpa using this
  simp only [List.nodup_cons, List.mem_cons, not_or] at hrnd hz
  obtain ⟨⟨hxy, hxt⟩, hyt', ht⟩ := hrnd
  obtain ⟨hzx, hzy, hzt⟩ := hz
  have hyw : y ≠ w := by
    intro h
    have h1 : s(x, w) ∈ cycleEdges H := by
      refine hrE.mem_iff.1 ?_
      rw [← h, cycleEdges_xy]
      exact List.mem_cons_self ..
    have h2 : s(x, w) ∈ cycleEdges [c1, c2, c3] := triangle_edge hxC hwC hxw
    have hnd := hD.nodup
    rw [edgesOf_cons, edgesOf_cons, List.nodup_append] at hnd
    exact hnd.2.2 _ h1 _ (List.mem_append_left _ h2) rfl
  have hwt : w ∈ t := by
    rcases hallr w hwz with h | h | h
    · exact absurd h.symm hxw
    · exact absurd h.symm hyw
    · exact h
  have hSnd : (t.erase w).Nodup := ht.sublist (List.erase_sublist ..)
  have hSlen : (t.erase w).length = 2 * i + 2 := by
    rw [List.length_erase_of_mem hwt, htl]; omega
  -- the new 1-factor and cycles
  obtain ⟨F', hF'⟩ : ∃ F' : Finset (Sym2 (U ⊕ Bool)),
      F' = insert s(Sum.inr false, Sum.inr true) (F.image (Sym2.map Sum.inl)) := ⟨_, rfl⟩
  have hF'1 : IsOneFactor F' := by rw [hF']; exact isOneFactor_extend hF
  obtain ⟨H', hH'⟩ : ∃ H' : List (U ⊕ Bool), H' = Sum.inl y ::
      (t.map Sum.inl ++ [Sum.inl x, Sum.inr false, Sum.inl z, Sum.inr true]) := ⟨_, rfl⟩
  obtain ⟨Q1, hQ1⟩ : ∃ Q : List (U ⊕ Bool),
      Q = [Sum.inr false, Sum.inl y, Sum.inl x, Sum.inl w] := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q : List (U ⊕ Bool),
      Q = [Sum.inr true, Sum.inl x, Sum.inl u', Sum.inl w] := ⟨_, rfl⟩
  obtain ⟨cs, hcs⟩ : ∃ cs : List (List (U ⊕ Bool)),
      cs = H' :: Q1 :: Q2 :: (D0.map (List.map Sum.inl) ++ quads (t.erase w)) := ⟨_, rfl⟩
  have hH'm : H' ∈ cs := by rw [hcs]; exact List.mem_cons_self ..
  have hQ1m : Q1 ∈ cs := by rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hQ2m : Q2 ∈ cs := by
    rw [hcs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hD0m : ∀ c ∈ D0, c.map Sum.inl ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))))
  have hqm : ∀ c ∈ quads (t.erase w), c ∈ cs := fun c hc => by
    rw [hcs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ hc)))
  have edge : ∀ c ∈ cs, ∀ e ∈ cycleEdges c, e ∈ edgesOf cs :=
    fun c hc e he => mem_edgesOf.2 ⟨c, hc, he⟩
  have hH'e := cycleEdges_H' x y z t
  rw [← hH'] at hH'e
  have hQ1e : cycleEdges Q1 = [s(Sum.inr false, Sum.inl y), s(Sum.inl y, Sum.inl x),
      s(Sum.inl x, Sum.inl w), s(Sum.inl w, Sum.inr false)] := by
    rw [hQ1, cycleEdges_four]
  have hQ2e : cycleEdges Q2 = [s(Sum.inr true, Sum.inl x), s(Sum.inl x, Sum.inl u'),
      s(Sum.inl u', Sum.inl w), s(Sum.inl w, Sum.inr true)] := by
    rw [hQ2, cycleEdges_four]
  -- cycles
  have hcyc : ∀ c ∈ cs, IsCycleList c := by
    intro c hc
    rw [hcs] at hc
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hc
    rcases hc with h | h | h | ⟨c0, hc0, rfl⟩ | hc
    · rw [h, hH']; exact isCycle_H' hxy hxt hyt' ht hzx hzy hzt
    · rw [h, hQ1]; exact isCycleList_iff.2 ⟨by simp [Ne.symm hxy, hyw, hxw], by simp⟩
    · rw [h, hQ2]; exact isCycleList_iff.2 ⟨by simp [hxu, hxw, Ne.symm hwu], by simp⟩
    · exact (hD.isCycle c0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc0))).map
        Sum.inl_injective
    · exact quads_isCycle _ hSnd c hc
  -- edges inside C
  have hpair : ∀ p q : U, (p = x ∨ p = w ∨ p = u') → (q = x ∨ q = w ∨ q = u') → p ≠ q →
      s(Sum.inl p, Sum.inl q) ∈ edgesOf cs := by
    have e1 : s(Sum.inl x, Sum.inl w) ∈ edgesOf cs := edge Q1 hQ1m _ (by rw [hQ1e]; simp)
    have e2 : s(Sum.inl x, Sum.inl u') ∈ edgesOf cs := edge Q2 hQ2m _ (by rw [hQ2e]; simp)
    have e3 : s(Sum.inl u', Sum.inl w) ∈ edgesOf cs := edge Q2 hQ2m _ (by rw [hQ2e]; simp)
    rintro p q (rfl | rfl | rfl) (rfl | rfl | rfl) hpq
    all_goals first | exact absurd rfl hpq | assumption | (rw [Sym2.eq_swap]; assumption)
  -- edges at ∞₁, ∞₂
  have hmix : ∀ (u : U) (c : Bool), s(Sum.inl u, Sum.inr c) ∈ edgesOf cs := by
    intro u c
    by_cases huz : u = z
    · subst huz
      cases c <;> exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases hux : u = x
    · subst hux
      cases c
      · exact edge H' hH'm _ (by rw [hH'e]; simp)
      · exact edge Q2 hQ2m _ (by rw [hQ2e]; simp)
    by_cases huy : u = y
    · subst huy
      cases c
      · exact edge Q1 hQ1m _ (by rw [hQ1e]; simp)
      · exact edge H' hH'm _ (by rw [hH'e]; simp)
    by_cases huw : u = w
    · subst huw
      cases c
      · exact edge Q1 hQ1m _ (by rw [hQ1e]; simp)
      · exact edge Q2 hQ2m _ (by rw [hQ2e]; simp)
    have hut : u ∈ t := by
      rcases hallr u huz with h | h | h
      · exact absurd h hux
      · exact absurd h huy
      · exact h
    have huS : u ∈ t.erase w := (List.mem_erase_of_ne huw).2 hut
    obtain ⟨h1, h2⟩ := quads_mem (t.erase w) (by omega) u huS
    cases c
    · obtain ⟨c', hc', he'⟩ := mem_edgesOf.1 h1
      exact edge c' (hqm c' hc') _ (by rw [Sym2.eq_swap]; exact he')
    · obtain ⟨c', hc', he'⟩ := mem_edgesOf.1 h2
      exact edge c' (hqm c' hc') _ (by rw [Sym2.eq_swap]; exact he')
  -- every edge off F' is covered
  have hcov : ∀ e ∈ completeEdges (U ⊕ Bool) \ F', e ∈ edgesOf cs := by
    intro e he
    rw [Finset.mem_sdiff, mem_completeEdges] at he
    obtain ⟨hdiag, hnF⟩ := he
    induction e using Sym2.ind with
    | h p q =>
      rcases p with u | c <;> rcases q with v | d
      · have huv : u ≠ v := by rintro rfl; exact hdiag (Sym2.mk_isDiag_iff.2 rfl)
        have hnF0 : s(u, v) ∉ F := fun h => hnF (by
          rw [hF']; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))
        have h1 : s(u, v) ∈ edgesOf (H :: [c1, c2, c3] :: D0) :=
          hD.cover _ (Finset.mem_sdiff.2
            ⟨mem_completeEdges.2 (fun h => huv (Sym2.mk_isDiag_iff.1 h)), hnF0⟩)
        rw [edgesOf_cons, edgesOf_cons, List.mem_append, List.mem_append] at h1
        rcases h1 with h1 | h1 | h1
        · have h1' := hrE.mem_iff.2 h1
          rw [cycleEdges_xy, List.mem_cons] at h1'
          rcases h1' with h1' | h1'
          · refine edge Q1 hQ1m _ ?_
            rw [hQ1e, show s(Sum.inl u, Sum.inl v) = Sym2.map Sum.inl s(u, v) from rfl, h1']
            simp [Sym2.map_mk]
          · refine edge H' hH'm _ ?_
            rw [hH'e]
            exact List.mem_append_left _ (List.mem_map.2 ⟨_, h1', rfl⟩)
        · exact hpair u v (hCx u (mem_of_mem_cycleEdges h1 (Sym2.mem_mk_left u v)))
            (hCx v (mem_of_mem_cycleEdges h1 (Sym2.mem_mk_right u v))) huv
        · obtain ⟨c0, hc0, he0⟩ := mem_edgesOf.1 h1
          refine edge _ (hD0m c0 hc0) _ ?_
          rw [cycleEdges_map]
          exact List.mem_map.2 ⟨_, he0, rfl⟩
      · exact hmix u d
      · rw [Sym2.eq_swap]; exact hmix v c
      · cases c <;> cases d
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
        · exact (hnF (by rw [hF']; exact Finset.mem_insert_self _ _)).elim
        · exact (hnF (by rw [hF', Sym2.eq_swap]; exact Finset.mem_insert_self _ _)).elim
        · exact absurd (Sym2.mk_isDiag_iff.2 rfl) hdiag
  -- lengths
  have hq := quads_lengths (t.erase w) (by omega)
  rw [hSlen, show (2 * i + 2) / 2 = i + 1 by omega] at hq
  have hH'len : H'.length = 2 * i + 8 := by
    rw [hH']
    simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega
  have hlens : cs.map List.length =
      (2 * i + 8) :: 4 :: 4 :: (M ++ List.replicate (i + 1) 4) := by
    rw [hcs, List.map_cons, List.map_cons, List.map_cons, List.map_append, map_length_map, hM,
      hq, hH'len, hQ1, hQ2]
    rfl
  -- edge counts
  have hsubU : F ⊆ completeEdges U := fun e he => mem_completeEdges.2 (hF.1 e he)
  have hsubW : F' ⊆ completeEdges (U ⊕ Bool) := fun e he => mem_completeEdges.2 (hF'1.1 e he)
  have hcU : (completeEdges U \ F).card + F.card = (completeEdges U).card := by
    rw [Finset.card_sdiff_of_subset hsubU]; have := Finset.card_le_card hsubU; omega
  have hcW : (completeEdges (U ⊕ Bool) \ F').card + F'.card =
      (completeEdges (U ⊕ Bool)).card := by
    rw [Finset.card_sdiff_of_subset hsubW]; have := Finset.card_le_card hsubW; omega
  have hF2 : F.card * 2 = 2 * i + 6 := by rw [card_oneFactor_mul_two hF, hU]
  have hF'c : F'.card = F.card + 1 := by
    have hnot : s(Sum.inr false, Sum.inr true) ∉ F.image (Sym2.map Sum.inl) := by
      intro h
      obtain ⟨e0, -, he0⟩ := Finset.mem_image.1 h
      have h1 : (Sum.inr false : U ⊕ Bool) ∈ Sym2.map Sum.inl e0 := by
        rw [he0]; exact Sym2.mem_mk_left _ _
      obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 h1
      exact Sum.inl_ne_inr ha
    rw [hF', Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
  rw [card_completeEdges, hU, choose_two_eq (m := 2 * i + 6) (k := 2 * i * i + 11 * i + 15)
      (by rw [show 2 * i + 6 - 1 = 2 * i + 5 by omega]; ring)] at hcU
  rw [card_completeEdges, Fintype.card_sum, Fintype.card_bool, hU,
    choose_two_eq (m := 2 * i + 6 + 2) (k := 2 * i * i + 15 * i + 28)
      (by rw [show 2 * i + 6 + 2 - 1 = 2 * i + 7 by omega]; ring)] at hcW
  have hDsum := hD.sum_length
  rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hM, hH,
    show [c1, c2, c3].length = 3 from rfl] at hDsum
  have hsum : (cs.map List.length).sum = (completeEdges (U ⊕ Bool) \ F').card := by
    rw [hlens]
    simp only [List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul]
    linarith
  exact ⟨F', cs, hF'1, isDecomp_of_cover hcyc hcov hsum, hlens⟩

end Steps

/-! ## The lemmas as V states them -/

/-- In an `n`-ancestor list `(M, 4^k, n)` with `k ≥ 1` and `ν_n(M) = 0`, every entry of `M` is at
most `n - 3` (V: "it follows from (5) in the definition of ancestor lists"). -/
theorem entries_le {n k : ℕ} {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate k 4 ++ [n]))
    (hM : nu n M = 0) (hk : 0 < k) : ∀ m ∈ M, 3 ≤ m ∧ m + 3 ≤ n := by
  intro m hm
  have hL : ∀ a ∈ M, a ∈ M ++ List.replicate k 4 ++ [n] := fun a ha =>
    List.mem_append_left _ (List.mem_append_left _ ha)
  have hb := hA.1.1 m (hL m hm)
  refine ⟨hb.1, ?_⟩
  have hne : m ≠ n := fun h => (List.count_eq_zero.1 hM) (by rw [← h]; exact hm)
  have h4 : 0 < nu 4 (M ++ List.replicate k 4 ++ [n]) :=
    List.count_pos_iff.2
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_replicate.2 ⟨by omega, rfl⟩)))
  by_contra hc
  have hpos : 0 < nu m (M ++ List.replicate k 4 ++ [n]) := List.count_pos_iff.2 (hL m hm)
  have h1 : 1 ≤ nu (n - 2) (M ++ List.replicate k 4 ++ [n]) +
      nu (n - 1) (M ++ List.replicate k 4 ++ [n]) := by
    rcases (show m = n - 2 ∨ m = n - 1 by omega) with h | h <;> (rw [h] at hpos; omega)
  have := (hA.2.2.2.2.2.1 h1).1
  omega

/-- **V Lemma 37** (`nOddOneHamMany4s`). If `n` is odd, Theorem 1 holds below `n`, and
`(M, 4^{(n-3)/2}, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 4^{(n-3)/2}, n)`-decomposition. (V assumes `n ≥ 15` by Lemma 2; `n ≥ 7` suffices here.) -/
theorem nOddOneHamMany4s {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h7 : 7 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n - 3) / 2) 4 ++ [n])) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 3) / 2) 4 ++ [n]) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 7 := ⟨(n - 7) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  rw [show (2 * i + 7 - 3) / 2 = i + 2 by omega] at hA ⊢
  have hMle := entries_le hA hM (by omega)
  have hsum := hA.1.2
  rw [show (2 * i + 7 - 1) / 2 = i + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul,
    add_zero] at hsum
  have hadm : IsAdmissible (2 * i + 5) ((2 * i + 4) :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · rcases List.mem_cons.1 hm with rfl | hm
      · omega
      · have := hMle m hm; omega
    · rw [List.sum_cons, show (2 * i + 5 - 1) / 2 = i + 2 by omega]
      nlinarith
  obtain ⟨cs, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * i + 5)) (by omega) (Fintype.card_fin _) hadm).odd
      (by rw [Fintype.card_fin]; exact ⟨i + 2, by ring⟩)
  rcases cs with _ | ⟨H, D0⟩
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hD0⟩ := hlen
  obtain ⟨x, y, t, rfl⟩ : ∃ x y t, H = x :: y :: t := by
    rcases H with _ | ⟨x, _ | ⟨y, t⟩⟩
    · rw [List.length_nil] at hHlen; omega
    · rw [List.length_singleton] at hHlen; omega
    · exact ⟨x, y, t, rfl⟩
  obtain ⟨cs', hD', hlen'⟩ := odd_step (Fintype.card_fin _) hD hHlen hD0
  have hW : Fintype.card (Fin (2 * i + 5) ⊕ Bool) = 2 * i + 7 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  refine ((MDecomp.of_odd (by rw [hW]; exact ⟨i + 3, by ring⟩) hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)).of_perm ?_
  exact (List.perm_append_singleton _ _).symm.trans
    ((List.perm_middle.symm).append_right [2 * i + 7])

/-- **V Lemma 38** (`nEvenOneHamMany4s`). If `n` is even, Theorem 1 holds below `n`, and
`(M, 4^{(n-2)/2}, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 4^{(n-2)/2}, n)`-decomposition. (V assumes `n ≥ 16` by Lemma 2; `n ≥ 8` suffices here.) -/
theorem nEvenOneHamMany4s {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h8 : 8 ≤ n) {M : List ℕ}
    (hA : IsAncestor n (M ++ List.replicate ((n - 2) / 2) 4 ++ [n])) (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((n - 2) / 2) 4 ++ [n]) := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 2 * i + 8 := ⟨(n - 8) / 2, by have := Nat.even_iff.1 hn; omega⟩
  rw [show (2 * i + 8 - 2) / 2 = i + 3 by omega] at hA ⊢
  have hMle := entries_le hA hM (by omega)
  have hsum := hA.1.2
  rw [show (2 * i + 8 - 1) / 2 = i + 3 by omega] at hsum
  simp only [List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, smul_eq_mul,
    add_zero] at hsum
  have hadm : IsAdmissible (2 * i + 6) ((2 * i + 5) :: 3 :: M) := by
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [List.mem_cons] at hm
      rcases hm with rfl | rfl | hm
      · omega
      · omega
      · have := hMle m hm; omega
    · rw [List.sum_cons, List.sum_cons, show (2 * i + 6 - 1) / 2 = i + 2 by omega]
      nlinarith
  obtain ⟨F, cs, hF, hD, hlen⟩ :=
    (hIH.mdecomp (V := Fin (2 * i + 6)) (by omega) (Fintype.card_fin _) hadm).even
      (by rw [Fintype.card_fin]; exact ⟨i + 3, by ring⟩)
  rcases cs with _ | ⟨H, _ | ⟨C, D0⟩⟩
  · simp at hlen
  · simp at hlen
  simp only [List.map_cons, List.cons.injEq] at hlen
  obtain ⟨hHlen, hClen, hD0⟩ := hlen
  obtain ⟨F', cs', hF', hD', hlen'⟩ := even_step (Fintype.card_fin _) hF hD hHlen hClen hD0
  have hW : Fintype.card (Fin (2 * i + 6) ⊕ Bool) = 2 * i + 8 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  refine ((MDecomp.of_even (by rw [hW]; exact ⟨i + 4, by ring⟩) hF' hD' hlen').congr
    (Fintype.equivFinOfCardEq hW)).of_perm ?_
  exact (List.perm_append_singleton _ _).symm.trans
    ((((List.perm_middle).symm.cons 4).trans List.perm_middle.symm).append_right [2 * i + 8])

end Alspach.O4
