module

public import Alspach.EvenAsym
public import Alspach.AsymRed34
public import Alspach.EvenL34

@[expose] public section

/-!
# Even-order primitives for Asym 3.1-3.4 (Thm 4.1 even)

* `even_2_15_full`: the even-order proof of Asym 2.15, run on `EF.asym_2_15_full`
  (AsymEquitFull, namespace `EF`) so that it can be imported next to AsymTwoDeg4 / AsymRed31-34.
* `even_switch_spec`: `switch_spec` (AsymPath) for an even packing `{F} ∪ P`, by the same encoding
  (`enc F P` on `Option V`, then `decode`).
* `even_2_11`, `even_2_14`: the plain forms (from EvenAsym's `U`-local forms with `U = univ`).
* `oneFactor_card`, `evenLeave_card_eq'`, `even_split_decomp`, `GoalE`.
-/

namespace Alspach

namespace EvR

open EvEnc EF

section NotCut

variable {V : Type*} [DecidableEq V]

theorem notCut_up {L : Finset (Sym2 V)} {v : V} (h : NotCut L v) : NotCut (up L) (some v) := by
  intro K M hKM hsep
  have hK : ∀ e ∈ K, none ∉ e := fun e he =>
    none_not_mem_up (hKM ▸ Finset.mem_union_left _ he)
  have hM : ∀ e ∈ M, none ∉ e := fun e he =>
    none_not_mem_up (hKM ▸ Finset.mem_union_right _ he)
  have h1 : down K ∪ down M = L := by
    ext e
    rw [Finset.mem_union, mem_down, mem_down, ← Finset.mem_union, hKM, mem_up]
  rcases h _ _ h1 (fun e he f hf a hae haf => Option.some_injective V
      (hsep _ (mem_down.1 he) _ (mem_down.1 hf) (some a) (some_mem_map.2 hae)
        (some_mem_map.2 haf))) with h2 | h2
  · left
    intro e he hve
    obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem (hK e he)
    exact h2 e₀ (mem_down.2 he) (some_mem_map.1 hve)
  · right
    intro e he hve
    obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem (hM e he)
    exact h2 e₀ (mem_down.2 he) (some_mem_map.1 hve)

theorem up_insert (e : Sym2 V) (T : Finset (Sym2 V)) :
    up (insert e T) = insert (Sym2.map some e) (up T) := Finset.image_insert _ _ _

theorem up_singleton (e : Sym2 V) : up {e} = {Sym2.map some e} := Finset.image_singleton _ _

theorem up_symmDiff (L T : Finset (Sym2 V)) : up (symmDiff L T) = symmDiff (up L) (up T) := by
  ext x
  by_cases hn : none ∈ x
  · constructor
    · intro h
      exact absurd hn (none_not_mem_up h)
    · intro h
      rcases Finset.mem_symmDiff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd hn (none_not_mem_up h1)
      · exact absurd hn (none_not_mem_up h1)
  · obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem hn
    rw [mem_up, Finset.mem_symmDiff, Finset.mem_symmDiff, mem_up, mem_up]

end NotCut

section Main

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)} {P : List (List V)}

/-- **Asym Lemma 2.15 in full (V Lemma 25), `n` even.** If `deg_L(u) + 2 ≤ deg_L(v)` in the
leave `L` of the even packing `{F} ∪ P`, there are `F'`, `P'` and leave neighbours `y ≠ z` of `v`
(not of `u`) such that `{F'} ∪ P'` is an even packing with the lengths of `P`, equivalent to
`{F} ∪ P` off `{u, v}`, with leave `L ∆ {uy, vy, uz, vz}`; `deg(u)` goes up by 2, `deg(v)` down by
2, the other degrees stay; and (i) if `uv ∈ L`, (ii) if `deg_L(u) = 0` and `v` is not a cut-vertex
of `L`, the number of non-trivial components stays; (iii) if `deg_L(u) = 0` it stays or grows by
one. -/
theorem even_2_15_full (hP : IsEvenPacking F P) {u v : V}
    (hdeg : deg (evenLeave F P) u + 2 ≤ deg (evenLeave F P) v) :
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)) (y z : V), IsEvenPacking F' P' ∧
      P'.map List.length = P.map List.length ∧ EvenEquivOn {x | x ≠ u ∧ x ≠ v} F P F' P' ∧
      y ≠ z ∧ y ≠ u ∧ z ≠ u ∧ y ≠ v ∧ z ≠ v ∧
      s(v, y) ∈ evenLeave F P ∧ s(v, z) ∈ evenLeave F P ∧
      s(u, y) ∉ evenLeave F P ∧ s(u, z) ∉ evenLeave F P ∧
      evenLeave F' P' = symmDiff (evenLeave F P) {s(u, y), s(v, y), s(u, z), s(v, z)} ∧
      deg (evenLeave F' P') u = deg (evenLeave F P) u + 2 ∧
      deg (evenLeave F' P') v + 2 = deg (evenLeave F P) v ∧
      (∀ x, x ≠ u → x ≠ v → deg (evenLeave F' P') x = deg (evenLeave F P) x) ∧
      -- (i)
      (s(u, v) ∈ evenLeave F P → ∀ k, NComp (evenLeave F P) k → NComp (evenLeave F' P') k) ∧
      -- (ii)
      (deg (evenLeave F P) u = 0 → NotCut (evenLeave F P) v →
        ∀ k, NComp (evenLeave F P) k → NComp (evenLeave F' P') k) ∧
      -- (iii)
      (deg (evenLeave F P) u = 0 → ∀ k, NComp (evenLeave F P) k →
        NComp (evenLeave F' P') k ∨ NComp (evenLeave F' P') (k + 1)) := by
  have hL := leave_enc hP
  obtain ⟨R, y', z', hR, hlen, heq, hyz, hyu, hzu, hyv, hzv, hvy, hvz, huy, huz, hL', hd1, hd2,
    hd3, hi, hii, hiii⟩ := EF.asym_2_15_full (EvEnc.enc_packing hP) (u := some u) (v := some v)
      (by rw [hL, deg_up_some, deg_up_some]; exact hdeg)
  rw [hL] at hvy hvz huy huz hL' hd1 hd2 hd3 hi hii hiii
  rcases y' with _ | y
  · exact absurd (Sym2.mem_mk_right _ _) (none_not_mem_up hvy)
  rcases z' with _ | z
  · exact absurd (Sym2.mem_mk_right _ _) (none_not_mem_up hvz)
  have hS : (none : Option V) ∈ {x : Option V | x ≠ some u ∧ x ≠ some v} := by simp
  -- the new leave has no edge at `∞`
  have hT : up {s(u, y), s(v, y), s(u, z), s(v, z)} =
      {s(some u, some y), s(some v, some y), s(some u, some z), s(some v, some z)} := by
    simp only [up_insert, up_singleton, map_some_mk]
  have hL'' : leave (completeEdges (Option V)) R =
      up (symmDiff (evenLeave F P) {s(u, y), s(v, y), s(u, z), s(v, z)}) := by
    rw [hL', up_symmDiff, hT]
  have hcov : ∀ a : V, s(none, some a) ∈ edgesOf (R ++ []) := by
    intro a
    rw [List.append_nil]
    by_contra h
    have : s(none, some a) ∈ leave (completeEdges (Option V)) R :=
      mem_leave.2 ⟨mem_completeEdges.2 (by simp), h⟩
    rw [hL''] at this
    exact none_not_mem_up this (Sym2.mem_mk_left _ _)
  obtain ⟨P', hF', hpack, hlen', hEq, hleave⟩ := decode (X := []) hP (by rw [List.append_nil]; exact hR)
    (by simp) hcov heq hS hlen
  simp only [List.map_nil, List.append_nil] at hpack hleave
  have hset : some ⁻¹' {x : Option V | x ≠ some u ∧ x ≠ some v} = {x | x ≠ u ∧ x ≠ v} := by
    ext x
    simp
  rw [hset] at hEq
  have hup : up (evenLeave (newF R) P') = leave (completeEdges (Option V)) R := by
    ext x
    constructor
    · intro h
      obtain ⟨e₀, he₀, rfl⟩ := mem_up_iff.1 h
      exact (hleave e₀).1 he₀
    · intro h
      have hn : none ∉ x := by
        rw [hL''] at h
        exact none_not_mem_up h
      obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem hn
      exact mem_up.2 ((hleave e₀).2 h)
  have hnew : evenLeave (newF R) P' =
      symmDiff (evenLeave F P) {s(u, y), s(v, y), s(u, z), s(v, z)} :=
    up_injective (hup.trans hL'')
  rw [← hup] at hd1 hd2 hd3 hi hii hiii
  refine ⟨newF R, P', y, z, ⟨hF', hpack⟩, hlen', hEq, fun h => hyz (by rw [h]),
    fun h => hyu (by rw [h]), fun h => hzu (by rw [h]), fun h => hyv (by rw [h]),
    fun h => hzv (by rw [h]),
    (mem_up (e := s(v, y))).1 hvy, (mem_up (e := s(v, z))).1 hvz,
    fun h => huy ((mem_up (e := s(u, y))).2 h), fun h => huz ((mem_up (e := s(u, z))).2 h), hnew,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← deg_up_some, ← deg_up_some (evenLeave F P)]
    exact hd1
  · rw [← deg_up_some, ← deg_up_some (evenLeave F P)]
    exact hd2
  · intro x hxu hxv
    rw [← deg_up_some, ← deg_up_some (evenLeave F P)]
    exact hd3 (some x) (fun h => hxu (Option.some_injective V h))
      (fun h => hxv (Option.some_injective V h))
  · intro huv k hk
    exact nComp_up.1 (hi ((mem_up (e := s(u, v))).2 huv) k (nComp_up.2 hk))
  · intro h0 hnc k hk
    exact nComp_up.1 (hii (by rw [deg_up_some]; exact h0) (notCut_up hnc) k (nComp_up.2 hk))
  · intro h0 k hk
    rcases hiii (by rw [deg_up_some]; exact h0) k (nComp_up.2 hk) with h | h
    · exact Or.inl (nComp_up.1 h)
    · exact Or.inr (nComp_up.1 h)

end Main

section Prim

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)} {P : List (List V)}

/-- `switch_spec` (AsymPath), `n` even: the `(α, β)`-switch with origin `u ∈ Z` on `{F} ∪ P`.
The terminus is returned as `t`. -/
theorem even_switch_spec {α β : V} (hαβ : α ≠ β) (hP : IsEvenPacking F P) {u : V}
    (hu : InZ (evenLeave F P) α β u) :
    ∃ (F' : Finset (Sym2 V)) (P' : List (List V)) (t : V), IsEvenPacking F' P' ∧
      P'.map List.length = P.map List.length ∧ EvenEquivOn {x | x ≠ α ∧ x ≠ β} F P F' P' ∧
      InZ (evenLeave F P) α β t ∧ t ≠ u ∧
      evenLeave F' P' = symmDiff (evenLeave F P) {s(α, u), s(β, u), s(α, t), s(β, t)} ∧
      ∀ w, w ≠ α → w ≠ β → deg (evenLeave F' P') w = deg (evenLeave F P) w := by
  have hL := leave_enc hP
  have hu' : InZ (leave (completeEdges (Option V)) (EvEnc.enc F P)) (some α) (some β) (some u) := by
    rw [hL]
    obtain ⟨h1, h2, h3⟩ := hu
    refine ⟨fun h => h1 (Option.some_injective V h), fun h => h2 (Option.some_injective V h), ?_⟩
    rw [← map_some_mk α u, ← map_some_mk β u, mem_up, mem_up]
    exact h3
  obtain ⟨R, hR, hlen, heq, hZt, htu, hL', hd⟩ :=
    switch_spec (fun h => hαβ (Option.some_injective V h)) (EvEnc.enc_packing hP) hu'
  obtain ⟨t', ht'⟩ : ∃ t', pairZ (some α) (some β) (EvEnc.enc F P) (some u) = t' := ⟨_, rfl⟩
  rw [ht'] at hZt htu hL'
  rw [hL] at hZt hL' hd
  rcases t' with _ | t
  · obtain ⟨-, -, hx⟩ := hZt
    rcases hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (Sym2.mem_mk_right _ _) (none_not_mem_up h)
    · exact absurd (Sym2.mem_mk_right _ _) (none_not_mem_up h)
  have hS : (none : Option V) ∈ {x : Option V | x ≠ some α ∧ x ≠ some β} := by simp
  have hT : up {s(α, u), s(β, u), s(α, t), s(β, t)} =
      {s(some α, some u), s(some β, some u), s(some α, some t), s(some β, some t)} := by
    simp only [up_insert, up_singleton, map_some_mk]
  have hL'' : leave (completeEdges (Option V)) R =
      up (symmDiff (evenLeave F P) {s(α, u), s(β, u), s(α, t), s(β, t)}) := by
    rw [hL', up_symmDiff, hT]
  have hcov : ∀ a : V, s(none, some a) ∈ edgesOf (R ++ []) := by
    intro a
    rw [List.append_nil]
    by_contra h
    have : s(none, some a) ∈ leave (completeEdges (Option V)) R :=
      mem_leave.2 ⟨mem_completeEdges.2 (by simp), h⟩
    rw [hL''] at this
    exact none_not_mem_up this (Sym2.mem_mk_left _ _)
  obtain ⟨P', hF', hpack, hlen', hEq, hleave⟩ := decode (X := []) hP
    (by rw [List.append_nil]; exact hR) (by simp) hcov heq hS hlen
  simp only [List.map_nil, List.append_nil] at hpack hleave
  have hset : some ⁻¹' {x : Option V | x ≠ some α ∧ x ≠ some β} = {x | x ≠ α ∧ x ≠ β} := by
    ext x
    simp
  rw [hset] at hEq
  have hup : up (evenLeave (newF R) P') = leave (completeEdges (Option V)) R := by
    ext x
    constructor
    · intro h
      obtain ⟨e₀, he₀, rfl⟩ := mem_up_iff.1 h
      exact (hleave e₀).1 he₀
    · intro h
      have hn : none ∉ x := by
        rw [hL''] at h
        exact none_not_mem_up h
      obtain ⟨e₀, rfl⟩ := exists_of_none_not_mem hn
      exact mem_up.2 ((hleave e₀).2 h)
  have hnew : evenLeave (newF R) P' =
      symmDiff (evenLeave F P) {s(α, u), s(β, u), s(α, t), s(β, t)} :=
    up_injective (hup.trans hL'')
  refine ⟨newF R, P', t, ⟨hF', hpack⟩, hlen', hEq, ?_, fun h => htu (by rw [h]), hnew, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hZt
    refine ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h]), ?_⟩
    rw [← map_some_mk α t, ← map_some_mk β t, mem_up, mem_up] at h3
    exact h3
  · intro w hwα hwβ
    rw [← deg_up_some, ← deg_up_some (evenLeave F P), hup]
    exact hd (some w) (fun h => hwα (Option.some_injective V h))
      (fun h => hwβ (Option.some_injective V h))

theorem noLoop_evenLeave (F : Finset (Sym2 V)) (P : List (List V)) : NoLoop (evenLeave F P) :=
  fun _ he => (mem_evenLeave.1 he).1

/-- A 1-factor has `|V| / 2` edges: `2 |F| = |V|`. -/
theorem oneFactor_card (hF : IsOneFactor F) : 2 * F.card = Fintype.card V := by
  have h := sum_deg F hF.1
  have h1 : ∀ v, deg F v = 1 := by
    intro v
    obtain ⟨e, ⟨he, hv⟩, hu⟩ := hF.2 v
    unfold deg
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hx => hu x hx, fun hx => hx ▸ ⟨he, hv⟩⟩
  simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  omega

/-- Two even packings with the same cycle lengths have leaves of the same size. -/
theorem evenLeave_card_eq' {F' : Finset (Sym2 V)} {P' : List (List V)} (hP : IsEvenPacking F P)
    (hP' : IsEvenPacking F' P') (h : P'.map List.length = P.map List.length) :
    (evenLeave F' P').card = (evenLeave F P).card :=
  E33.evenLeave_card_eq hP hP' (by
    have h1 := oneFactor_card hP.oneFactor
    have h2 := oneFactor_card hP'.oneFactor
    omega) h

theorem even_split_decomp {T : List (List V)} (hF : IsOneFactor F)
    (hD : IsDecomp (completeEdges V \ F) (P ++ T)) :
    IsEvenPacking F P ∧ (∀ c ∈ T, IsCycleList c) ∧ (edgesOf T).Nodup ∧
      evenLeave F P = cycs T := by
  have hn := hD.nodup
  rw [edgesOf_append, List.nodup_append] at hn
  refine ⟨⟨hF, ⟨fun c hc => hD.isCycle c (List.mem_append_left _ hc), hn.1,
    fun e he => hD.subset e (by rw [edgesOf_append]; exact List.mem_append_left _ he)⟩⟩,
    fun c hc => hD.isCycle c (List.mem_append_right _ hc), hn.2.1, ?_⟩
  ext e
  rw [evenLeave, mem_leave, cycs, List.mem_toFinset]
  constructor
  · rintro ⟨he, hnP⟩
    have h := hD.cover e he
    rw [edgesOf_append, List.mem_append] at h
    exact h.resolve_left hnP
  · intro he
    exact ⟨hD.subset e (by rw [edgesOf_append]; exact List.mem_append_right _ he),
      fun hP => hn.2.2 e hP e he rfl⟩

theorem isDecomp_of_even {X : List (List V)} (h : IsEvenDecomp F X) :
    IsDecomp (completeEdges V \ F) X := by
  refine ⟨h.1.packing, fun e he => ?_⟩
  by_contra hx
  have : e ∈ evenLeave F X := mem_leave.2 ⟨he, hx⟩
  rw [h.2] at this
  exact absurd this (Finset.notMem_empty e)

/-- An `(M, a, b)*`-decomposition of `K_V` with a 1-factor, `M` the lengths of `P`. -/
def GoalE (P : List (List V)) (a b : ℕ) : Prop :=
  ∃ (F' : Finset (Sym2 V)) (Q : List (List V)) (D₁ D₂ : List V), IsOneFactor F' ∧
    IsDecomp (completeEdges V \ F') (Q ++ [D₁, D₂]) ∧
    Q.map List.length = P.map List.length ∧ D₁.length = a ∧ D₂.length = b

theorem GoalE.of {P P' : List (List V)} {a b : ℕ}
    (hl : P'.map List.length = P.map List.length) (h : GoalE P' a b) : GoalE P a b := by
  obtain ⟨F', Q, D₁, D₂, h0, h1, h2, h3, h4⟩ := h
  exact ⟨F', Q, D₁, D₂, h0, h1, h2.trans hl, h3, h4⟩

theorem GoalE.of_loc {U : Set V} {m₁ m₂ : ℕ} (h : EvenDecLoc U F P m₁ m₂) : GoalE P m₁ m₂ := by
  obtain ⟨F', Q, D₁, D₂, hD, hQ, h1, h2, -⟩ := h
  exact ⟨F', Q, D₁, D₂, hD.1.oneFactor, isDecomp_of_even hD, hQ, h1, h2⟩

/-- Asym 2.11, plain form, `n` even (`m₁ + m₂ ≤ n + 1`). -/
theorem even_2_11 (hP : IsEvenPacking F P) {m₁ m₂ : ℕ}
    (hm₁ : 3 ≤ m₁) (hm₂ : 3 ≤ m₂) (he : m₁ + m₂ ≤ Fintype.card V + 1)
    (hcard : (evenLeave F P).card = m₁ + m₂)
    (hc : OneComp (evenLeave F P)) {u v : V} (huv : u ≠ v)
    (hu : deg (evenLeave F P) u = 4) (hv : deg (evenLeave F P) v = 4)
    (h02 : ∀ w, w ≠ u → w ≠ v → deg (evenLeave F P) w = 0 ∨ deg (evenLeave F P) w = 2) :
    GoalE P m₁ m₂ :=
  GoalE.of_loc (even_2_11_local Set.univ hP (fun _ _ _ _ => Set.mem_univ _) hm₁ hm₂ hcard hc
    huv hu hv h02 (fun _ => by
      obtain ⟨y, hy⟩ := exists_isolated (noLoop_evenLeave F P) huv hu hv h02 (by omega)
      exact ⟨y, Set.mem_univ _, hy⟩))

/-- Asym 2.14, plain form, `n` even. -/
theorem even_2_14 (hP : IsEvenPacking F P) {k m₁ m₂ : ℕ} (h1 : 3 ≤ m₁) (h2 : 3 ≤ m₂)
    (hk1 : k + 1 ≤ m₁) (hk2 : k + 1 ≤ m₂) (hcard : (evenLeave F P).card = m₁ + m₂) {w : V}
    (hw : deg (evenLeave F P) w = 4)
    (h02 : ∀ v, v ≠ w → deg (evenLeave F P) v = 0 ∨ deg (evenLeave F P) v = 2)
    (hk : NComp (evenLeave F P) k)
    (hodd : k = 1 → ∀ as, IsChain (evenLeave F P) as → ChainOdd as →
      m₁ % 2 = 1 ∧ m₂ % 2 = 1) : GoalE P m₁ m₂ :=
  GoalE.of_loc (even_2_14_local Finset.univ hP (fun _ _ _ _ => Finset.mem_univ _) h1 h2 hk1 hk2
    hcard hw h02 hk hodd)

end Prim

end EvR

end Alspach
