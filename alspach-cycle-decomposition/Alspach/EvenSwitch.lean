module

public import Alspach.EvenDefs

@[expose] public section

/-!
# V Lemma 24 (= Bryant-Horsley 2009 Lemma 2.1), `n` even: `exists_switch_even`

An even packing is `{F} ∪ P` with `F` a 1-factor and `P` a cycle packing of `K_V - F`
(`IsEvenPacking`). In the paper's red-blue graph `G(P, α, β)` the 1-factor adds one link, item
(v): if `αβ ∉ F` and `F ∋ αx, βy`, a red edge at `x` and a blue edge at `y` through a new vertex.
That is exactly the link an `α`/`β`-free segment `α x ... y β` of a cycle adds.

Proof by encoding. On `V ⊕ Bool` replace `F` by the 6-cycle `α x ∞ y β ∞'` (`∞ = inr false`,
`∞' = inr true`; none if `αβ ∈ F`) and keep the cycles of `P` (`enc`). This is a cycle packing of
`K_{V ⊕ Bool}` (`enc_packing`) with the same `Z` (`inZ_iff`; `∞`, `∞'` are never in `Z`,
`not_inZ_inr`). The odd-case `exists_switch` applied to it gives `P'_W`; its first `|P|` cycles
live on `V` (`pull_back`), and the image of the 6-cycle is `α x ∞ y β ∞'` or `α y ∞ x β ∞'`,
read back as `F' = F` or `F' = π(F)` (`fake_image`). Edges of `F` off `{α, β}` are left alone
(`frest`). The leave, `Z`-pairing, cycle shapes and equivalence transfer edge by edge.
-/

namespace Alspach

/-! ## Cycle-by-cycle facts about `SwitchedCycle` -/

section Agree

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem mem_pe_inner {g h x y : V} (hx : x ≠ g ∧ x ≠ h) (hy : y ≠ g ∧ y ≠ h) (l : List V) :
    s(x, y) ∈ pe (g :: (l ++ [h])) ↔ s(x, y) ∈ pe l := by
  cases l with
  | nil =>
    rw [List.nil_append, pe_cons_cons, pe_single, List.mem_singleton]
    constructor
    · intro he
      exfalso
      have hxm : x ∈ s(g, h) := by rw [← he]; exact Sym2.mem_mk_left x y
      rcases Sym2.mem_iff.1 hxm with h1 | h1
      · exact hx.1 h1
      · exact hx.2 h1
    · intro he
      simp at he
  | cons z r =>
    rw [pe_seg, List.mem_cons, List.mem_append, List.mem_singleton]
    constructor
    · rintro (he | he | he)
      · exfalso
        have hg : g ∈ s(x, y) := by rw [he]; exact Sym2.mem_mk_left g z
        rcases Sym2.mem_iff.1 hg with h1 | h1
        · exact hx.1 h1.symm
        · exact hy.1 h1.symm
      · exact he
      · exfalso
        have hh : h ∈ s(x, y) := by rw [he]; exact Sym2.mem_mk_right _ h
        rcases Sym2.mem_iff.1 hh with h1 | h1
        · exact hx.2 h1.symm
        · exact hy.2 h1.symm
    · intro he
      exact Or.inr (Or.inl he)

theorem cycAgree_swap {α β : V} (c : List V) :
    CycAgreeOn {x | x ≠ α ∧ x ≠ β} c (c.map (Equiv.swap α β)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx
    rw [List.mem_map]
    constructor
    · intro hxc
      exact ⟨x, hxc, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
    · rintro ⟨y, hy, hyx⟩
      have : y = x := by
        rw [← Equiv.swap_apply_self α β y, hyx, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [← this]
      exact hy
  · intro x hx y hy _
    rw [cycleEdges_map, List.mem_map]
    constructor
    · intro h
      exact ⟨s(x, y), h, swap_off hx hy⟩
    · rintro ⟨a, ha, hax⟩
      have : a = s(x, y) := by
        rw [← sym2_swap_swap α β a, hax, swap_off hx hy]
      rw [← this]
      exact ha

theorem cycAgree_rev {α β : V} {c : List V} {k : ℕ} {p q : List V}
    (hrot : c.rotate k = α :: (p ++ β :: q)) {d : List V}
    (hd : d = α :: (p.reverse ++ β :: q) ∨ d = α :: (p ++ β :: q.reverse)) :
    CycAgreeOn {x | x ≠ α ∧ x ≠ β} c d := by
  have hperm : d.Perm c := by
    have : (α :: (p ++ β :: q)).Perm c := by rw [← hrot]; exact List.rotate_perm c k
    rcases hd with rfl | rfl
    · exact (((List.reverse_perm p).append_right (β :: q)).cons α).trans this
    · exact ((((List.reverse_perm q).cons β).append_left p).cons α).trans this
  refine ⟨hperm.length_eq.symm, fun x _ => hperm.mem_iff.symm, ?_⟩
  intro x hx y hy _
  have hxa : x ≠ α ∧ x ≠ β := hx
  have hya : y ≠ α ∧ y ≠ β := hy
  rw [← (cycleEdges_rotate c k).mem_iff, hrot, cycleEdges_two, List.mem_append,
    mem_pe_inner hxa hya, mem_pe_inner ⟨hxa.2, hxa.1⟩ ⟨hya.2, hya.1⟩]
  rcases hd with rfl | rfl
  · rw [cycleEdges_two, List.mem_append, mem_pe_inner hxa hya,
      mem_pe_inner ⟨hxa.2, hxa.1⟩ ⟨hya.2, hya.1⟩, pe_reverse, List.mem_reverse]
  · rw [cycleEdges_two, List.mem_append, mem_pe_inner hxa hya,
      mem_pe_inner ⟨hxa.2, hxa.1⟩ ⟨hya.2, hya.1⟩, pe_reverse, List.mem_reverse]

/-- A switched cycle agrees with the old one off `{α, β}` (every shape of V Lemma 24). -/
theorem SwitchedCycle.agree {α β : V} {c d : List V} (h : SwitchedCycle α β c d) :
    CycAgreeOn {x | x ≠ α ∧ x ≠ β} c d := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases ha : α ∈ c <;> by_cases hb : β ∈ c
  · rcases h3 ha hb with rfl | rfl | ⟨k, p, q, hrot, hd⟩
    · exact CycAgreeOn.refl _
    · exact cycAgree_swap c
    · exact cycAgree_rev hrot hd
  · rcases h2 (Or.inl ⟨ha, hb⟩) with rfl | rfl
    · exact CycAgreeOn.refl _
    · exact cycAgree_swap c
  · rcases h2 (Or.inr ⟨hb, ha⟩) with rfl | rfl
    · exact CycAgreeOn.refl _
    · exact cycAgree_swap c
  · rw [h1 ha hb]
    exact CycAgreeOn.refl _

/-- Cycle-by-cycle agreement gives V §5.1 equivalence. -/
theorem equivOn_of_forall₂ {S : Set V} {P P' : List (List V)}
    (h : List.Forall₂ (CycAgreeOn S) P P') : EquivOn S P P' := by
  refine ⟨meeting S P, meeting S P', List.Perm.refl _, List.Perm.refl _, ?_⟩
  unfold meeting
  exact forall₂_filter' (fun a b hab => decide_eq_decide.2 hab.meets_iff) h

/-- `SwitchedCycle` read back along an injective relabelling. -/
theorem switchedCycle_pullback {W : Type*} [DecidableEq W] [Fintype W] {f : V → W}
    (hf : Function.Injective f) {α β : V} {c : List V} {c' : List W}
    (h : SwitchedCycle (f α) (f β) (c.map f) c') :
    ∃ d, c' = d.map f ∧ SwitchedCycle α β c d := by
  have hmem : ∀ x, f x ∈ c.map f ↔ x ∈ c := by
    intro x
    rw [List.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ => hf hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hsw : (c.map f).map (Equiv.swap (f α) (f β)) = (c.map (Equiv.swap α β)).map f := by
    rw [List.map_map, List.map_map]
    congr 1
    funext x
    exact hf.swap_apply α β x
  obtain ⟨h1, h2, h3⟩ := h
  by_cases ha : α ∈ c <;> by_cases hb : β ∈ c
  · rcases h3 ((hmem α).2 ha) ((hmem β).2 hb) with rfl | rfl | ⟨k, p, q, hrot, hd⟩
    · exact ⟨c, rfl, switchedCycle_of_cases (Or.inl rfl)⟩
    · exact ⟨c.map (Equiv.swap α β), hsw,
        switchedCycle_of_cases (Or.inr (Or.inl ⟨rfl, Or.inl ha⟩))⟩
    · rw [← List.map_rotate] at hrot
      obtain ⟨a, l1, hl, ha1, hl1⟩ := List.map_eq_cons_iff.1 hrot
      obtain ⟨p0, l2, rfl, hp0, hl2⟩ := List.map_eq_append_iff.1 hl1
      obtain ⟨b, q0, rfl, hb1, hq0⟩ := List.map_eq_cons_iff.1 hl2
      rw [hf ha1, hf hb1] at hl
      subst hp0 hq0
      rcases hd with rfl | rfl
      · exact ⟨α :: (p0.reverse ++ β :: q0), by simp,
          switchedCycle_of_cases (Or.inr (Or.inr ⟨ha, hb, k, p0, q0, hl, Or.inl rfl⟩))⟩
      · exact ⟨α :: (p0 ++ β :: q0.reverse), by simp,
          switchedCycle_of_cases (Or.inr (Or.inr ⟨ha, hb, k, p0, q0, hl, Or.inr rfl⟩))⟩
  · have hb' : f β ∉ c.map f := fun h => hb ((hmem β).1 h)
    rcases h2 (Or.inl ⟨(hmem α).2 ha, hb'⟩) with rfl | rfl
    · exact ⟨c, rfl, switchedCycle_of_cases (Or.inl rfl)⟩
    · exact ⟨c.map (Equiv.swap α β), hsw,
        switchedCycle_of_cases (Or.inr (Or.inl ⟨rfl, Or.inl ha⟩))⟩
  · have ha' : f α ∉ c.map f := fun h => ha ((hmem α).1 h)
    rcases h2 (Or.inr ⟨(hmem β).2 hb, ha'⟩) with rfl | rfl
    · exact ⟨c, rfl, switchedCycle_of_cases (Or.inl rfl)⟩
    · exact ⟨c.map (Equiv.swap α β), hsw,
        switchedCycle_of_cases (Or.inr (Or.inl ⟨rfl, Or.inr hb⟩))⟩
  · have ha' : f α ∉ c.map f := fun h => ha ((hmem α).1 h)
    have hb' : f β ∉ c.map f := fun h => hb ((hmem β).1 h)
    exact ⟨c, h1 ha' hb', switchedCycle_of_cases (Or.inl rfl)⟩

theorem pull_back {α β : V} {P : List (List V)} {Q : List (List (V ⊕ Bool))}
    (h : List.Forall₂ (SwitchedCycle (Sum.inl α) (Sum.inl β)) (P.map (List.map Sum.inl)) Q) :
    ∃ P', Q = P'.map (List.map Sum.inl) ∧ List.Forall₂ (SwitchedCycle α β) P P' := by
  induction P generalizing Q with
  | nil =>
    rw [List.map_nil] at h
    cases h
    exact ⟨[], rfl, List.Forall₂.nil⟩
  | cons c P ih =>
    rw [List.map_cons] at h
    cases h with
    | cons hcd hrest =>
      obtain ⟨d, rfl, hd⟩ := switchedCycle_pullback Sum.inl_injective hcd
      obtain ⟨P', rfl, hP'⟩ := ih hrest
      exact ⟨d :: P', rfl, List.Forall₂.cons hd hP'⟩

end Agree

/-! ## The encoding on `V ⊕ Bool` -/

section Encode

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem cycleEdges_six {W : Type*} [DecidableEq W] (a b c d e f : W) :
    cycleEdges [a, b, c, d, e, f] = [s(a, b), s(b, c), s(c, d), s(d, e), s(e, f), s(f, a)] := by
  rw [cycleEdges_cons]
  simp [pe_cons_cons]

theorem mem_six {g1 g2 g3 g4 : V} (e : Sym2 V) :
    Sym2.map Sum.inl e ∈ cycleEdges ([Sum.inl g1, Sum.inl g2, Sum.inr false, Sum.inl g3,
      Sum.inl g4, Sum.inr true] : List (V ⊕ Bool)) ↔ e = s(g1, g2) ∨ e = s(g4, g3) := by
  rw [cycleEdges_six]
  induction e using Sym2.ind with
  | h p q => simp [Sym2.eq_iff] <;> tauto

theorem mem_map_inl_edges {P : List (List V)} {e : Sym2 V} :
    Sym2.map (Sum.inl : V → V ⊕ Bool) e ∈ edgesOf (P.map (List.map Sum.inl)) ↔
      e ∈ edgesOf P := by
  rw [edgesOf_map, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    rwa [Sym2.map.injective Sum.inl_injective he] at ha
  · intro h
    exact ⟨e, h, rfl⟩

/-- The 1-factor's edges `αx`, `βy` as the cycle `α x ∞ y β ∞'`. -/
noncomputable def fakeCycle (F : Finset (Sym2 V)) (α β : V) : List (V ⊕ Bool) :=
  [Sum.inl α, Sum.inl (mate F α), Sum.inr false, Sum.inl (mate F β), Sum.inl β, Sum.inr true]

/-- The encoded 1-factor: the 6-cycle, or nothing when `αβ ∈ F`. -/
noncomputable def fakes (F : Finset (Sym2 V)) (α β : V) : List (List (V ⊕ Bool)) :=
  if s(α, β) ∈ F then [] else [fakeCycle F α β]

/-- The encoded packing on `V ⊕ Bool`. -/
noncomputable def enc (F : Finset (Sym2 V)) (α β : V) (P : List (List V)) :
    List (List (V ⊕ Bool)) :=
  P.map (List.map Sum.inl) ++ fakes F α β

/-- The edges of `F` the encoding leaves out (all but `αx`, `βy`). -/
noncomputable def frest (F : Finset (Sym2 V)) (α β : V) : Finset (Sym2 V) :=
  F.filter (fun e => Sym2.map (Sum.inl : V → V ⊕ Bool) e ∉ edgesOf (fakes F α β))

/-- The `(α, β)`-switch pairing of `Z` for an even packing. -/
noncomputable def pairZE (F : Finset (Sym2 V)) (α β : V) (P : List (List V)) (u : V) : V :=
  Sum.elim id (fun _ => u) (pairZ (Sum.inl α) (Sum.inl β) (enc F α β P) (Sum.inl u))

variable {F : Finset (Sym2 V)} {α β : V} {P : List (List V)}

theorem fakes_pos (hab : s(α, β) ∈ F) : fakes F α β = [] := by
  unfold fakes
  rw [if_pos hab]

theorem fakes_neg (hab : s(α, β) ∉ F) : fakes F α β = [fakeCycle F α β] := by
  unfold fakes
  rw [if_neg hab]

theorem fake_distinct (hF : IsOneFactor F) (hαβ : α ≠ β) (hab : s(α, β) ∉ F) :
    mate F α ≠ α ∧ mate F α ≠ β ∧ mate F β ≠ α ∧ mate F β ≠ β ∧ mate F α ≠ mate F β := by
  refine ⟨hF.mate_ne α, fun h => hab ?_, fun h => hab ?_, hF.mate_ne β, fun h => ?_⟩
  · have := hF.mate_mem α
    rwa [h] at this
  · have := hF.mate_mem β
    rwa [h, Sym2.eq_swap] at this
  · have h1 := hF.mate_mem α
    have h2 := hF.mate_mem β
    rw [← h] at h2
    have := hF.unique h1 (Sym2.mem_mk_right _ _) h2 (Sym2.mem_mk_right _ _)
    exact hαβ (Sym2.congr_left.1 this)

theorem fake_isCycle (hF : IsOneFactor F) (hαβ : α ≠ β) (hab : s(α, β) ∉ F) :
    IsCycleList (fakeCycle F α β) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := fake_distinct hF hαβ hab
  refine isCycleList_iff.2 ⟨?_, by simp [fakeCycle]⟩
  simp [fakeCycle, hαβ, hαβ.symm, d1, d2, d3, d4, d5, d1.symm, d2.symm, d3.symm, d4.symm,
    d5.symm]

theorem mem_fakes (e : Sym2 V) :
    Sym2.map Sum.inl e ∈ edgesOf (fakes F α β) ↔
      s(α, β) ∉ F ∧ (e = s(α, mate F α) ∨ e = s(β, mate F β)) := by
  by_cases hab : s(α, β) ∈ F
  · rw [fakes_pos hab]
    simp [hab]
  · rw [fakes_neg hab, edgesOf_cons, edgesOf_nil, List.append_nil, fakeCycle, mem_six]
    simp [hab]

theorem mem_F_iff (hF : IsOneFactor F) (e : Sym2 V) :
    e ∈ F ↔ e ∈ frest F α β ∨ Sym2.map Sum.inl e ∈ edgesOf (fakes F α β) := by
  unfold frest
  simp only [Finset.mem_filter]
  constructor
  · intro h
    by_cases h' : Sym2.map Sum.inl e ∈ edgesOf (fakes F α β)
    · exact Or.inr h'
    · exact Or.inl ⟨h, h'⟩
  · rintro (⟨h, _⟩ | h)
    · exact h
    · obtain ⟨_, h | h⟩ := (mem_fakes e).1 h
      · rw [h]; exact hF.mate_mem α
      · rw [h]; exact hF.mate_mem β

/-- An edge `αu` or `βu` (`u ∉ {α, β}`) is never a left-out edge of `F`. -/
theorem slot_not_frest (hF : IsOneFactor F) {g u : V} (hg : g = α ∨ g = β)
    (hu : u ≠ α ∧ u ≠ β) : s(g, u) ∉ frest F α β := by
  unfold frest
  simp only [Finset.mem_filter]
  rw [mem_fakes]
  rintro ⟨hm, hn⟩
  apply hn
  have hu' : u = mate F g := hF.eq_mate hm
  by_cases hab : s(α, β) ∈ F
  · exfalso
    rcases hg with rfl | rfl
    · exact hu.2 (hu'.trans (hF.eq_mate hab).symm)
    · exact hu.1 (hu'.trans (hF.eq_mate (by rw [Sym2.eq_swap]; exact hab)).symm)
  · refine ⟨hab, ?_⟩
    rcases hg with rfl | rfl
    · left; rw [hu']
    · right; rw [hu']

theorem frest_avoid (hF : IsOneFactor F) (hab : s(α, β) ∉ F) {e : Sym2 V}
    (he : e ∈ frest F α β) : α ∉ e ∧ β ∉ e := by
  unfold frest at he
  simp only [Finset.mem_filter] at he
  obtain ⟨heF, hn⟩ := he
  rw [mem_fakes] at hn
  constructor
  · intro ha
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 ha
    exact hn ⟨hab, Or.inl (by rw [← hF.eq_mate heF])⟩
  · intro hb
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hb
    exact hn ⟨hab, Or.inr (by rw [← hF.eq_mate heF])⟩

theorem swap_fix {e : Sym2 V} (h : α ∉ e ∧ β ∉ e) : Sym2.map (Equiv.swap α β) e = e := by
  induction e using Sym2.ind with
  | h x y =>
    have hx : x ≠ α ∧ x ≠ β :=
      ⟨fun h' => h.1 (by rw [← h']; exact Sym2.mem_mk_left x y),
        fun h' => h.2 (by rw [← h']; exact Sym2.mem_mk_left x y)⟩
    have hy : y ≠ α ∧ y ≠ β :=
      ⟨fun h' => h.1 (by rw [← h']; exact Sym2.mem_mk_right x y),
        fun h' => h.2 (by rw [← h']; exact Sym2.mem_mk_right x y)⟩
    exact swap_off hx hy

theorem frest_swap_iff (hF : IsOneFactor F) (hab : s(α, β) ∉ F) {e : Sym2 V} :
    Sym2.map (Equiv.swap α β) e ∈ frest F α β ↔ e ∈ frest F α β := by
  constructor
  · intro h
    have h2 := swap_fix (frest_avoid hF hab h)
    rw [sym2_swap_swap] at h2
    rw [h2]
    exact h
  · intro h
    rw [swap_fix (frest_avoid hF hab h)]
    exact h

theorem swap_eq_iff {e t : Sym2 V} :
    Sym2.map (Equiv.swap α β) e = t ↔ e = Sym2.map (Equiv.swap α β) t := by
  constructor
  · rintro rfl
    rw [sym2_swap_swap]
  · rintro rfl
    rw [sym2_swap_swap]

/-- Leaves correspond: an edge of `V` is in the leave of `{G} ∪ Q` iff its image is in the leave
of the encoded packing and it is not a left-out edge of the 1-factor. -/
theorem leave_corr {G R : Finset (Sym2 V)} {Q : List (List V)} {fk : List (List (V ⊕ Bool))}
    (hG : ∀ e, e ∈ G ↔ e ∈ R ∨ Sym2.map Sum.inl e ∈ edgesOf fk) (e : Sym2 V) :
    e ∈ leave (completeEdges V \ G) Q ↔
      Sym2.map Sum.inl e ∈ leave (completeEdges (V ⊕ Bool)) (Q.map (List.map Sum.inl) ++ fk) ∧
        e ∉ R := by
  rw [mem_leave, mem_leave, Finset.mem_sdiff, mem_completeEdges, mem_completeEdges,
    Sym2.isDiag_map Sum.inl_injective, edgesOf_append, List.mem_append, mem_map_inl_edges, hG]
  tauto

/-- The encoding is a cycle packing of `K_{V ⊕ Bool}`. -/
theorem enc_packing (hP : IsEvenPacking F P) (hαβ : α ≠ β) :
    IsPacking (completeEdges (V ⊕ Bool)) (enc F α β P) := by
  have hF := hP.oneFactor
  have hcyc : ∀ c ∈ enc F α β P, IsCycleList c := by
    intro c hc
    rw [enc, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      exact (hP.packing.isCycle c0 hc0).map Sum.inl_injective
    · by_cases hab : s(α, β) ∈ F
      · rw [fakes_pos hab] at hc
        simp at hc
      · rw [fakes_neg hab, List.mem_singleton] at hc
        rw [hc]
        exact fake_isCycle hF hαβ hab
  refine ⟨hcyc, ?_, ?_⟩
  · rw [enc, edgesOf_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [edgesOf_map]
      exact List.Nodup.map (Sym2.map.injective Sum.inl_injective) hP.packing.nodup
    · by_cases hab : s(α, β) ∈ F
      · rw [fakes_pos hab]
        exact List.nodup_nil
      · rw [fakes_neg hab, edgesOf_cons, edgesOf_nil, List.append_nil]
        exact nodup_cycleEdges (fake_isCycle hF hαβ hab)
    · intro a ha b hb hab
      subst hab
      rw [edgesOf_map, List.mem_map] at ha
      obtain ⟨e, he, rfl⟩ := ha
      obtain ⟨_, h | h⟩ := (mem_fakes e).1 hb
      · exact hP.not_mem_oneFactor he (by rw [h]; exact hF.mate_mem α)
      · exact hP.not_mem_oneFactor he (by rw [h]; exact hF.mate_mem β)
  · intro e he
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 he
    exact mem_completeEdges.2 (not_isDiag_of_mem_cycleEdges (hcyc c hc) hec)

/-- `Z` is the same for the even packing and its encoding. -/
theorem inZ_iff (hP : IsEvenPacking F P) (hαβ : α ≠ β) {u : V} :
    InZ (evenLeave F P) α β u ↔
      InZ (leave (completeEdges (V ⊕ Bool)) (enc F α β P)) (Sum.inl α) (Sum.inl β)
        (Sum.inl u) := by
  have key : ∀ g, (g = α ∨ g = β) → (u ≠ α ∧ u ≠ β) →
      (s(g, u) ∈ evenLeave F P ↔
        s(Sum.inl g, Sum.inl u) ∈ leave (completeEdges (V ⊕ Bool)) (enc F α β P)) := by
    intro g hg hu
    rw [evenLeave, leave_corr (mem_F_iff (α := α) (β := β) hP.oneFactor), Sym2.map_mk, enc]
    exact and_iff_left (slot_not_frest hP.oneFactor hg hu)
  unfold InZ
  constructor
  · rintro ⟨h1, h2, hx⟩
    refine ⟨fun h => h1 (Sum.inl_injective h), fun h => h2 (Sum.inl_injective h), ?_⟩
    rwa [← key α (Or.inl rfl) ⟨h1, h2⟩, ← key β (Or.inr rfl) ⟨h1, h2⟩]
  · rintro ⟨h1, h2, hx⟩
    have hu : u ≠ α ∧ u ≠ β := ⟨fun h => h1 (by rw [h]), fun h => h2 (by rw [h])⟩
    refine ⟨hu.1, hu.2, ?_⟩
    rwa [key α (Or.inl rfl) hu, key β (Or.inr rfl) hu]

/-- The new vertices `∞`, `∞'` are never in `Z` of the encoding. -/
theorem not_inZ_inr (hP : IsEvenPacking F P) (hαβ : α ≠ β) (t : Bool) :
    ¬ InZ (leave (completeEdges (V ⊕ Bool)) (enc F α β P)) (Sum.inl α) (Sum.inl β)
      (Sum.inr t) := by
  have hF := hP.oneFactor
  have hreal : ∀ g : V,
      s(Sum.inl g, Sum.inr t) ∉ edgesOf (P.map (List.map (Sum.inl : V → V ⊕ Bool))) := by
    intro g h
    rw [edgesOf_map, List.mem_map] at h
    obtain ⟨e, _, he⟩ := h
    induction e using Sym2.ind with
    | h p q =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      simp at he
  have hfake : ∀ g : V, (g = α ∨ g = β) →
      (s(Sum.inl g, Sum.inr t) ∈ edgesOf (fakes F α β) ↔ (s(α, β) ∉ F ∧ t = true)) := by
    intro g hg
    by_cases hab : s(α, β) ∈ F
    · rw [fakes_pos hab]
      simp [hab]
    · obtain ⟨d1, d2, d3, d4, _⟩ := fake_distinct hF hαβ hab
      rw [fakes_neg hab, edgesOf_cons, edgesOf_nil, List.append_nil, fakeCycle, cycleEdges_six]
      rcases hg with rfl | rfl <;> cases t <;>
        simp [Sym2.eq_iff, hab, hαβ, hαβ.symm, d1, d2, d3, d4, d1.symm, d2.symm, d3.symm,
          d4.symm]
  rintro ⟨-, -, hx⟩
  have e1 : s(Sum.inl α, Sum.inr t) ∈ leave (completeEdges (V ⊕ Bool)) (enc F α β P) ↔
      s(Sum.inl β, Sum.inr t) ∈ leave (completeEdges (V ⊕ Bool)) (enc F α β P) := by
    simp only [mem_leave, enc, edgesOf_append, List.mem_append, hfake α (Or.inl rfl),
      hfake β (Or.inr rfl), hreal α, hreal β, false_or, mem_completeEdges, Sym2.mk_isDiag_iff,
      reduceCtorEq, not_false_eq_true, true_and]
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (e1.1 h1)
  · exact h2 (e1.2 h1)

theorem pairZ_spec (hP : IsEvenPacking F P) (hαβ : α ≠ β) {u : V}
    (hu : InZ (evenLeave F P) α β u) :
    pairZ (Sum.inl α) (Sum.inl β) (enc F α β P) (Sum.inl u) = Sum.inl (pairZE F α β P u) := by
  have hαβW : (Sum.inl α : V ⊕ Bool) ≠ Sum.inl β := fun h => hαβ (Sum.inl_injective h)
  have hW := ((exists_switch hαβW (enc_packing hP hαβ)).1 (Sum.inl u)
    ((inZ_iff hP hαβ).1 hu)).1
  unfold pairZE
  generalize pairZ (Sum.inl α) (Sum.inl β) (enc F α β P) (Sum.inl u) = w at hW ⊢
  cases w with
  | inl v => rfl
  | inr t => exact absurd hW (not_inZ_inr hP hαβ t)

/-- `pairZE` pairs up `Z` (the first half of `exists_switch_even`). -/
theorem pairZE_spec (hP : IsEvenPacking F P) (hαβ : α ≠ β) {u : V}
    (hu : InZ (evenLeave F P) α β u) :
    InZ (evenLeave F P) α β (pairZE F α β P u) ∧ pairZE F α β P u ≠ u ∧
      pairZE F α β P (pairZE F α β P u) = u := by
  have hαβW : (Sum.inl α : V ⊕ Bool) ≠ Sum.inl β := fun h => hαβ (Sum.inl_injective h)
  have hZ := (exists_switch hαβW (enc_packing hP hαβ)).1 (Sum.inl u) ((inZ_iff hP hαβ).1 hu)
  rw [pairZ_spec hP hαβ hu] at hZ
  obtain ⟨hZv, hne, hinv⟩ := hZ
  have hv := (inZ_iff hP hαβ).2 hZv
  refine ⟨hv, fun h => hne (by rw [h]), ?_⟩
  rw [pairZ_spec hP hαβ hv] at hinv
  exact Sum.inl_injective hinv

/-- The image of the encoded 1-factor is `F` or `π(F)`. -/
theorem fake_image (hF : IsOneFactor F) (hαβ : α ≠ β) {fk : List (List (V ⊕ Bool))}
    (h : List.Forall₂ (SwitchedCycle (Sum.inl α) (Sum.inl β)) (fakes F α β) fk) :
    ∃ F' : Finset (Sym2 V),
      (∀ e, e ∈ F' ↔ e ∈ frest F α β ∨ Sym2.map Sum.inl e ∈ edgesOf fk) ∧
        (F' = F ∨ F' = F.image (Sym2.map (Equiv.swap α β))) := by
  by_cases hab : s(α, β) ∈ F
  · rw [fakes_pos hab] at h
    cases h
    refine ⟨F, fun e => ?_, Or.inl rfl⟩
    rw [mem_F_iff hF e, fakes_pos hab]
  · rw [fakes_neg hab] at h
    obtain ⟨d1, d2, d3, d4, _⟩ := fake_distinct hF hαβ hab
    obtain ⟨fc', rfl, hsw⟩ : ∃ fc', fk = [fc'] ∧
        SwitchedCycle (Sum.inl α) (Sum.inl β) (fakeCycle F α β) fc' := by
      cases h with
      | cons hsw hrest =>
        cases hrest
        exact ⟨_, rfl, hsw⟩
    have hFset : ∀ e, e ∈ F ↔ e ∈ frest F α β ∨ e = s(α, mate F α) ∨ e = s(β, mate F β) := by
      intro e
      rw [mem_F_iff hF e, mem_fakes]
      exact or_congr_right (and_iff_right hab)
    have k1 : Sym2.map (Equiv.swap α β) s(α, mate F α) = s(β, mate F α) := by
      rw [Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne d1 d2]
    have k2 : Sym2.map (Equiv.swap α β) s(β, mate F β) = s(α, mate F β) := by
      rw [Sym2.map_mk, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d3 d4]
    have hπset : ∀ e, e ∈ F.image (Sym2.map (Equiv.swap α β)) ↔
        e ∈ frest F α β ∨ e = s(β, mate F α) ∨ e = s(α, mate F β) := by
      intro e
      rw [mem_image_swap, hFset, frest_swap_iff hF hab, swap_eq_iff, swap_eq_iff, k1, k2]
    have hαm : (Sum.inl α : V ⊕ Bool) ∈ fakeCycle F α β := by simp [fakeCycle]
    have hβm : (Sum.inl β : V ⊕ Bool) ∈ fakeCycle F α β := by simp [fakeCycle]
    have key : (∀ e : Sym2 V, Sym2.map Sum.inl e ∈ cycleEdges fc' ↔
          e = s(α, mate F α) ∨ e = s(β, mate F β)) ∨
        (∀ e : Sym2 V, Sym2.map Sum.inl e ∈ cycleEdges fc' ↔
          e = s(β, mate F α) ∨ e = s(α, mate F β)) := by
      rcases hsw.2.2 hαm hβm with rfl | rfl | ⟨k, p, q, hrot, hd⟩
      · left
        intro e
        rw [fakeCycle, mem_six]
      · right
        intro e
        have hm : (fakeCycle F α β).map (Equiv.swap (Sum.inl α) (Sum.inl β)) =
            [Sum.inl β, Sum.inl (mate F α), Sum.inr false, Sum.inl (mate F β), Sum.inl α,
              Sum.inr true] := by
          simp [fakeCycle, Equiv.swap_apply_def, hαβ, hαβ.symm, d1, d2, d3, d4]
        rw [hm, mem_six]
      · have hlen : (fakeCycle F α β).length = 6 := by simp [fakeCycle]
        rw [← List.rotate_mod, hlen] at hrot
        have hr : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
        generalize k % 6 = r at hrot hr
        unfold fakeCycle at hrot
        rcases r with _ | _ | _ | _ | _ | _ | r
        · simp only [List.rotate_zero] at hrot
          injection hrot with _ hrot
          rcases p with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, p⟩⟩⟩⟩
          · injection hrot with h1 _
            exact absurd (Sum.inl_injective h1) d2
          · injection hrot with _ hrot
            injection hrot with h1 _
            cases h1
          · injection hrot with _ hrot
            injection hrot with _ hrot
            injection hrot with h1 _
            exact absurd (Sum.inl_injective h1) d4
          · injection hrot with e1 hrot
            injection hrot with e2 hrot
            injection hrot with e3 hrot
            injection hrot with _ e5
            subst e1 e2 e3 e5
            rcases hd with rfl | rfl
            · right
              intro e
              have hl : (Sum.inl α :: ([Sum.inl (mate F α), Sum.inr false,
                  Sum.inl (mate F β)].reverse ++ Sum.inl β :: [Sum.inr true]) : List (V ⊕ Bool)) =
                  [Sum.inl α, Sum.inl (mate F β), Sum.inr false, Sum.inl (mate F α), Sum.inl β,
                    Sum.inr true] := by simp
              rw [hl, mem_six]
              exact or_comm
            · left
              intro e
              have hl : (Sum.inl α :: ([Sum.inl (mate F α), Sum.inr false,
                  Sum.inl (mate F β)] ++ Sum.inl β :: [Sum.inr true].reverse) :
                    List (V ⊕ Bool)) =
                  [Sum.inl α, Sum.inl (mate F α), Sum.inr false, Sum.inl (mate F β), Sum.inl β,
                    Sum.inr true] := by simp
              rw [hl, mem_six]
          · injection hrot with _ hrot
            injection hrot with _ hrot
            injection hrot with _ hrot
            injection hrot with _ hrot
            have hm : (Sum.inl β : V ⊕ Bool) ∈ [Sum.inr true] := by rw [hrot]; simp
            simp at hm
        · simp [List.rotate_cons_succ, d1] at hrot
        · simp [List.rotate_cons_succ] at hrot
        · simp [List.rotate_cons_succ, d3] at hrot
        · simp [List.rotate_cons_succ, hαβ.symm] at hrot
        · simp [List.rotate_cons_succ] at hrot
        · omega
    rcases key with hk | hk
    · refine ⟨F, fun e => ?_, Or.inl rfl⟩
      rw [hFset e, edgesOf_cons, edgesOf_nil, List.append_nil, hk e]
    · refine ⟨F.image (Sym2.map (Equiv.swap α β)), fun e => ?_, Or.inr rfl⟩
      rw [hπset e, edgesOf_cons, edgesOf_nil, List.append_nil, hk e]

end Encode

/-! ## V Lemma 24, `n` even -/

section Main

variable {V : Type*} [DecidableEq V] [Fintype V] {F : Finset (Sym2 V)} {α β : V}
  {P : List (List V)}

/-- **V Lemma 24** (Bryant-Horsley 2009, Lemma 2.1), `n` even: packings `{F} ∪ P` of `K_V`
with a 1-factor `F`. `pairZE` pairs up `Z(P, α, β)` (computed in the leave of `{F} ∪ P`); for
each `u ∈ Z` the `(α, β)`-switch with origin `u` and terminus `pairZE u` gives an even packing
`{F'} ∪ P'` with `F' = F` or `F' = π(F)`, the cycles of `P'` related to those of `P` as in the
lemma (`SwitchedCycle`, same order), equivalent to `{F} ∪ P` on `V \ {α, β}` (V §5.1), and
whose leave differs from the old one exactly in `αu, βu, αv, βv`. -/
theorem exists_switch_even (hαβ : α ≠ β) (hP : IsEvenPacking F P) :
    (∀ u, InZ (evenLeave F P) α β u →
        InZ (evenLeave F P) α β (pairZE F α β P u) ∧ pairZE F α β P u ≠ u ∧
          pairZE F α β P (pairZE F α β P u) = u) ∧
      ∀ u, InZ (evenLeave F P) α β u → ∃ (F' : Finset (Sym2 V)) (P' : List (List V)),
        IsEvenPacking F' P' ∧ (F' = F ∨ F' = F.image (Sym2.map (Equiv.swap α β))) ∧
        List.Forall₂ (SwitchedCycle α β) P P' ∧
        EvenEquivOn {x | x ≠ α ∧ x ≠ β} F P F' P' ∧
        evenLeave F' P' = symmDiff (evenLeave F P)
          {s(α, u), s(β, u), s(α, pairZE F α β P u), s(β, pairZE F α β P u)} := by
  have hF := hP.oneFactor
  have hαβW : (Sum.inl α : V ⊕ Bool) ≠ Sum.inl β := fun h => hαβ (Sum.inl_injective h)
  refine ⟨fun u hu => pairZE_spec hP hαβ hu, fun u hu => ?_⟩
  obtain ⟨hvZ, -, -⟩ := pairZE_spec hP hαβ hu
  obtain ⟨PW', hpkW, hFW, -, hleaveW⟩ :=
    (exists_switch hαβW (enc_packing hP hαβ)).2 (Sum.inl u) ((inZ_iff hP hαβ).1 hu)
  rw [pairZ_spec hP hαβ hu] at hleaveW
  have hlen : (P.map (List.map (Sum.inl : V → V ⊕ Bool))).length = P.length := by simp
  have hFW1 : List.Forall₂ (SwitchedCycle (Sum.inl α) (Sum.inl β))
      (P.map (List.map Sum.inl)) (PW'.take P.length) := by
    have h := List.forall₂_take P.length hFW
    rwa [enc, List.take_left' hlen] at h
  have hFW2 : List.Forall₂ (SwitchedCycle (Sum.inl α) (Sum.inl β))
      (fakes F α β) (PW'.drop P.length) := by
    have h := List.forall₂_drop P.length hFW
    rwa [enc, List.drop_left' hlen] at h
  obtain ⟨P', hP'eq, hFP⟩ := pull_back hFW1
  obtain ⟨F', hF'mem, hF'c⟩ := fake_image hF hαβ hFW2
  have hsplit : PW' = P'.map (List.map Sum.inl) ++ PW'.drop P.length := by
    rw [← hP'eq, List.take_append_drop]
  have hedgesW : edgesOf PW' =
      (edgesOf P').map (Sym2.map Sum.inl) ++ edgesOf (PW'.drop P.length) := by
    have h := congrArg edgesOf hsplit
    rw [edgesOf_append, edgesOf_map] at h
    exact h
  have hu' : u ≠ α ∧ u ≠ β := ⟨hu.1, hu.2.1⟩
  have hv' : pairZE F α β P u ≠ α ∧ pairZE F α β P u ≠ β := ⟨hvZ.1, hvZ.2.1⟩
  set D : Finset (Sym2 V) :=
    {s(α, u), s(β, u), s(α, pairZE F α β P u), s(β, pairZE F α β P u)} with hD
  have hDf : ∀ e ∈ D, e ∉ frest F α β := by
    intro e he
    simp only [hD, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact slot_not_frest hF (Or.inl rfl) hu'
    · exact slot_not_frest hF (Or.inr rfl) hu'
    · exact slot_not_frest hF (Or.inl rfl) hv'
    · exact slot_not_frest hF (Or.inr rfl) hv'
  have hDW : ({s(Sum.inl α, Sum.inl u), s(Sum.inl β, Sum.inl u),
      s(Sum.inl α, Sum.inl (pairZE F α β P u)), s(Sum.inl β, Sum.inl (pairZE F α β P u))} :
        Finset (Sym2 (V ⊕ Bool))) = D.image (Sym2.map Sum.inl) := by
    simp [hD, Finset.image_insert, Sym2.map_mk]
  rw [hDW] at hleaveW
  have hinj : Function.Injective (Sym2.map (Sum.inl : V → V ⊕ Bool)) :=
    Sym2.map.injective Sum.inl_injective
  have hL : ∀ e, e ∈ evenLeave F P ↔
      Sym2.map Sum.inl e ∈ leave (completeEdges (V ⊕ Bool)) (enc F α β P) ∧
        e ∉ frest F α β := by
    intro e
    rw [evenLeave, enc]
    exact leave_corr (mem_F_iff (α := α) (β := β) hF) e
  have hL' : ∀ e, e ∈ evenLeave F' P' ↔
      Sym2.map Sum.inl e ∈ leave (completeEdges (V ⊕ Bool)) PW' ∧ e ∉ frest F α β := by
    intro e
    rw [evenLeave, hsplit]
    exact leave_corr hF'mem e
  -- the leave
  have hleave : evenLeave F' P' = symmDiff (evenLeave F P) D := by
    ext e
    rw [hL' e, hleaveW, Finset.mem_symmDiff, Finset.mem_symmDiff, hL e,
      hinj.mem_finset_image]
    have := hDf e
    tauto
  -- the packing
  have hF'1 : IsOneFactor F' := by
    rcases hF'c with rfl | rfl
    · exact hF
    · exact hF.image_swap α β
  have hpk' : IsPacking (completeEdges V \ F') P' := by
    refine ⟨fun d hd => ?_, ?_, fun e he => ?_⟩
    · have hdW : d.map Sum.inl ∈ PW' := by
        rw [hsplit]
        exact List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
      obtain ⟨h1, h2⟩ := isCycleList_iff.1 (hpkW.isCycle _ hdW)
      exact isCycleList_iff.2 ⟨h1.of_map _, by simpa using h2⟩
    · have hnd := hpkW.nodup
      rw [hedgesW] at hnd
      exact (hnd.sublist (List.sublist_append_left _ _)).of_map _
    · have heW : Sym2.map Sum.inl e ∈ edgesOf PW' := by
        rw [hedgesW]
        exact List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
      have hnd : ¬ e.IsDiag := by
        have := mem_completeEdges.1 (hpkW.subset _ heW)
        rwa [Sym2.isDiag_map Sum.inl_injective] at this
      rw [Finset.mem_sdiff, mem_completeEdges, hF'mem]
      refine ⟨hnd, ?_⟩
      rintro (hr | hk)
      · have hr' := hr
        unfold frest at hr'
        simp only [Finset.mem_filter] at hr'
        obtain ⟨heF, hnf⟩ := hr'
        have hnotD : e ∉ D := fun h => hDf e h hr
        have h1 : Sym2.map Sum.inl e ∉ leave (completeEdges (V ⊕ Bool)) PW' :=
          fun h => (mem_leave.1 h).2 heW
        rw [hleaveW, Finset.mem_symmDiff, hinj.mem_finset_image] at h1
        apply h1
        refine Or.inl ⟨?_, hnotD⟩
        rw [mem_leave, mem_completeEdges, Sym2.isDiag_map Sum.inl_injective, enc, edgesOf_append,
          List.mem_append, mem_map_inl_edges]
        exact ⟨hnd, fun h => h.elim (fun h' => hP.not_mem_oneFactor h' heF) hnf⟩
      · have hnd2 := hpkW.nodup
        rw [hedgesW, List.nodup_append] at hnd2
        exact hnd2.2.2 _ (List.mem_map.2 ⟨e, he, rfl⟩) _ hk rfl
  -- the equivalence
  have hEq : EvenEquivOn {x | x ≠ α ∧ x ≠ β} F P F' P' := by
    refine ⟨equivOn_of_forall₂ (hFP.imp fun _ _ h => SwitchedCycle.agree h),
      fun x hx y hy _ => ?_⟩
    rcases hF'c with rfl | rfl
    · exact Iff.rfl
    · exact (mem_image_swap_off hx hy).symm
  exact ⟨F', P', ⟨hF'1, hpk'⟩, hF'c, hFP, hEq, hleave⟩

end Main

end Alspach
