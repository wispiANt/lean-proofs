module

public import Alspach.Defs
public import Mathlib.Combinatorics.SimpleGraph.Trails

@[expose] public section

open SimpleGraph
open scoped List

namespace Alspach

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- A simple cycle, presented by a based closed walk. -/
abbrev DecompCycle (G : SimpleGraph V) := Σ v : V, {p : G.Walk v v // p.IsCycle}

namespace DecompCycle

def edges (c : DecompCycle G) : List (Sym2 V) := c.2.1.edges

def verts (c : DecompCycle G) : Finset V := c.2.1.support.toFinset

end DecompCycle

private def EvenEdges (es : List (Sym2 V)) : Prop :=
  ∀ x : V, Even (es.countP fun e => x ∈ e)

private theorem trail_even {v : V} (p : G.Walk v v) (hp : p.IsTrail) : EvenEdges p.edges :=
  fun x => (hp.even_countP_edges_iff x).2 (by simp)

-- A longest trail in the given edges must close: otherwise its end has
-- odd used degree and even total degree, so an unused incident edge extends it.
private theorem exists_cycle_in_even {es : List (Sym2 V)} (he : es.Nodup)
    (hG : ∀ e ∈ es, e ∈ G.edgeSet) (hev : EvenEdges es) (hne : es ≠ []) :
    ∃ c : DecompCycle G, c.edges ⊆ es := by
  classical
  let P (n : ℕ) := ∃ u v : V, ∃ p : G.Walk u v,
    p.IsTrail ∧ p.edges ⊆ es ∧ p.length = n
  have le_len {u v : V} {p : G.Walk u v} (ht : p.IsTrail) (hs : p.edges ⊆ es) :
      p.length ≤ es.length := by
    have hsub : p.edges.toFinset ⊆ es.toFinset := by
      intro e he'
      exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp he'))
    simpa [List.toFinset_card_of_nodup ht.edges_nodup, List.toFinset_card_of_nodup he]
      using Finset.card_le_card hsub
  obtain ⟨e, hem⟩ := List.exists_mem_of_ne_nil es hne
  have hp₁ : P 1 := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h : G.Adj a b := hG _ hem
      refine ⟨a, b, .cons h .nil, by simp, ?_, rfl⟩
      intro f hf
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hf
      simpa [hf] using hem
  have h₁ : 1 ≤ es.length := List.length_pos_iff_ne_nil.mpr hne
  let n := Nat.findGreatest P es.length
  obtain ⟨u, v, p, ht, hs, hl⟩ : P n := Nat.findGreatest_spec h₁ hp₁
  have hn : 1 ≤ n := Nat.le_findGreatest h₁ hp₁
  have huv : u = v := by
    by_contra h
    have hodd : ¬Even (p.edges.countP fun e => v ∈ e) := by
      rw [ht.even_countP_edges_iff]
      simp [h]
    have hex : ∃ e ∈ es, v ∈ e ∧ e ∉ p.edges := by
      by_contra hno
      push Not at hno
      have hf : p.edges.toFinset.filter (v ∈ ·) = es.toFinset.filter (v ∈ ·) := by
        ext e
        simp only [Finset.mem_filter, List.mem_toFinset]
        exact ⟨fun ⟨hm, hv⟩ => ⟨hs hm, hv⟩, fun ⟨hm, hv⟩ => ⟨hno e hm hv, hv⟩⟩
      have hc := congrArg Finset.card hf
      rw [ht.edges_nodup.card_eq_countP, he.card_eq_countP] at hc
      exact hodd (hc ▸ hev v)
    obtain ⟨e, hm, hv, hnp⟩ := hex
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have ha : G.Adj v w := hG _ hm
    have ht' := ht.concat ha hnp
    have hs' : (p.concat ha).edges ⊆ es := by
      rw [Walk.edges_concat]
      intro f hf
      simp only [List.concat_eq_append, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact hs hf
      · exact hm
    have hp' : P (n + 1) := ⟨u, w, p.concat ha, ht', hs', by simp [hl]⟩
    exact Nat.findGreatest_is_greatest (P := P) (show n < n + 1 by omega)
      (by simpa [hl] using le_len ht' hs') hp'
  subst v
  have hp : p ≠ .nil := by
    intro h
    subst p
    simp at hl
    omega
  exact ⟨⟨u, p.cycleBypass, ht.isCycle_cycleBypass hp⟩,
    fun _ h => hs (p.edges_cycleBypass_subset_edges h)⟩

private theorem evenEdges_decompose (es : List (Sym2 V)) (he : es.Nodup)
    (hG : ∀ e ∈ es, e ∈ G.edgeSet) (hev : EvenEdges es) :
    ∃ cs : List (DecompCycle G), (cs.flatMap DecompCycle.edges).Perm es := by
  induction hlen : es.length using Nat.strong_induction_on generalizing es with
  | h n ih =>
    classical
    by_cases hem : es = []
    · subst es
      exact ⟨[], .refl _⟩
    obtain ⟨c, hc⟩ := exists_cycle_in_even he hG hev hem
    have hcn : c.edges.Nodup := c.2.2.isTrail.edges_nodup
    have hsub : c.edges <+~ es := by
      rw [List.subperm_ext_iff]
      intro e
      by_cases hm : e ∈ c.edges
      · simp [List.count_eq_one_of_mem hcn hm, List.count_eq_one_of_mem he (hc hm)]
      · simp [List.count_eq_zero_of_not_mem hm]
    let rest := es.diff c.edges
    have hpart : (c.edges ++ rest).Perm es :=
      List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp hsub)
    have hrlen : rest.length < n := by
      have h := hpart.length_eq
      have hcpos : 0 < c.edges.length := by
        unfold DecompCycle.edges
        rw [Walk.length_edges]
        exact Nat.lt_of_lt_of_le (by decide : 0 < 3) c.2.2.three_le_length
      simp only [List.length_append, hlen] at h
      omega
    have hrn : rest.Nodup := (List.nodup_append.mp (hpart.nodup_iff.mpr he)).2.1
    have hrG : ∀ e ∈ rest, e ∈ G.edgeSet := fun e hm => hG e (hpart.mem_iff.mp (by simp [hm]))
    have hrev : EvenEdges rest := by
      intro x
      have h := hpart.countP_eq (fun e => x ∈ e)
      rw [List.countP_append] at h
      have hcE := trail_even c.2.1 c.2.2.isTrail x
      have heE := hev x
      change Even (c.edges.countP fun e => x ∈ e) at hcE
      obtain ⟨k, hk⟩ := hcE
      obtain ⟨j, hj⟩ := heE
      refine ⟨j - k, ?_⟩
      omega
    obtain ⟨cs, hcs⟩ := ih rest.length hrlen rest hrn hrG hrev rfl
    exact ⟨c :: cs, (hcs.append_left c.edges).trans hpart⟩

private theorem three_paths {a x y z : V} (c : G.Walk a a)
    (hx : x ∈ c.support) (hy : y ∈ c.support) (hz : z ∈ c.support) :
    ∃ (p : G.Walk x y) (q : G.Walk y z) (r : G.Walk z x),
      (p.edges ++ q.edges ++ r.edges).Perm c.edges := by
  let w := c.rotate x hx
  have hy' : y ∈ w.support := (c.mem_support_rotate_iff x hx).2 hy
  have hz' : z ∈ w.support := (c.mem_support_rotate_iff x hx).2 hz
  let l := w.takeUntil y hy'
  let r := w.dropUntil y hy'
  have hw : l.append r = w := w.take_spec hy'
  have hs : z ∈ l.support ∨ z ∈ r.support :=
    (Walk.mem_support_append_iff l r).1 (hw ▸ hz')
  have he : (l.edges ++ r.edges).Perm c.edges := by
    rw [← Walk.edges_append, hw]
    exact (c.rotate_edges x hx).perm
  by_cases h : z ∈ r.support
  · refine ⟨l, r.takeUntil z h, r.dropUntil z h, ?_⟩
    rwa [List.append_assoc, ← Walk.edges_append, r.take_spec h]
  · have h' := hs.resolve_right h
    let l₁ := l.takeUntil z h'
    let l₂ := l.dropUntil z h'
    refine ⟨r.reverse, l₂.reverse, l₁.reverse, ?_⟩
    simp only [Walk.edges_reverse, ← List.reverse_append]
    refine (List.reverse_perm _).trans ?_
    rw [← List.append_assoc l₁.edges l₂.edges, ← Walk.edges_append, l.take_spec h']
    exact he

private theorem mix_perm {α : Type*} (a b c d e f : List α) :
    ((a ++ d) ++ (b ++ e) ++ (c ++ f)).Perm ((a ++ b ++ c) ++ (d ++ e ++ f)) := by
  apply Multiset.coe_eq_coe.mp
  simp only [← Multiset.coe_add]
  ac_rfl

private theorem closedTrail_decompose {v : V} (p : G.Walk v v) (ht : p.IsTrail)
    (hn : ¬p.Nil) : ∃ cs : List (DecompCycle G), cs ≠ [] ∧
      (cs.flatMap DecompCycle.edges).Perm p.edges := by
  obtain ⟨cs, hcs⟩ := evenEdges_decompose (G := G) p.edges ht.edges_nodup
    (fun _ h => p.edges_subset_edgeSet h) (trail_even p ht)
  refine ⟨cs, fun h => hn (Walk.edges_eq_nil.mp ?_), hcs⟩
  subst cs
  simpa using hcs.symm

-- Cut both cycles at three common vertices. Match the segments with the
-- same endpoints, reversing one in each pair to form three closed trails.
private theorem split_two (a b : DecompCycle G) (hd : (a.edges ++ b.edges).Nodup)
    (hbad : 2 < (a.verts ∩ b.verts).card) :
    ∃ cs : List (DecompCycle G), 3 ≤ cs.length ∧
      (cs.flatMap DecompCycle.edges).Perm (a.edges ++ b.edges) := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hbad
  simp only [Finset.mem_inter, DecompCycle.verts, List.mem_toFinset] at hx hy hz
  obtain ⟨p, q, r, ha⟩ := three_paths a.2.1 hx.1 hy.1 hz.1
  obtain ⟨p', q', r', hb⟩ := three_paths b.2.1 hx.2 hy.2 hz.2
  let A := p.append p'.reverse
  let B := q.append q'.reverse
  let C := r.append r'.reverse
  have hm : (A.edges ++ B.edges ++ C.edges).Perm (a.edges ++ b.edges) := by
    simp only [A, B, C, Walk.edges_append, Walk.edges_reverse]
    refine (((List.reverse_perm _).append_left p.edges).append
      ((List.reverse_perm _).append_left q.edges) |>.append
      ((List.reverse_perm _).append_left r.edges)).trans ?_
    exact (mix_perm ..).trans (ha.append hb)
  have hnd := hm.nodup_iff.mpr hd
  obtain ⟨hAB, hC, _⟩ := List.nodup_append.mp hnd
  obtain ⟨hA, hB, _⟩ := List.nodup_append.mp hAB
  obtain ⟨as, has, hpa⟩ := closedTrail_decompose A ⟨hA⟩ (by
    intro h
    have he := Walk.edges_eq_nil.mpr h
    simp only [A, Walk.edges_append, List.append_eq_nil_iff] at he
    exact Walk.not_nil_of_ne hxy (Walk.edges_eq_nil.mp he.1))
  obtain ⟨bs, hbs, hpb⟩ := closedTrail_decompose B ⟨hB⟩ (by
    intro h
    have he := Walk.edges_eq_nil.mpr h
    simp only [B, Walk.edges_append, List.append_eq_nil_iff] at he
    exact Walk.not_nil_of_ne hyz (Walk.edges_eq_nil.mp he.1))
  obtain ⟨cs, hcs, hpc⟩ := closedTrail_decompose C ⟨hC⟩ (by
    intro h
    have he := Walk.edges_eq_nil.mpr h
    simp only [C, Walk.edges_append, List.append_eq_nil_iff] at he
    exact Walk.not_nil_of_ne hxz.symm (Walk.edges_eq_nil.mp he.1))
  refine ⟨as ++ bs ++ cs, ?_, ?_⟩
  · simp only [List.length_append]
    have ha := List.length_pos_iff_ne_nil.mpr has
    have hb := List.length_pos_iff_ne_nil.mpr hbs
    have hc := List.length_pos_iff_ne_nil.mpr hcs
    omega
  · simpa only [List.flatMap_append] using ((hpa.append hpb).append hpc).trans hm

private theorem bad_pair {α : Type*} {R : α → α → Prop} {l : List α}
    (h : ¬l.Pairwise R) : ∃ a b rest, (a :: b :: rest).Perm l ∧ ¬R a b := by
  classical
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : ∀ b ∈ t, R a b
    · obtain ⟨b, c, rest, hp, hn⟩ := ih (fun ht => h ⟨ha, ht⟩)
      refine ⟨b, c, a :: rest, ?_, hn⟩
      exact (List.Perm.swap a c rest |>.cons b).trans
        ((List.Perm.swap a b (c :: rest)).trans (hp.cons a))
    · push Not at ha
      obtain ⟨b, hb, hn⟩ := ha
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
      exact ⟨a, b, l₁ ++ l₂, List.perm_middle.symm.cons a, hn⟩

omit [DecidableEq V] in
private theorem cycle_count_le_edge_count (cs : List (DecompCycle G)) :
    cs.length ≤ (cs.flatMap DecompCycle.edges).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have h : 3 ≤ c.edges.length := by
      simpa [DecompCycle.edges] using c.2.2.three_le_length
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

/-- Bryant–Horsley–Pettersson (2014), Lemma 39: every finite even graph has a
cycle decomposition in which any two cycles share at most two vertices.
The permutation records each edge exactly once. -/
theorem evenGraphDecomp39 [Fintype V] [DecidableRel G.Adj]
    (h : ∀ x, Even (G.degree x)) :
    ∃ cs : List (DecompCycle G),
      (cs.flatMap DecompCycle.edges).Perm G.edgeFinset.toList ∧
      cs.Pairwise (fun a b => (a.verts ∩ b.verts).card ≤ 2) := by
  classical
  let es := G.edgeFinset.toList
  have he : es.Nodup := Finset.nodup_toList _
  have hg : ∀ e ∈ es, e ∈ G.edgeSet := by simp [es]
  have hev : EvenEdges es := by
    intro x
    rw [← he.card_eq_countP]
    change Even ((G.edgeFinset.toList.toFinset.filter (x ∈ ·)).card)
    rw [Finset.toList_toFinset, ← incidenceFinset_eq_filter, card_incidenceFinset_eq_degree]
    exact h x
  let P (n : ℕ) := ∃ cs : List (DecompCycle G),
    cs.length = n ∧ (cs.flatMap DecompCycle.edges).Perm es
  have bound {cs : List (DecompCycle G)} (hp : (cs.flatMap DecompCycle.edges).Perm es) :
      cs.length ≤ es.length := (cycle_count_le_edge_count cs).trans_eq hp.length_eq
  obtain ⟨cs, hcs⟩ := evenEdges_decompose es he hg hev
  let n := Nat.findGreatest P es.length
  obtain ⟨ds, hdlen, hd⟩ : P n := Nat.findGreatest_spec (bound hcs) ⟨cs, rfl, hcs⟩
  refine ⟨ds, hd, ?_⟩
  by_contra hn
  obtain ⟨a, b, rest, hperm, hab⟩ := bad_pair hn
  have hp := (hperm.flatMap_right DecompCycle.edges).trans hd
  simp only [List.flatMap_cons] at hp
  have hpair : (a.edges ++ b.edges).Nodup := by
    have hnd := hp.nodup_iff.mpr he
    rw [← List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).1
  obtain ⟨ys, hylen, hy⟩ := split_two a b hpair (Nat.lt_of_not_ge hab)
  have hy' : ((ys ++ rest).flatMap DecompCycle.edges).Perm es := by
    rw [List.flatMap_append]
    exact (hy.append_right _).trans (by simpa only [List.append_assoc] using hp)
  have hlen : n < (ys ++ rest).length := by
    have hh := hperm.length_eq
    simp only [List.length_cons, hdlen] at hh
    simp only [List.length_append]
    omega
  exact Nat.findGreatest_is_greatest (P := P) hlen (bound hy') ⟨ys ++ rest, rfl, hy'⟩

end Alspach
