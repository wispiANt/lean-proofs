module

public import Alspach.Thomason

@[expose] public section

/-!
# Thomason for subdivisions: the step Long Lemma 3.4 uses

Long (Bryant–Horsley 2009), proof of Lemma 3.4: the leave `L = A₁ ∪ A₂` is a subdivision of a
4-regular multigraph `G` on the `k ≥ 2` shared vertices; decompositions of `L` into two cycles
correspond to Hamilton decompositions of `G`; by Theorem 3.1 there is a second one.

Here this is proved directly on `L`, at the edge-set level: `L` is a loopless multigraph
(`Vs, Es, s, t`) whose vertices all have degree 2 or 4, with at least two of degree 4.
`Cyc H`: `H` is nonempty, every vertex has degree 0 or 2 in `H`, and the vertices of positive
degree are connected in `H` (a cycle, as an edge set). `Dec H`: `H ⊆ Es`, `H` and `Es \ H` are
cycles. `sub_second_decomposition`: every `Dec H₀` has a `Dec H₁` with `H₁ ≠ H₀, Es \ H₀`.

Proof: induction on `|Vs|`, suppressing a degree-2 vertex `u` (edges `u p`, `u q` become one edge
`p q`; `p ≠ q` because `k ≥ 2`); with no degree-2 vertex the graph is 4-regular and `Dec` is
`HP`, so `second_decomposition` (`≥ 3` vertices) or `second_decomposition_two` applies.
-/

namespace Alspach.Thomason

open Finset
open scoped Classical

noncomputable section

variable {V E : Type*}

/-- `H` is (the edge set of) a cycle on `Vs`. -/
def Cyc (Vs : Finset V) (s t : E → V) (H : Finset E) : Prop :=
  H.Nonempty ∧ (∀ v ∈ Vs, deg s t H v = 0 ∨ deg s t H v = 2) ∧
    ∀ x ∈ Vs, ∀ y ∈ Vs, 0 < deg s t H x → 0 < deg s t H y →
      Relation.ReflTransGen (Adj s t H) x y

/-- `{H, Es \ H}` is a decomposition of `Es` into two cycles. -/
def Dec (Vs : Finset V) (Es : Finset E) (s t : E → V) (H : Finset E) : Prop :=
  H ⊆ Es ∧ Cyc Vs s t H ∧ Cyc Vs s t (Es \ H)

theorem Dec.compl {Vs : Finset V} {Es : Finset E} {s t : E → V} {H : Finset E}
    (h : Dec Vs Es s t H) : Dec Vs Es s t (Es \ H) :=
  ⟨sdiff_subset, h.2.2, by rw [Finset.sdiff_sdiff_eq_self h.1]; exact h.2.1⟩

theorem deg_pos_of_mem {s t : E → V} {H : Finset E} {e : E} {v : V} (he : e ∈ H)
    (hv : s e = v ∨ t e = v) : 0 < deg s t H v := by
  have h1 : 0 < inc s t v e := by
    unfold inc
    rcases hv with h | h
    · rw [if_pos h]; omega
    · rw [if_pos h]; omega
  have h2 : inc s t v e ≤ deg s t H v :=
    single_le_sum (f := fun e => inc s t v e) (fun _ _ => Nat.zero_le _) he
  omega

theorem deg_sdiff {s t : E → V} {H Es : Finset E} (h : H ⊆ Es) (v : V) :
    deg s t (Es \ H) v + deg s t H v = deg s t Es v := sum_sdiff h

theorem inc_eq_one {s t : E → V} {v : V} {e : E} (hst : s e ≠ t e) (h : inc s t v e ≠ 0) :
    inc s t v e = 1 := by
  unfold inc at h ⊢
  by_cases hs : s e = v <;> by_cases ht : t e = v
  · exact absurd (hs.trans ht.symm) hst
  · simp [hs, ht]
  · simp [hs, ht]
  · simp [hs, ht] at h

theorem ne_of_inc_zero {s t : E → V} {u : V} {e : E} (h : inc s t u e = 0) :
    s e ≠ u ∧ t e ≠ u := by
  unfold inc at h
  constructor
  · intro h'; simp [h'] at h
  · intro h'; simp [h'] at h

theorem cyc_split {Vs : Finset V} {s t s' t' : E → V} {H : Finset E} {a b : E} {u : V}
    (hWF : ∀ e ∈ H, s e ∈ Vs ∧ t e ∈ Vs)
    (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hau : inc s t u a = 1) (hbu : inc s t u b = 1)
    (hoth : ∀ e ∈ H, e ≠ a → e ≠ b → inc s t u e = 0)
    (hs' : ∀ e ∈ H, e ≠ a → s' e = s e) (ht' : ∀ e ∈ H, e ≠ a → t' e = t e)
    (hsa : s' a = other s t u a) (hta : t' a = other s t u b) :
    Cyc Vs s t H ↔ Cyc (Vs.erase u) s' t' (H.erase b) := by
  have hpu : other s t u a ≠ u := other_ne hau
  have hqu : other s t u b ≠ u := other_ne hbu
  have hea := ends_of_inc_one hau
  have heb := ends_of_inc_one hbu
  have ha' : a ∈ H.erase b := mem_erase.2 ⟨hab, ha⟩
  have hpq' : Adj s' t' (H.erase b) (other s t u a) (other s t u b) :=
    ⟨a, ha', Or.inl ⟨hsa, hta⟩⟩
  have hup : Adj s t H u (other s t u a) := ⟨a, ha, hea⟩
  have huq : Adj s t H u (other s t u b) := ⟨b, hb, heb⟩
  have hpV : other s t u a ∈ Vs := by
    rcases hea with ⟨_, h⟩ | ⟨h, _⟩
    · rw [← h]; exact (hWF a ha).2
    · rw [← h]; exact (hWF a ha).1
  have hnt : ∀ e ∈ H, e ≠ a → e ≠ b → s e ≠ u ∧ t e ≠ u :=
    fun e he h1 h2 => ne_of_inc_zero (hoth e he h1 h2)
  have hdeg' : ∀ v, v ≠ u → deg s' t' (H.erase b) v = deg s t H v :=
    fun v hv => deg_split ha hb hab hau hbu hs' ht' hsa hta hv
  have hpdeg : 0 < deg s t H (other s t u a) := by
    apply deg_pos_of_mem ha
    rcases hea with ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  constructor
  · rintro ⟨_, hdeg, hcon⟩
    refine ⟨⟨a, ha'⟩, fun v hv => ?_, fun x hx y hy hx0 hy0 => ?_⟩
    · rw [hdeg' v (ne_of_mem_erase hv)]; exact hdeg v (mem_of_mem_erase hv)
    · have hstep : ∀ y z, Adj s t H y z → Relation.ReflTransGen (Adj s' t' (H.erase b))
          (proj u (other s t u a) y) (proj u (other s t u a) z) := by
        rintro y z ⟨e, he, hyz⟩
        by_cases hea' : e = a
        · rw [hea'] at hyz
          obtain ⟨hy', hz'⟩ := ends_mem hyz hea
          exact rtg_pair (.single hpq') (.single (adj_symm hpq'))
            (Or.inl (proj_of_mem hpu hy')) (Or.inl (proj_of_mem hpu hz'))
        · by_cases heb' : e = b
          · rw [heb'] at hyz
            obtain ⟨hy', hz'⟩ := ends_mem hyz heb
            exact rtg_pair (.single hpq') (.single (adj_symm hpq'))
              (proj_of_mem2 hqu hy') (proj_of_mem2 hqu hz')
          · obtain ⟨h1, h2⟩ := hnt e he hea' heb'
            have hs1 := hs' e he hea'
            have ht1 := ht' e he hea'
            refine .single ⟨e, mem_erase.2 ⟨heb', he⟩, ?_⟩
            rcases hyz with ⟨hy1, hz1⟩ | ⟨hz1, hy1⟩
            · rw [← hy1, ← hz1, proj_ne h1, proj_ne h2]; exact Or.inl ⟨hs1, ht1⟩
            · rw [← hy1, ← hz1, proj_ne h2, proj_ne h1]; exact Or.inr ⟨hs1, ht1⟩
      rw [hdeg' x (ne_of_mem_erase hx)] at hx0
      rw [hdeg' y (ne_of_mem_erase hy)] at hy0
      have := rtg_lift (proj u (other s t u a)) hstep
        (hcon x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hx0 hy0)
      rwa [proj_ne (ne_of_mem_erase hx), proj_ne (ne_of_mem_erase hy)] at this
  · rintro ⟨_, hdeg, hcon⟩
    refine ⟨⟨a, ha⟩, fun v hv => ?_, fun x hx y hy hx0 hy0 => ?_⟩
    · by_cases hvu : v = u
      · right; rw [hvu]; exact deg_u ha hb hab hau hbu hoth
      · rw [← hdeg' v hvu]; exact hdeg v (mem_erase.2 ⟨hvu, hv⟩)
    · have hpq : Relation.ReflTransGen (Adj s t H) (other s t u a) (other s t u b) :=
        (Relation.ReflTransGen.single (adj_symm hup)).tail huq
      have hstep : ∀ y z, Adj s' t' (H.erase b) y z →
          Relation.ReflTransGen (Adj s t H) (id y) (id z) := by
        rintro y z ⟨e, he, hyz⟩
        have heH := mem_of_mem_erase he
        by_cases hea' : e = a
        · rw [hea'] at hyz
          have hends : (s' a = other s t u a ∧ t' a = other s t u b) ∨
              (s' a = other s t u b ∧ t' a = other s t u a) := Or.inl ⟨hsa, hta⟩
          obtain ⟨hy', hz'⟩ := ends_mem hyz hends
          exact rtg_pair hpq (rtg_symm hpq) hy' hz'
        · refine .single ⟨e, heH, ?_⟩
          rw [← hs' e heH hea', ← ht' e heH hea']; exact hyz
      have hoff : ∀ w ∈ Vs, 0 < deg s t H w →
          Relation.ReflTransGen (Adj s t H) w (proj u (other s t u a) w) ∧
          proj u (other s t u a) w ∈ Vs.erase u ∧
          0 < deg s' t' (H.erase b) (proj u (other s t u a) w) := by
        intro w hw hw0
        by_cases hwu : w = u
        · rw [hwu, proj_self]
          exact ⟨.single hup, mem_erase.2 ⟨hpu, hpV⟩, by rw [hdeg' _ hpu]; exact hpdeg⟩
        · rw [proj_ne hwu]
          exact ⟨.refl, mem_erase.2 ⟨hwu, hw⟩, by rw [hdeg' _ hwu]; exact hw0⟩
      obtain ⟨hx1, hx2, hx3⟩ := hoff x hx hx0
      obtain ⟨hy1, hy2, hy3⟩ := hoff y hy hy0
      have hmid := rtg_lift id hstep (hcon _ hx2 _ hy2 hx3 hy3)
      exact (hx1.trans hmid).trans (rtg_symm hy1)

theorem cyc_same {Vs : Finset V} {s t s' t' : E → V} {H : Finset E} {u : V}
    (hnot : ∀ e ∈ H, inc s t u e = 0)
    (hs' : ∀ e ∈ H, s' e = s e) (ht' : ∀ e ∈ H, t' e = t e) :
    Cyc Vs s t H ↔ Cyc (Vs.erase u) s' t' H := by
  have hdeg : ∀ v, deg s' t' H v = deg s t H v :=
    fun v => sum_congr rfl (fun e he => inc_congr (hs' e he) (ht' e he))
  have hu0 : deg s t H u = 0 := sum_eq_zero hnot
  have hrel : Adj s' t' H = Adj s t H := by
    funext x y
    apply propext
    constructor
    · rintro ⟨e, he, h⟩; exact ⟨e, he, by rwa [hs' e he, ht' e he] at h⟩
    · rintro ⟨e, he, h⟩; exact ⟨e, he, by rwa [hs' e he, ht' e he]⟩
  unfold Cyc
  rw [hrel]
  simp only [hdeg]
  constructor
  · rintro ⟨hne, hd, hc⟩
    exact ⟨hne, fun v hv => hd v (mem_of_mem_erase hv),
      fun x hx y hy hx0 hy0 => hc x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hx0 hy0⟩
  · rintro ⟨hne, hd, hc⟩
    refine ⟨hne, fun v hv => ?_, fun x hx y hy hx0 hy0 => ?_⟩
    · by_cases hvu : v = u
      · left; rw [hvu]; exact hu0
      · exact hd v (mem_erase.2 ⟨hvu, hv⟩)
    · have hxu : x ≠ u := by rintro rfl; omega
      have hyu : y ≠ u := by rintro rfl; omega
      exact hc x (mem_erase.2 ⟨hxu, hx⟩) y (mem_erase.2 ⟨hyu, hy⟩) hx0 hy0

/-! ### The 4-regular base -/

theorem two_vertex_ham {Vs : Finset V} {Es : Finset E} {s t : E → V} (hcard : Vs.card = 2)
    (hWF : WF Vs Es s t) (hReg : Reg4 Vs Es s t) (hloop : ∀ e ∈ Es, s e ≠ t e) :
    Es.card = 4 ∧ ∀ K ⊆ Es, IsHam Vs s t K ↔ K.card = 2 := by
  obtain ⟨v1, v2, h12, hV⟩ := card_eq_two.1 hcard
  have hv1 : v1 ∈ Vs := by rw [hV]; simp
  have htouch : ∀ e ∈ Es, ∀ v ∈ Vs, s e = v ∨ t e = v := by
    intro e he v hv
    have hs := (hWF e he).1
    have ht := (hWF e he).2
    have hne := hloop e he
    rw [hV] at hs ht hv
    simp only [mem_insert, mem_singleton] at hs ht hv
    rcases hv with rfl | rfl <;> rcases hs with h | h <;> rcases ht with h' | h' <;>
      first
        | exact Or.inl h
        | exact Or.inr h'
        | exact absurd (h.trans h'.symm) hne
  have hdeg : ∀ K ⊆ Es, ∀ v ∈ Vs, deg s t K v = K.card := by
    intro K hK v hv
    rw [deg_eq_card (fun e he => hloop e (hK he)),
      filter_true_of_mem (fun e he => htouch e (hK he) v hv)]
  refine ⟨?_, ?_⟩
  · have := hReg v1 hv1
    rwa [hdeg Es (Subset.refl _) v1 hv1] at this
  · intro K hK
    constructor
    · intro h; exact (hdeg K hK v1 hv1).symm.trans (h.1 v1 hv1)
    · intro h
      refine ⟨fun v hv => (hdeg K hK v hv).trans h, ?_⟩
      obtain ⟨e, he⟩ : K.Nonempty := by rw [← card_pos, h]; norm_num
      have hadj : Adj s t K (s e) (t e) := adj_mem he
      intro a ha b hb
      have hse := (hWF e (hK he)).1
      have hte := (hWF e (hK he)).2
      have hne := hloop e (hK he)
      rw [hV] at ha hb hse hte
      simp only [mem_insert, mem_singleton] at ha hb hse hte
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact .refl
      · rcases hse with h | h <;> rcases hte with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [← h, ← h']; exact .single hadj
        · rw [← h, ← h']; exact .single (adj_symm hadj)
        · exact absurd (h.trans h'.symm) hne
      · rcases hse with h | h <;> rcases hte with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [← h, ← h']; exact .single (adj_symm hadj)
        · rw [← h, ← h']; exact .single hadj
        · exact absurd (h.trans h'.symm) hne
      · exact .refl

/-- **Long Theorem 3.1** on 2 vertices (4 parallel edges; there are 3 decompositions). -/
theorem second_decomposition_two {Vs : Finset V} {Es : Finset E} {s t : E → V}
    (hcard : Vs.card = 2) (hWF : WF Vs Es s t) (hReg : Reg4 Vs Es s t) {H0 : Finset E}
    (hH0 : H0 ∈ HP Vs Es s t) : ∃ H1 ∈ HP Vs Es s t, H1 ≠ H0 ∧ H1 ≠ Es \ H0 := by
  have hloop := noloop (by omega) hWF hH0
  obtain ⟨hEs, hham⟩ := two_vertex_ham hcard hWF hReg hloop
  obtain ⟨hsub, hA, hB⟩ := mem_HP.1 hH0
  have hc0 := (hham H0 hsub).1 hA
  have hc1 := (hham _ sdiff_subset).1 hB
  obtain ⟨a, ha⟩ : H0.Nonempty := by rw [← card_pos, hc0]; norm_num
  obtain ⟨c, hc⟩ : (Es \ H0).Nonempty := by rw [← card_pos, hc1]; norm_num
  obtain ⟨hcE, hcH⟩ := mem_sdiff.1 hc
  have hac : a ≠ c := fun h => hcH (h ▸ ha)
  have hsub1 : ({a, c} : Finset E) ⊆ Es := by
    intro e he
    rw [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact hsub ha
    · exact hcE
  have hc2 : ({a, c} : Finset E).card = 2 := card_pair hac
  have hcc : (Es \ {a, c}).card = 2 := by
    have := card_sdiff_add_card_eq_card hsub1; omega
  refine ⟨{a, c}, mem_HP.2 ⟨hsub1, (hham _ hsub1).2 hc2, (hham _ sdiff_subset).2 hcc⟩, ?_, ?_⟩
  · intro h; apply hcH; rw [← h]; simp
  · intro h
    have : a ∈ Es \ H0 := by rw [← h]; simp
    exact (mem_sdiff.1 this).2 ha

theorem dec_iff_HP {Vs : Finset V} {Es : Finset E} {s t : E → V} (hReg : Reg4 Vs Es s t)
    (hne : Vs.Nonempty) {H : Finset E} : Dec Vs Es s t H ↔ H ∈ HP Vs Es s t := by
  constructor
  · rintro ⟨hsub, ⟨_, hd1, hc1⟩, ⟨_, hd2, hc2⟩⟩
    have h2 : ∀ v ∈ Vs, deg s t H v = 2 ∧ deg s t (Es \ H) v = 2 := by
      intro v hv
      have := deg_sdiff (s := s) (t := t) hsub v
      have h4 := hReg v hv
      rcases hd1 v hv with h | h <;> rcases hd2 v hv with h' | h' <;>
        exact ⟨by omega, by omega⟩
    refine mem_HP.2 ⟨hsub, ⟨fun v hv => (h2 v hv).1, fun x hx y hy => hc1 x hx y hy ?_ ?_⟩,
      ⟨fun v hv => (h2 v hv).2, fun x hx y hy => hc2 x hx y hy ?_ ?_⟩⟩
    · rw [(h2 x hx).1]; norm_num
    · rw [(h2 y hy).1]; norm_num
    · rw [(h2 x hx).2]; norm_num
    · rw [(h2 y hy).2]; norm_num
  · intro h
    obtain ⟨hsub, hA, hB⟩ := mem_HP.1 h
    obtain ⟨v, hv⟩ := hne
    have toCyc : ∀ K : Finset E, IsHam Vs s t K → Cyc Vs s t K := by
      intro K hK
      refine ⟨?_, fun w hw => Or.inr (hK.1 w hw), fun x hx y hy _ _ => hK.2 x hx y hy⟩
      rw [nonempty_iff_ne_empty]; rintro rfl
      have := hK.1 v hv; simp [deg] at this
    exact ⟨hsub, toCyc H hA, toCyc _ hB⟩

/-! ### Suppressing a degree-2 vertex -/

/-- The statement, for graphs on `n` vertices. -/
def SubGood (V : Type*) (E : Type*) (n : ℕ) : Prop :=
  ∀ (Vs : Finset V) (Es : Finset E) (s t : E → V), Vs.card = n →
    WF Vs Es s t → (∀ e ∈ Es, s e ≠ t e) →
    (∀ v ∈ Vs, deg s t Es v = 2 ∨ deg s t Es v = 4) →
    2 ≤ (Vs.filter (fun v => deg s t Es v = 4)).card →
    ∀ H0, Dec Vs Es s t H0 → ∃ H1, Dec Vs Es s t H1 ∧ H1 ≠ H0 ∧ H1 ≠ Es \ H0

theorem erase_sdiff_erase {Es K : Finset E} {b : E} (hb : b ∈ K) :
    (Es.erase b) \ (K.erase b) = Es \ K := by
  ext e; simp only [mem_sdiff, mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, fun h => h3 ⟨h1, h⟩⟩
  · rintro ⟨h2, h3⟩
    refine ⟨⟨?_, h2⟩, fun h => h3 h.2⟩
    rintro rfl; exact h3 hb

theorem sdiff_insert_eq {Es J : Finset E} {b : E} :
    Es \ insert b J = (Es.erase b) \ J := by
  ext e; simp only [mem_sdiff, mem_insert, mem_erase, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h2, h1⟩, h3⟩
  · rintro ⟨⟨h2, h1⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem reduce {n : ℕ} (ih : SubGood V E n)
    {Vs : Finset V} {Es : Finset E} {s t : E → V} (hcard : Vs.card = n + 1)
    (hWF : WF Vs Es s t) (hloop : ∀ e ∈ Es, s e ≠ t e)
    (h24 : ∀ v ∈ Vs, deg s t Es v = 2 ∨ deg s t Es v = 4)
    (hk : 2 ≤ (Vs.filter (fun v => deg s t Es v = 4)).card)
    {u : V} (hu : u ∈ Vs) (hu2 : deg s t Es u = 2)
    {H0 : Finset E} (hH0 : Dec Vs Es s t H0) :
    ∃ H1, Dec Vs Es s t H1 ∧ H1 ≠ H0 ∧ H1 ≠ Es \ H0 := by
  -- the two edges at `u`
  have hS : (star s t Es u).card = 2 := by rw [star, ← deg_eq_card hloop]; exact hu2
  obtain ⟨a, b, hab, hSab⟩ := card_eq_two.1 hS
  have haS : a ∈ star s t Es u := by rw [hSab]; simp
  have hbS : b ∈ star s t Es u := by rw [hSab]; simp
  obtain ⟨haE, hau'⟩ := mem_star.1 haS
  obtain ⟨hbE, hbu'⟩ := mem_star.1 hbS
  have hau : inc s t u a = 1 := inc_one (hloop a haE) hau'
  have hbu : inc s t u b = 1 := inc_one (hloop b hbE) hbu'
  have hoff : ∀ e ∈ Es, e ≠ a → e ≠ b → inc s t u e = 0 := by
    intro e he h1 h2
    apply inc_zero
    intro hte
    have hm : e ∈ star s t Es u := mem_star.2 ⟨he, hte⟩
    rw [hSab, mem_insert, mem_singleton] at hm
    rcases hm with h | h
    · exact h1 h
    · exact h2 h
  have hea := ends_of_inc_one hau
  have heb := ends_of_inc_one hbu
  have hpu : other s t u a ≠ u := other_ne hau
  have hqu : other s t u b ≠ u := other_ne hbu
  have othV : ∀ e ∈ Es, inc s t u e = 1 → other s t u e ∈ Vs.erase u := by
    intro e he h1
    refine mem_erase.2 ⟨other_ne h1, ?_⟩
    rcases ends_of_inc_one h1 with ⟨_, h2⟩ | ⟨h2, _⟩
    · rw [← h2]; exact (hWF e he).2
    · rw [← h2]; exact (hWF e he).1
  -- reduce to the part containing `a`
  suffices key : ∀ K, Dec Vs Es s t K → a ∈ K →
      ∃ H1, Dec Vs Es s t H1 ∧ H1 ≠ K ∧ H1 ≠ Es \ K by
    by_cases haH : a ∈ H0
    · exact key H0 hH0 haH
    · obtain ⟨H1, h1, h2, h3⟩ := key (Es \ H0) hH0.compl (mem_sdiff.2 ⟨haE, haH⟩)
      refine ⟨H1, h1, ?_, h2⟩
      rwa [Finset.sdiff_sdiff_eq_self hH0.1] at h3
  intro K hK haK
  have hbK : b ∈ K := by
    by_contra hbK
    have hd : deg s t K u = 1 := by
      have e1 : inc s t u a + ∑ e ∈ K.erase a, inc s t u e = deg s t K u :=
        add_sum_erase K (inc s t u) haK
      have e2 : ∑ e ∈ K.erase a, inc s t u e = 0 := by
        apply sum_eq_zero; intro e he
        exact hoff e (hK.1 (mem_of_mem_erase he)) (ne_of_mem_erase he)
          (fun h => hbK (h ▸ mem_of_mem_erase he))
      omega
    rcases hK.2.1.2.1 u hu with h | h <;> omega
  -- `p ≠ q`, since there are two vertices of degree 4
  have hpq : other s t u a ≠ other s t u b := by
    intro hpq
    have heb' := heb
    rw [← hpq] at heb'
    have hpV : other s t u a ∈ Vs := mem_of_mem_erase (othV a haE hau)
    have hpa : inc s t (other s t u a) a = 1 := inc_one (hloop a haE) (by
      rcases hea with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl h)
    have hpb : inc s t (other s t u a) b = 1 := inc_one (hloop b hbE) (by
      rcases heb' with ⟨_, h⟩ | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl h)
    have hdegp : deg s t K (other s t u a) = 2 := by
      rcases hK.2.1.2.1 _ hpV with h | h
      · have := deg_pos_of_mem (s := s) (t := t) haK (v := other s t u a) (by
          rcases hea with ⟨_, h⟩ | ⟨h, _⟩
          · exact Or.inr h
          · exact Or.inl h)
        omega
      · exact h
    have hpK : ∀ f ∈ K, f ≠ a → f ≠ b → inc s t (other s t u a) f = 0 := by
      intro f hf h1 h2
      by_contra hne
      have hf1 := inc_eq_one (hloop f (hK.1 hf)) hne
      have := three_le_deg haK hbK hf hab (Ne.symm h1) (Ne.symm h2) hpa hpb hf1
      omega
    have hstay : ∀ y, Relation.ReflTransGen (Adj s t K) u y → y = u ∨ y = other s t u a := by
      intro y hy
      induction hy with
      | refl => exact Or.inl rfl
      | @tail c d _ hcd ih =>
        obtain ⟨f, hf, hfe⟩ := hcd
        have hfc : s f = c ∨ t f = c := by
          rcases hfe with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Or.inl h1
          · exact Or.inr h2
        have hfab : f = a ∨ f = b := by
          by_contra hn
          push_neg at hn
          have h1 := inc_one (hloop f (hK.1 hf)) hfc
          rcases ih with rfl | rfl
          · have := hoff f (hK.1 hf) hn.1 hn.2; omega
          · have := hpK f hf hn.1 hn.2; omega
        rcases hfab with rfl | rfl
        · exact (ends_mem hfe hea).2
        · exact (ends_mem hfe heb').2
    obtain ⟨w, hwF, hwp⟩ :=
      exists_ne_mem (by omega : 1 < (Vs.filter (fun v => deg s t Es v = 4)).card) (other s t u a)
    obtain ⟨hwV, hw4⟩ := mem_filter.1 hwF
    have hwu : w ≠ u := by rintro rfl; omega
    have hw0 : deg s t K w = 0 := by
      rcases hK.2.1.2.1 w hwV with h | h
      · exact h
      · exfalso
        have hu0 : 0 < deg s t K u := deg_pos_of_mem haK hau'
        rcases hstay w (hK.2.1.2.2 u hu w hwV hu0 (by omega)) with h' | h'
        · exact hwu h'
        · exact hwp h'
    have hsum := deg_sdiff (s := s) (t := t) hK.1 w
    rcases hK.2.2.2.1 w hwV with h | h <;> omega
  -- the suppressed graph
  obtain ⟨s', hs'⟩ : ∃ f : E → V, f = fun e => if e = a then other s t u a else s e := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ f : E → V, f = fun e => if e = a then other s t u b else t e := ⟨_, rfl⟩
  have hs'a : s' a = other s t u a := by rw [hs']; simp
  have ht'a : t' a = other s t u b := by rw [ht']; simp
  have hs'e : ∀ e, e ≠ a → s' e = s e := by intro e h; rw [hs']; simp [h]
  have ht'e : ∀ e, e ≠ a → t' e = t e := by intro e h; rw [ht']; simp [h]
  have hdeg' : ∀ v, v ≠ u → deg s' t' (Es.erase b) v = deg s t Es v :=
    fun v hv => deg_split haE hbE hab hau hbu (fun e _ h => hs'e e h) (fun e _ h => ht'e e h)
      hs'a ht'a hv
  have hcard' : (Vs.erase u).card = n := by have := card_erase_of_mem hu; omega
  have hWF' : WF (Vs.erase u) (Es.erase b) s' t' := by
    intro e he
    have heE := mem_of_mem_erase he
    have heb := ne_of_mem_erase he
    by_cases hea : e = a
    · rw [hea, hs'a, ht'a]; exact ⟨othV a haE hau, othV b hbE hbu⟩
    · obtain ⟨h1, h2⟩ := ne_of_inc_zero (hoff e heE hea heb)
      rw [hs'e e hea, ht'e e hea]
      exact ⟨mem_erase.2 ⟨h1, (hWF e heE).1⟩, mem_erase.2 ⟨h2, (hWF e heE).2⟩⟩
  have hloop' : ∀ e ∈ Es.erase b, s' e ≠ t' e := by
    intro e he
    by_cases hea : e = a
    · rw [hea, hs'a, ht'a]; exact hpq
    · rw [hs'e e hea, ht'e e hea]; exact hloop e (mem_of_mem_erase he)
  have h24' : ∀ v ∈ Vs.erase u, deg s' t' (Es.erase b) v = 2 ∨ deg s' t' (Es.erase b) v = 4 := by
    intro v hv
    rw [hdeg' v (ne_of_mem_erase hv)]; exact h24 v (mem_of_mem_erase hv)
  have hF : (Vs.erase u).filter (fun v => deg s' t' (Es.erase b) v = 4) =
      Vs.filter (fun v => deg s t Es v = 4) := by
    ext v; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hvu, hv⟩, h4⟩; exact ⟨hv, by rwa [hdeg' v hvu] at h4⟩
    · rintro ⟨hv, h4⟩
      have hvu : v ≠ u := by rintro rfl; omega
      exact ⟨⟨hvu, hv⟩, by rwa [hdeg' v hvu]⟩
  have hk' : 2 ≤ ((Vs.erase u).filter (fun v => deg s' t' (Es.erase b) v = 4)).card := by
    rw [hF]; exact hk
  -- cycles through `a, b` and cycles avoiding `u`
  have splitC : ∀ H ⊆ Es, a ∈ H → b ∈ H →
      (Cyc Vs s t H ↔ Cyc (Vs.erase u) s' t' (H.erase b)) := by
    intro H hH h1 h2
    exact cyc_split (fun e he => hWF e (hH he)) h1 h2 hab hau hbu
      (fun e he h1 h2 => hoff e (hH he) h1 h2) (fun e _ h => hs'e e h) (fun e _ h => ht'e e h)
      hs'a ht'a
  have sameC : ∀ H ⊆ Es, a ∉ H → b ∉ H → (Cyc Vs s t H ↔ Cyc (Vs.erase u) s' t' H) := by
    intro H hH h1 h2
    refine cyc_same (fun e he => hoff e (hH he) ?_ ?_) (fun e he => hs'e e ?_)
      (fun e he => ht'e e ?_)
    · rintro rfl; exact h1 he
    · rintro rfl; exact h2 he
    · rintro rfl; exact h1 he
    · rintro rfl; exact h1 he
  -- `K` gives a decomposition of the suppressed graph
  have hK' : Dec (Vs.erase u) (Es.erase b) s' t' (K.erase b) := by
    refine ⟨erase_subset_erase b hK.1, (splitC K hK.1 haK hbK).1 hK.2.1, ?_⟩
    rw [erase_sdiff_erase hbK]
    exact (sameC (Es \ K) sdiff_subset (fun h => (mem_sdiff.1 h).2 haK)
      (fun h => (mem_sdiff.1 h).2 hbK)).1 hK.2.2
  obtain ⟨H1', hH1', hne1, hne2⟩ := ih _ _ _ _ hcard' hWF' hloop' h24' hk' _ hK'
  have haEs' : a ∈ Es.erase b := mem_erase.2 ⟨hab, haE⟩
  have hJ : ∃ J', Dec (Vs.erase u) (Es.erase b) s' t' J' ∧ a ∈ J' ∧ J' ≠ K.erase b := by
    by_cases haH1 : a ∈ H1'
    · exact ⟨H1', hH1', haH1, hne1⟩
    · refine ⟨(Es.erase b) \ H1', hH1'.compl, mem_sdiff.2 ⟨haEs', haH1⟩, ?_⟩
      intro h
      apply hne2
      rw [← h, Finset.sdiff_sdiff_eq_self hH1'.1]
  obtain ⟨J', hJ', haJ', hJne⟩ := hJ
  have hbJ' : b ∉ J' := fun h => ne_of_mem_erase (hJ'.1 h) rfl
  have hJsub : insert b J' ⊆ Es := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact hbE
    · exact mem_of_mem_erase (hJ'.1 he)
  have haJ : a ∈ insert b J' := mem_insert_of_mem haJ'
  have hbJ : b ∈ insert b J' := mem_insert_self _ _
  refine ⟨insert b J', ⟨hJsub, ?_, ?_⟩, ?_, ?_⟩
  · rw [splitC _ hJsub haJ hbJ, erase_insert hbJ']; exact hJ'.2.1
  · rw [sameC _ sdiff_subset (fun h => (mem_sdiff.1 h).2 haJ) (fun h => (mem_sdiff.1 h).2 hbJ),
      sdiff_insert_eq]
    exact hJ'.2.2
  · intro h
    apply hJne
    rw [← h, erase_insert hbJ']
  · intro h
    have : a ∈ Es \ K := by rw [← h]; exact haJ
    exact (mem_sdiff.1 this).2 haK

theorem subGood (n : ℕ) : SubGood V E n := by
  induction n with
  | zero =>
    intro Vs Es s t hcard _ _ _ hk
    have := card_filter_le Vs (fun v => deg s t Es v = 4)
    omega
  | succ n ih =>
    intro Vs Es s t hcard hWF hloop h24 hk H0 hH0
    by_cases hall4 : ∀ v ∈ Vs, deg s t Es v = 4
    · have hReg : Reg4 Vs Es s t := hall4
      have hne : Vs.Nonempty := card_pos.1 (by omega)
      have hk' : (Vs.filter (fun v => deg s t Es v = 4)).card ≤ Vs.card := card_filter_le _ _
      have hH0' := (dec_iff_HP hReg hne).1 hH0
      have hex : ∃ H1 ∈ HP Vs Es s t, H1 ≠ H0 ∧ H1 ≠ Es \ H0 := by
        rcases Nat.lt_or_ge Vs.card 3 with h | h
        · exact second_decomposition_two (by omega) hWF hReg hH0'
        · exact second_decomposition h hWF hReg hH0'
      obtain ⟨H1, hH1, h1, h2⟩ := hex
      exact ⟨H1, (dec_iff_HP hReg hne).2 hH1, h1, h2⟩
    · push_neg at hall4
      obtain ⟨u, hu, hu4⟩ := hall4
      exact reduce ih hcard hWF hloop h24 hk hu ((h24 u hu).resolve_right hu4) hH0

/-- **Long Theorem 3.1, as used in Long Lemma 3.4.** A loopless multigraph in which every vertex
has degree 2 or 4, with at least two vertices of degree 4 (a subdivision of a 4-regular
multigraph `G` on `k ≥ 2` vertices), that decomposes into two cycles `{H₀, Es \ H₀}` has a second,
different decomposition into two cycles. -/
theorem sub_second_decomposition {Vs : Finset V} {Es : Finset E} {s t : E → V}
    (hWF : WF Vs Es s t) (hloop : ∀ e ∈ Es, s e ≠ t e)
    (h24 : ∀ v ∈ Vs, deg s t Es v = 2 ∨ deg s t Es v = 4)
    (hk : 2 ≤ (Vs.filter (fun v => deg s t Es v = 4)).card)
    {H0 : Finset E} (hH0 : Dec Vs Es s t H0) :
    ∃ H1, Dec Vs Es s t H1 ∧ H1 ≠ H0 ∧ H1 ≠ Es \ H0 :=
  subGood Vs.card Vs Es s t rfl hWF hloop h24 hk H0 hH0

end

end Alspach.Thomason
