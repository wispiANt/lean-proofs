module

public import Alspach.O3K34

@[expose] public section

/-!
# V Lemma 35 (`Add3Tok`), either parity

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, §5.3. Lemma 35: if `3 ≤ k ≤ n - 4` and `K_n` has
a `(3^t, k, n)`-decomposition, then it has a `(3^{t-1}, k + 3, n)`-decomposition.

* Counting (V's preamble): a Hamilton cycle has at most `|W| - 1` edges inside a proper vertex
  set `W` (`ham_inW`), a 1-factor at most `|W| / 2` (`fk_inW`); so the triangles cover at least
  4 edges of `K_W` when `|W| = 5` and at least 1 when `|W| = 4` (`tri_inW`).
* Case 1 (`k ≤ n - 5`): two distinct triangles with an edge inside `U = V \ V(C)`; Lemma 34.
* Case 2a (`k = n - 4`, `T₁ ⊆ U`): the `(u₁, z)`-switch with origin `u₂`, `z ∈ C` with no
  Hamilton-cycle edge to `u₂, u₃` (`case2a`). Terminus `u₃` uses V Lemma 24's last dot point
  (`switched_edge`) to find a triangle through `u₁u₂` or `u₁u₃`; then Lemma 34.
* Case 2b (`T₁ ∩ C = {x}`): the `(w, x)`-switch with origin `y` (`case2b`); terminus `z` gives
  Case 2a.

Both parities at once: the packings carry a 1-factor `F` with `FK b F` (O3KBase).
-/

namespace Alspach

namespace O3K

open Finset

section Count

variable {V : Type*} [DecidableEq V]

/-- A path has fewer edges inside `W` than vertices in `W`, if it meets `W`. -/
theorem pe_countP_le (W : Finset V) : ∀ l : List V,
    (pe l).countP (fun e => e ∈ W.sym2) + (if l.countP (fun v => v ∈ W) = 0 then 0 else 1) ≤
      l.countP (fun v => v ∈ W)
  | [] => by simp
  | [a] => by
    by_cases ha : a ∈ W <;> simp [ha]
  | a :: b :: t => by
    have ih := pe_countP_le W (b :: t)
    have hb : b ∈ W → (b :: t).countP (fun v => v ∈ W) ≠ 0 := by
      intro hb; rw [List.countP_cons]; simp [hb]
    have h1 : (a :: b :: t).countP (fun v => v ∈ W) =
        (b :: t).countP (fun v => v ∈ W) + (if a ∈ W then 1 else 0) := by
      rw [List.countP_cons]; simp
    have h2 : (pe (a :: b :: t)).countP (fun e => e ∈ W.sym2) =
        (pe (b :: t)).countP (fun e => e ∈ W.sym2) + (if a ∈ W ∧ b ∈ W then 1 else 0) := by
      rw [pe_cons_cons, List.countP_cons]; simp [Finset.mk_mem_sym2_iff]
    rw [h1, h2]
    generalize (b :: t).countP (fun v => v ∈ W) = c at ih hb ⊢
    generalize (pe (b :: t)).countP (fun e => e ∈ W.sym2) = d at ih ⊢
    by_cases ha : a ∈ W <;> by_cases hb' : b ∈ W
    · have := hb hb'
      rw [if_pos ⟨ha, hb'⟩, if_pos ha]
      rw [if_neg this] at ih
      split_ifs <;> omega
    · rw [if_neg (fun h => hb' h.2), if_pos ha]
      split_ifs at ih ⊢ <;> omega
    · rw [if_neg (fun h => ha h.1), if_neg ha]
      split_ifs at ih ⊢ <;> omega
    · rw [if_neg (fun h => ha h.1), if_neg ha]
      split_ifs at ih ⊢ <;> omega

theorem cyc_filter_card_le (c : List V) (W : Finset V) :
    ((cyc c).filter (· ∈ W.sym2)).card ≤ (cycleEdges c).countP (fun e => e ∈ W.sym2) := by
  calc ((cyc c).filter (· ∈ W.sym2)).card
      ≤ ((cycleEdges c).filter (fun e => decide (e ∈ W.sym2))).toFinset.card := by
        apply Finset.card_le_card
        intro e he
        rw [Finset.mem_filter, mem_cyc] at he
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨he.1, by simpa using he.2⟩
    _ ≤ _ := by rw [List.countP_eq_length_filter]; exact List.toFinset_card_le _

variable [Fintype V]

/-- V Lemma 35's preamble: a Hamilton cycle has at most `|W| - 1` edges inside `W ≠ V`. -/
theorem ham_inW {H : List V} (hnd : H.Nodup) (hall : ∀ v, v ∈ H) {W : Finset V} {h0 : V}
    (h0W : h0 ∉ W) (hW : W.Nonempty) : ((cyc H).filter (· ∈ W.sym2)).card + 1 ≤ W.card := by
  obtain ⟨k, l, hk⟩ := exists_rotate_eq_cons (hall h0)
  have hnd' : (h0 :: l).Nodup := by rw [← hk]; exact List.nodup_rotate.2 hnd
  have hall' : ∀ v, v ∈ h0 :: l := fun v => by rw [← hk]; exact List.mem_rotate.2 (hall v)
  rw [← cyc_rotate H k, hk]
  have h1 := cyc_filter_card_le (h0 :: l) W
  rw [cycleEdges_cons] at h1
  have h2 := pe_countP_le W (h0 :: (l ++ [h0]))
  have hl : l.countP (fun v => v ∈ W) = W.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_cons.1 hnd').2.filter _)]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hv
      refine ⟨?_, hv⟩
      rcases List.mem_cons.1 (hall' v) with rfl | h
      · exact absurd hv h0W
      · exact h
  have hc : (h0 :: (l ++ [h0])).countP (fun v => v ∈ W) = W.card := by
    simp [List.countP_cons, List.countP_append, h0W, hl]
  rw [hc] at h2
  have hne : W.card ≠ 0 := (Finset.card_pos.2 hW).ne'
  rw [if_neg hne] at h2
  omega

/-- A vertex has at most two neighbours on a cycle. -/
theorem nbr_card_le {c : List V} (hc : IsCycleList c) (u : V) :
    (univ.filter (fun z => s(u, z) ∈ cyc c)).card ≤ 2 := by
  by_cases hu : u ∈ c
  · obtain ⟨z, m, z₁, h1, h2, -⟩ := cyc_at hc hu
    obtain ⟨r, m', hr⟩ : ∃ r m', m ++ [z₁] = r :: m' := by
      rcases m with _ | ⟨r, m⟩
      · exact ⟨z₁, [], rfl⟩
      · exact ⟨r, m ++ [z₁], rfl⟩
    rw [hr] at h1 h2
    calc _ ≤ ({z, r} : Finset V).card := by
          apply Finset.card_le_card
          intro v hv
          rw [Finset.mem_filter, ← h2] at hv
          rcases nbr_snd h1 hv.2 with rfl | rfl <;> simp
      _ ≤ 2 := Finset.card_le_two
  · have h0 : univ.filter (fun z => s(u, z) ∈ cyc c) = ∅ :=
      Finset.filter_eq_empty_iff.2 (fun v _ => not_mem_cyc_of hu)
    rw [h0, Finset.card_empty]
    omega

theorem fk_inW_true {F : Finset (Sym2 V)} (hF' : IsOneFactor F) (W : Finset V) :
    (F.filter (· ∈ W.sym2)).card * 2 ≤ W.card := by
  set G := F.filter (· ∈ W.sym2) with hG
  have h1 : ∀ e ∈ G, (W.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    rw [hG, Finset.mem_filter] at he
    induction e using Sym2.ind with
    | h p q =>
      have hpq : p ≠ q := fun h => hF'.1 _ he.1 (Sym2.mk_isDiag_iff.2 h)
      rw [Finset.mk_mem_sym2_iff] at he
      rw [show W.filter (fun v => v ∈ s(p, q)) = {p, q} by
        ext v
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨he.2.1, Or.inl rfl⟩
          · exact ⟨he.2.2, Or.inr rfl⟩]
      exact Finset.card_pair hpq
  have h2 : ∀ v ∈ W, (G.filter (fun e => v ∈ e)).card ≤ 1 := by
    intro v _
    rw [Finset.card_le_one]
    intro e1 he1 e2 he2
    rw [Finset.mem_filter, hG, Finset.mem_filter] at he1 he2
    obtain ⟨e, -, hu⟩ := hF'.2 v
    rw [hu e1 ⟨he1.1.1, he1.2⟩, hu e2 ⟨he2.1.1, he2.2⟩]
  calc G.card * 2 = ∑ e ∈ G, (W.filter (fun v => v ∈ e)).card := by
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    _ = ∑ v ∈ W, (G.filter (fun e => v ∈ e)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _v ∈ W, 1 := Finset.sum_le_sum h2
    _ = W.card := by simp

/-- V Lemma 35's preamble: a 1-factor has at most `|W| / 2` edges inside `W`. -/
theorem fk_inW {b : Bool} {F : Finset (Sym2 V)} (hF : FK b F) (W : Finset V) :
    (F.filter (· ∈ W.sym2)).card * 2 ≤ W.card := by
  cases b with
  | false =>
    have h0 : F = ∅ := hF
    rw [h0, Finset.filter_empty, Finset.card_empty]
    omega
  | true => exact fk_inW_true hF W

/-- The edges inside `W` that lie in a triangle of `Ts`. -/
def triW (Ts : List (List V)) (W : Finset V) : Finset (Sym2 V) :=
  (W.offDiag.image (fun p : V × V => s(p.1, p.2))).filter (fun e => ∃ T ∈ Ts, e ∈ cyc T)

theorem mem_triW {Ts : List (List V)} {W : Finset V} {e : Sym2 V} (he : e ∈ triW Ts W) :
    ∃ a b T, e = s(a, b) ∧ a ∈ W ∧ b ∈ W ∧ a ≠ b ∧ T ∈ Ts ∧ s(a, b) ∈ cyc T := by
  rw [triW, Finset.mem_filter, Finset.mem_image] at he
  obtain ⟨⟨⟨a, b⟩, hab, rfl⟩, T, hT, he⟩ := he
  rw [Finset.mem_offDiag] at hab
  exact ⟨a, b, T, rfl, hab.1, hab.2.1, hab.2.2, hT, he⟩

/-- V Lemma 35's count: the triangles of a `(3^t, k, n)`-decomposition cover many edges inside a
set `W` of vertices off the `k`-cycle `C`. -/
theorem tri_inW {b : Bool} {F : Finset (Sym2 V)} {C H : List V} {Ts : List (List V)}
    (hD : Dec b F (C :: H :: Ts)) (hall : ∀ v, v ∈ H) {W : Finset V} (hWC : ∀ v ∈ W, v ∉ C)
    {h0 : V} (h0W : h0 ∉ W) (hW : W.Nonempty) :
    W.card.choose 2 + 1 ≤ (F.filter (· ∈ W.sym2)).card + (triW Ts W).card + W.card := by
  have hH : H.Nodup := (hD.2.isCycle H (by simp)).1
  have hHW := ham_inW hH hall h0W hW
  have hsub : W.offDiag.image (fun p : V × V => s(p.1, p.2)) ⊆
      (F.filter (· ∈ W.sym2) ∪ (cyc H).filter (· ∈ W.sym2)) ∪ triW Ts W := by
    intro e he
    have he' := he
    rw [Finset.mem_image] at he'
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he'
    rw [Finset.mem_offDiag] at hab
    have hsym : s(a, b) ∈ W.sym2 := Finset.mk_mem_sym2_iff.2 ⟨hab.1, hab.2.1⟩
    by_cases hF : s(a, b) ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hF, hsym⟩))
    have hE : s(a, b) ∈ completeEdges V \ F :=
      Finset.mem_sdiff.2 ⟨mem_completeEdges.2 (by rw [Sym2.mk_isDiag_iff]; exact hab.2.2), hF⟩
    obtain ⟨c, hc, hec⟩ := mem_edgesOf.1 (hD.2.cover _ hE)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact absurd (mem_of_mem_cycleEdges hec (Sym2.mem_mk_left _ _)) (hWC a hab.1)
    rcases List.mem_cons.1 hc with rfl | hc
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨mem_cyc.2 hec, hsym⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, c, hc, mem_cyc.2 hec⟩)
  have h1 := Finset.card_le_card hsub
  have hcK : (W.offDiag.image (fun p : V × V => s(p.1, p.2))).card = W.card.choose 2 := by
    first
    | exact Sym2.card_image_offDiag W
    | simpa using Sym2.card_image_offDiag W
    | (rw [← Sym2.card_image_offDiag W]; rfl)
  rw [hcK] at h1
  have h2 := Finset.card_union_le (F.filter (· ∈ W.sym2) ∪ (cyc H).filter (· ∈ W.sym2))
    (triW Ts W)
  have h3 := Finset.card_union_le (F.filter (· ∈ W.sym2)) ((cyc H).filter (· ∈ W.sym2))
  omega

/-- Four triangle edges inside `W` lie in at least two triangles. -/
theorem two_tris {Ts : List (List V)} (hTs : ∀ T ∈ Ts, T.length = 3) {W : Finset V}
    (h4 : 4 ≤ (triW Ts W).card) :
    ∃ e₁ ∈ triW Ts W, ∃ e₂ ∈ triW Ts W, ∃ T₁ ∈ Ts, e₁ ∈ cyc T₁ ∧ e₂ ∉ cyc T₁ := by
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.1 (by omega : 0 < (triW Ts W).card)
  obtain ⟨a, b, T₁, rfl, -, -, -, hT₁, h1⟩ := mem_triW he₁
  by_contra hno
  push_neg at hno
  have hsub : triW Ts W ⊆ cyc T₁ := fun e he => hno _ he₁ e he T₁ hT₁ h1
  have := Finset.card_le_card hsub
  have h3 : (cyc T₁).card ≤ 3 := by
    rw [cyc]
    exact (List.toFinset_card_le _).trans (by rw [length_cycleEdges, hTs T₁ hT₁])
  omega

end Count

/-! ## Packings, outputs and length bookkeeping -/

section Out

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- A decomposition in form `b` whose cycle lengths are a reordering of `M`. -/
def Out (b : Bool) (M : List ℕ) : Prop :=
  ∃ (F : Finset (Sym2 V)) (X : List (List V)), Dec b F X ∧ (X.map List.length).Perm M

theorem Out.perm {b : Bool} {M M' : List ℕ} (h : Out (V := V) b M) (hp : M.Perm M') :
    Out (V := V) b M' := by
  obtain ⟨F, X, hD, hX⟩ := h
  exact ⟨F, X, hD, hX.trans hp⟩

theorem out_gl {b : Bool} {P : List (List V)} {a c : ℕ} (h : Gl b P a c) :
    Out (V := V) b (P.map List.length ++ [a, c]) := by
  obtain ⟨F, Q, D₁, D₂, hD, hQ, rfl, rfl⟩ := h
  exact ⟨F, _, hD, by simp [hQ]⟩

theorem out_fin1 {b : Bool} {F : Finset (Sym2 V)} {P : List (List V)} {c : List V}
    (h : Dec b F (P ++ [c])) : Out (V := V) b (P.map List.length ++ [c.length]) :=
  ⟨F, _, h, by simp⟩

theorem pk_perm {b : Bool} {F : Finset (Sym2 V)} {P Q : List (List V)} (h : Pk b F P)
    (hp : P.Perm Q) : Pk b F Q ∧ evenLeave F Q = evenLeave F P := by
  have he : (edgesOf P).Perm (edgesOf Q) := hp.flatMap_right cycleEdges
  refine ⟨⟨h.1, ⟨fun c hc => h.2.isCycle c (hp.mem_iff.2 hc), he.nodup_iff.1 h.2.nodup,
    fun e hx => h.2.subset e (he.mem_iff.2 hx)⟩⟩, ?_⟩
  ext e
  rw [evenLeave, evenLeave, mem_leave, mem_leave, he.mem_iff]

theorem edgesOf_snoc (Q : List (List V)) (c : List V) :
    edgesOf (Q ++ [c]) = edgesOf Q ++ cycleEdges c := by
  simp [edgesOf]

/-- Taking the last cycle `c` out of a packing adds its edges to the leave. -/
theorem pk_snoc {b : Bool} {F : Finset (Sym2 V)} {Q : List (List V)} {c : List V}
    (h : Pk b F (Q ++ [c])) : Pk b F Q ∧ evenLeave F Q = evenLeave F (Q ++ [c]) ∪ cyc c ∧
      Disjoint (evenLeave F (Q ++ [c])) (cyc c) ∧ (cycleEdges c).Nodup ∧ IsCycleList c := by
  have hn := h.2.nodup
  rw [edgesOf_snoc, List.nodup_append] at hn
  have hsub := h.2.subset
  rw [edgesOf_snoc] at hsub
  refine ⟨⟨h.1, ⟨fun d hd => h.2.isCycle d (List.mem_append_left _ hd), hn.1,
    fun e he => hsub e (List.mem_append_left _ he)⟩⟩, ?_, ?_, hn.2.1,
    h.2.isCycle c (List.mem_append_right _ (List.mem_singleton_self c))⟩
  · ext e
    rw [Finset.mem_union, evenLeave, evenLeave, mem_leave, mem_leave, edgesOf_snoc,
      List.mem_append, mem_cyc]
    constructor
    · rintro ⟨hE, hQ⟩
      by_cases hc : e ∈ cycleEdges c
      · exact Or.inr hc
      · exact Or.inl ⟨hE, fun h => h.elim hQ hc⟩
    · rintro (⟨hE, hn'⟩ | hc)
      · exact ⟨hE, fun h => hn' (Or.inl h)⟩
      · exact ⟨hsub e (List.mem_append_right _ hc), fun hq => hn.2.2 e hq e hc rfl⟩
  · rw [Finset.disjoint_left]
    intro e he hc
    rw [evenLeave, mem_leave, edgesOf_snoc] at he
    exact he.2 (List.mem_append_right _ (mem_cyc.1 hc))

theorem card_cycs {Xs : List (List V)} (h : (edgesOf Xs).Nodup) :
    (cycs Xs).card = (Xs.map List.length).sum := by
  rw [cycs, List.toFinset_card_of_nodup h, length_edgesOf]

theorem card_cyc_of_nodup {c : List V} (h : (cycleEdges c).Nodup) : (cyc c).card = c.length := by
  rw [cyc, List.toFinset_card_of_nodup h, length_cycleEdges]

theorem card_union_disj {A B : Finset (Sym2 V)} (h : Disjoint A B) :
    (A ∪ B).card = A.card + B.card := by
  have := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.1 h, Finset.card_empty] at this
  omega

/-- The cycle containing the edge `e` of a packing `H :: R`. -/
theorem perm_out {H c : List V} {R : List (List V)} (hc : c ∈ R) :
    (H :: R).Perm ((H :: R.erase c) ++ [c]) :=
  ((List.perm_cons_erase hc).cons H).trans
    ((List.Perm.swap c H _).trans (List.perm_append_singleton _ _).symm)

theorem perm_lens1 (m n c : ℕ) :
    (n :: List.replicate m 3 ++ [c]).Perm (List.replicate m 3 ++ [c, n]) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.cons_append, List.count_cons, List.count_append, List.count_replicate,
    List.count_nil]
  split_ifs <;> omega

theorem perm_lens2 (m n c : ℕ) :
    (n :: List.replicate m 3 ++ [3, c]).Perm (List.replicate (m + 1) 3 ++ [c, n]) := by
  rw [List.perm_iff_count]
  intro a
  simp only [List.cons_append, List.count_cons, List.count_append, List.count_replicate,
    List.count_nil]
  split_ifs <;> omega

theorem lens_eq {R : List (List V)} (hR : ∀ c ∈ R, c.length = 3) :
    R.map List.length = List.replicate R.length 3 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact hR c hc

/-- At most one vertex of a triangle with two vertices off `C` lies on `C`. -/
theorem tri_meet_le {T C : List V} (hT : IsCycleList T) (hl : T.length = 3) {a b : V}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (haC : a ∉ C) (hbC : b ∉ C) :
    ∀ p q, p ∈ T → p ∈ C → q ∈ T → q ∈ C → p = q := by
  obtain ⟨x, -, -, hm, -⟩ := tri_norm hT hl ha hb hab
  intro p q hp hpC hq hqC
  rcases (hm p).1 hp with rfl | rfl | rfl
  · exact absurd hpC haC
  · exact absurd hpC hbC
  rcases (hm q).1 hq with rfl | rfl | rfl
  · exact absurd hqC haC
  · exact absurd hqC hbC
  rfl

end Out

/-! ## V Lemma 35, Case 2 -/

section Case2

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Switched packings keep the shape `H' :: R'` with the triangles' lengths. -/
theorem sw_shape {α β : V} {H : List V} {R P' : List (List V)}
    (h : List.Forall₂ (SwitchedCycle α β) (H :: R) P')
    (hl : P'.map List.length = (H :: R).map List.length) (hR : ∀ c ∈ R, c.length = 3) :
    ∃ H' R', P' = H' :: R' ∧ SwitchedCycle α β H H' ∧ ∀ c ∈ R', c.length = 3 := by
  obtain ⟨H', R', rfl⟩ : ∃ H' R', P' = H' :: R' := by
    cases h with
    | cons _ _ => exact ⟨_, _, rfl⟩
  refine ⟨H', R', rfl, (List.forall₂_cons.1 h).1, fun c hc => ?_⟩
  simp only [List.map_cons, List.cons.injEq] at hl
  have hm : c.length ∈ R.map List.length := by rw [← hl.2]; exact List.mem_map_of_mem hc
  obtain ⟨d, hd, hdl⟩ := List.mem_map.1 hm
  rw [← hdl]
  exact hR d hd

/-- **V Lemma 35, Case 2a**, either parity: the leave of `H :: R` is a triangle `(u₁, u₂, u₃)`
and a cycle `C` vertex-disjoint from it, `|C| ≥ 5`, `|C| + 4 ≤ n`; then there is a decomposition
with the lengths of `H :: R` and `|C| + 3`. -/
theorem case2a {b : Bool} {F : Finset (Sym2 V)} {H : List V} {R : List (List V)}
    (hP : Pk b F (H :: R)) (hR : ∀ c ∈ R, c.length = 3) {C : List V} (hC : IsCycleList C)
    (hC5 : 5 ≤ C.length) (hk : C.length + 4 ≤ Fintype.card V) {u1 u2 u3 : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (hu1 : u1 ∉ C) (hu2 : u2 ∉ C) (hu3 : u3 ∉ C)
    (hL : evenLeave F (H :: R) = cyc [u1, u2, u3] ∪ cyc C)
    (hcardL : (evenLeave F (H :: R)).card = C.length + 3) :
    Out (V := V) b ((H :: R).map List.length ++ [C.length + 3]) := by
  have hH : IsCycleList H := hP.2.isCycle H (by simp)
  -- `z ∈ C` with no edge of `H` to `u₂` or `u₃`
  obtain ⟨z, hzC, hzN⟩ : ∃ z ∈ C.toFinset, z ∉ univ.filter (fun v => s(u2, v) ∈ cyc H) ∪
      univ.filter (fun v => s(u3, v) ∈ cyc H) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have := Finset.card_union_le (univ.filter (fun v => s(u2, v) ∈ cyc H))
      (univ.filter (fun v => s(u3, v) ∈ cyc H))
    have h2 := nbr_card_le hH u2
    have h3 := nbr_card_le hH u3
    rw [List.toFinset_card_of_nodup hC.1]
    omega
  rw [List.mem_toFinset] at hzC
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hzN
  obtain ⟨hz2, hz3⟩ := hzN
  have hzu1 : z ≠ u1 := fun h => hu1 (h ▸ hzC)
  have hzu2 : z ≠ u2 := fun h => hu2 (h ▸ hzC)
  have hzu3 : z ≠ u3 := fun h => hu3 (h ▸ hzC)
  have hzT : z ∉ [u1, u2, u3] := by simp [hzu1, hzu2, hzu3]
  have hT : IsCycleList [u1, u2, u3] := tri_isCycle h12 h13 h23
  have hZ : InZ (evenLeave F (H :: R)) u1 z u2 := by
    refine ⟨h12.symm, hzu2.symm, Or.inl ⟨?_, ?_⟩⟩
    · rw [hL]; exact Finset.mem_union_left _ (by rw [mem_cyc_tri]; exact Or.inl rfl)
    · rw [hL, Finset.mem_union, not_or]
      exact ⟨not_mem_cyc_of hzT, not_mem_cyc_of' hu2⟩
  obtain ⟨F', P', t, hP', hlen, ⟨htu1, htz, hxor⟩, htu2, hL', hF2, -⟩ := sw hP hzu1.symm hZ
  obtain ⟨H', R', rfl, hHH', hR'⟩ := sw_shape hF2 hlen hR
  have hc' := card_eq hP hP' hlen
  rcases hxor with ⟨h1, -⟩ | ⟨h1, h1'⟩
  · -- terminus `u₃`: leave `(z, u₂, u₃) ∪ C`, then a triangle through `u₁u₂` or `u₁u₃`
    have ht : t = u3 := by
      rw [hL, Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · have h2 := ((mem_cyc_tri' hT rfl).1 h1).2 t (Sym2.mem_mk_right _ _)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h2 | h2 | h2
        · exact absurd h2 htu1
        · exact absurd h2 htu2
        · exact h2
      · exact absurd h1 (not_mem_cyc_of hu1)
    subst t
    have hN : IsCycleList [z, u2, u3] := tri_isCycle hzu2 hzu3 h23
    have hsub : evenLeave F' (H' :: R') ⊆ cycs [[z, u2, u3], C] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      rw [cycs2]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
        pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, -⟩ := new_leave hP hP' hlen hsub (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]; omega)
    rw [cycs2] at hL2
    obtain ⟨w, hw, hwF⟩ : ∃ w, (w = u2 ∨ w = u3) ∧ s(u1, w) ∉ F' := by
      by_cases hf : s(u1, u2) ∈ F'
      · exact ⟨u3, Or.inr rfl, fun h => h23 (FK.unique hP'.1 hf h)⟩
      · exact ⟨u2, Or.inl rfl, hf⟩
    have hwu1 : u1 ≠ w := by rcases hw with rfl | rfl <;> assumption
    have hwC : w ∉ C := by rcases hw with rfl | rfl <;> assumption
    have hwz : w ≠ z := fun h => hwC (h ▸ hzC)
    have hwN : w ∈ [z, u2, u3] := by rcases hw with rfl | rfl <;> simp
    have hwT : s(u1, w) ∈ cyc [u1, u2, u3] := by
      rw [mem_cyc_tri]
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Sym2.eq_swap))
    -- `u₁ w` lies in a cycle `c'` of the new packing
    have hin : s(u1, w) ∈ edgesOf (H' :: R') := by
      by_contra hn
      have h2 : s(u1, w) ∈ evenLeave F' (H' :: R') :=
        mem_leave.2 ⟨Finset.mem_sdiff.2 ⟨mem_completeEdges.2 (by
          rw [Sym2.mk_isDiag_iff]; exact hwu1), hwF⟩, hn⟩
      rw [hL2, Finset.mem_union] at h2
      rcases h2 with h2 | h2
      · exact not_mem_cyc_of (by simp [hzu1.symm, h12, h13]) h2
      · exact not_mem_cyc_of hu1 h2
    obtain ⟨c', hc'm, hec'⟩ := mem_edgesOf.1 hin
    have hc'R : c' ∈ R' := by
      rcases List.mem_cons.1 hc'm with rfl | h
      · exfalso
        rcases switched_edge hH.1 hHH' hec' with h | h
        · have hL0 : s(u1, w) ∈ evenLeave F (H :: R) := by
            rw [hL]; exact Finset.mem_union_left _ hwT
          exact (mem_leave.1 hL0).2 (mem_edgesOf.2 ⟨H, by simp, h⟩)
        · rw [Sym2.map_mk, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hwu1.symm hwz] at h
          rcases hw with rfl | rfl
          · exact hz2 (by rw [Sym2.eq_swap]; exact mem_cyc.2 h)
          · exact hz3 (by rw [Sym2.eq_swap]; exact mem_cyc.2 h)
      · exact h
    have hc'3 : c'.length = 3 := hR' c' hc'R
    obtain ⟨hPQ, hLQ⟩ := pk_perm hP' (perm_out (H := H') hc'R)
    obtain ⟨hQ, hLQ', hdisj, hcnd, hc'cyc⟩ := pk_snoc hPQ
    rw [hLQ] at hLQ' hdisj
    have hu1c' := mem_of_mem_cycleEdges hec' (Sym2.mem_mk_left _ _)
    have hwc' := mem_of_mem_cycleEdges hec' (Sym2.mem_mk_right _ _)
    have hcard' : (evenLeave F' (H' :: R'.erase c')).card = C.length + 6 := by
      rw [hLQ', card_union_disj hdisj, card_cyc_of_nodup hcnd, hc'3, hc', hcardL]
    have hm1 := tri_meet_le hc'cyc hc'3 hu1c' hwc' hwu1 hu1 hwC
    have hm2 : ∀ p q, p ∈ [z, u2, u3] → p ∈ C → q ∈ [z, u2, u3] → q ∈ C → p = q := by
      intro p q hp hpC hq hqC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
      rcases hp with rfl | rfl | rfl
      · rcases hq with rfl | rfl | rfl
        · rfl
        · exact absurd hqC hu2
        · exact absurd hqC hu3
      · exact absurd hpC hu2
      · exact absurd hpC hu3
    have hLs : evenLeave F' (H' :: R'.erase c') = cyc c' ∪ cyc [z, u2, u3] ∪ cyc C := by
      rw [hLQ', hL2]
      ext e
      simp only [Finset.mem_union]
      tauto
    have h := l34 hQ hc'cyc hc'3 hN rfl hC hLs hcard' hm1 hm2 hk (fun _ => ⟨w, hwc', hwN⟩)
    refine (out_gl h).perm ?_
    have hp := (perm_out (H := H') hc'R).map List.length
    rw [← hlen]
    refine List.Perm.trans ?_ (hp.symm.append_right _)
    simp [hc'3]
  · -- terminus a neighbour `t` of `z` on `C`: one `(|C| + 3)`-cycle `t u₁ u₃ u₂ z r m`
    have htC : s(t, z) ∈ cyc C := by
      rw [hL, Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 (not_mem_cyc_of hzT)
      · rw [Sym2.eq_swap]; exact h1
    obtain ⟨r, m, hC2, hC2c, hC2p⟩ := cyc_edge hC htC
    have hC2m : ∀ u, u ∈ t :: z :: r :: m ↔ u ∈ C := fun u => hC2p.mem_iff
    have hlenC : C.length = m.length + 3 := by rw [← hC2p.length_eq]; simp
    have hu1C : u1 ∉ t :: z :: r :: m := fun h => hu1 ((hC2m u1).1 h)
    have hu2C : u2 ∉ t :: z :: r :: m := fun h => hu2 ((hC2m u2).1 h)
    have hu3C : u3 ∉ t :: z :: r :: m := fun h => hu3 ((hC2m u3).1 h)
    have hCn := hC2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hCn hu1C hu2C hu3C
    obtain ⟨⟨htz', htr, htm⟩, ⟨hzr, hzm⟩, hrm, hmn⟩ := hCn
    rw [← hC2c] at hL
    have hB : IsCycleList (t :: u1 :: u3 :: u2 :: z :: r :: m) := by
      refine ⟨?_, by simp⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨fun h => hu1C.1 h.symm, fun h => hu3C.1 h.symm, fun h => hu2C.1 h.symm, htz', htr,
        htm⟩, ⟨h13, h12, hu1C.2.1, hu1C.2.2.1, hu1C.2.2.2⟩, ⟨h23.symm, hu3C.2.1, hu3C.2.2.1,
        hu3C.2.2.2⟩, ⟨hu2C.2.1, hu2C.2.2.1, hu2C.2.2.2⟩, ⟨hzr, hzm⟩, hrm, hmn⟩
    have hsub : evenLeave F' (H' :: R') ⊆ cycs [t :: u1 :: u3 :: u2 :: z :: r :: m] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      simp only [cycs_cons, cycs_nil, Finset.union_empty]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
        pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, -⟩ := new_leave hP hP' hlen hsub (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons]
      omega)
    have h := out_fin1 (fin1 hP' hB (by rw [hL2]; simp only [cycs_cons, cycs_nil,
      Finset.union_empty]))
    have hBl : (t :: u1 :: u3 :: u2 :: z :: r :: m).length = C.length + 3 := by
      simp only [List.length_cons]; omega
    rw [hlen, hBl] at h
    exact h

/-- **V Lemma 35, Case 2b**, either parity: the leave of `H :: R` is a triangle `(x, y, z)` with
`x ∈ C`, `y, z ∉ C`, and the cycle `C`; `w ∉ C` is another vertex. -/
theorem case2b {b : Bool} {F : Finset (Sym2 V)} {H : List V} {R : List (List V)}
    (hP : Pk b F (H :: R)) (hR : ∀ c ∈ R, c.length = 3) {C : List V} (hC : IsCycleList C)
    (hC5 : 5 ≤ C.length) (hk : C.length + 4 ≤ Fintype.card V) {x y z w : V}
    (hxC : x ∈ C) (hyC : y ∉ C) (hzC : z ∉ C) (hwC : w ∉ C) (hyz : y ≠ z) (hwy : w ≠ y)
    (hwz : w ≠ z) (hL : evenLeave F (H :: R) = cyc [x, y, z] ∪ cyc C)
    (hcardL : (evenLeave F (H :: R)).card = C.length + 3) :
    Out (V := V) b ((H :: R).map List.length ++ [C.length + 3]) := by
  have hxy : x ≠ y := fun h => hyC (h ▸ hxC)
  have hxz : x ≠ z := fun h => hzC (h ▸ hxC)
  have hwx : w ≠ x := fun h => hwC (h ▸ hxC)
  have hT : IsCycleList [x, y, z] := tri_isCycle hxy hxz hyz
  have hwT : w ∉ [x, y, z] := by simp [hwx, hwy, hwz]
  have hZ : InZ (evenLeave F (H :: R)) w x y := by
    refine ⟨hwy.symm, hxy.symm, Or.inr ⟨?_, ?_⟩⟩
    · rw [hL]; exact Finset.mem_union_left _ (by rw [mem_cyc_tri]; exact Or.inl rfl)
    · rw [hL, Finset.mem_union, not_or]
      exact ⟨not_mem_cyc_of hwT, not_mem_cyc_of hwC⟩
  obtain ⟨F', P', t, hP', hlen, ⟨htw, htx, hxor⟩, hty, hL', hF2, -⟩ := sw hP hwx hZ
  obtain ⟨H', R', rfl, -, hR'⟩ := sw_shape hF2 hlen hR
  have hc' := card_eq hP hP' hlen
  rcases hxor with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [hL, Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (not_mem_cyc_of hwT)
    · exact absurd h1 (not_mem_cyc_of hwC)
  rw [hL, Finset.mem_union] at h1
  rcases h1 with h1 | h1
  · -- terminus `z`: leave `(w, y, z) ∪ C`, vertex-disjoint: Case 2a
    have ht : t = z := by
      have h2 := ((mem_cyc_tri' hT rfl).1 h1).2 t (Sym2.mem_mk_right _ _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2
      · exact absurd h2 htx
      · exact absurd h2 hty
      · exact h2
    subst t
    have hsub : evenLeave F' (H' :: R') ⊆ cycs [[w, y, z], C] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      rw [cycs2]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
        pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, -⟩ := new_leave hP hP' hlen hsub (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]; omega)
    rw [cycs2] at hL2
    have h := case2a hP' hR' hC hC5 hk hwy hwz hyz hwC hyC hzC hL2 (by rw [hc', hcardL])
    rw [hlen] at h
    exact h
  · -- terminus a neighbour `t` of `x` on `C`: one `(|C| + 3)`-cycle `t w y z x r m`
    obtain ⟨r, m, hC2, hC2c, hC2p⟩ := cyc_edge hC (show s(t, x) ∈ cyc C by
      rw [Sym2.eq_swap]; exact h1)
    have hC2m : ∀ u, u ∈ t :: x :: r :: m ↔ u ∈ C := fun u => hC2p.mem_iff
    have hlenC : C.length = m.length + 3 := by rw [← hC2p.length_eq]; simp
    have hwC2 : w ∉ t :: x :: r :: m := fun h => hwC ((hC2m w).1 h)
    have hyC2 : y ∉ t :: x :: r :: m := fun h => hyC ((hC2m y).1 h)
    have hzC2 : z ∉ t :: x :: r :: m := fun h => hzC ((hC2m z).1 h)
    have hCn := hC2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hCn hwC2 hyC2 hzC2
    obtain ⟨⟨htx', htr, htm⟩, ⟨hxr, hxm⟩, hrm, hmn⟩ := hCn
    rw [← hC2c] at hL
    have hB : IsCycleList (t :: w :: y :: z :: x :: r :: m) := by
      refine ⟨?_, by simp⟩
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨fun h => hwC2.1 h.symm, fun h => hyC2.1 h.symm, fun h => hzC2.1 h.symm, htx', htr,
        htm⟩, ⟨hwy, hwz, hwx, hwC2.2.2.1, hwC2.2.2.2⟩, ⟨hyz, hxy.symm, hyC2.2.2.1, hyC2.2.2.2⟩,
        ⟨hxz.symm, hzC2.2.2.1, hzC2.2.2.2⟩, ⟨hxr, hxm⟩, hrm, hmn⟩
    have hsub : evenLeave F' (H' :: R') ⊆ cycs [t :: w :: y :: z :: x :: r :: m] := by
      intro e he
      rw [hL', mem_symmDiff4, hL] at he
      simp only [cycs_cons, cycs_nil, Finset.union_empty]
      simp only [Finset.mem_union, mem_cyc_cons', List.cons_append, List.nil_append,
        pe_cons_cons, pe_single, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      try simp only [Sym2.eq_swap] at he
      try simp only [Sym2.eq_swap]
      leave_close
    obtain ⟨hL2, -⟩ := new_leave hP hP' hlen hsub (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons]
      omega)
    have h := out_fin1 (fin1 hP' hB (by rw [hL2]; simp only [cycs_cons, cycs_nil,
      Finset.union_empty]))
    have hBl : (t :: w :: y :: z :: x :: r :: m).length = C.length + 3 := by
      simp only [List.length_cons]; omega
    rw [hlen, hBl] at h
    exact h

end Case2

/-! ## V Lemma 35 -/

section L35

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **V Lemma 35** (`Add3Tok`), either parity, on a decomposition `C :: H :: Ts` with `H` a
Hamilton cycle and `Ts` triangles: if `|C| + 4 ≤ n` and `n ≥ 15`, there is a
`(3^{|Ts|-1}, |C| + 3, n)`-decomposition. -/
theorem add3 {b : Bool} {F : Finset (Sym2 V)} {C H : List V} {Ts : List (List V)}
    (hD : Dec b F (C :: H :: Ts)) (hHl : H.length = Fintype.card V)
    (hTs : ∀ T ∈ Ts, T.length = 3) (h15 : 15 ≤ Fintype.card V)
    (hk : C.length + 4 ≤ Fintype.card V) :
    Out (V := V) b (List.replicate (Ts.length - 1) 3 ++ [C.length + 3, Fintype.card V]) := by
  have hcyc : ∀ c ∈ C :: H :: Ts, IsCycleList c := hD.2.isCycle
  have hC : IsCycleList C := hcyc C (by simp)
  have hH : IsCycleList H := hcyc H (by simp)
  have hall : ∀ v, v ∈ H := by
    have h1 : H.toFinset = univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hH.1, hHl])
    intro v
    rw [← List.mem_toFinset, h1]
    exact Finset.mem_univ v
  have hC3 := hC.2
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 ∈ C := ⟨C.head (by rintro rfl; simp at hC3), List.head_mem _⟩
  set U : Finset V := univ \ C.toFinset with hU
  have hUcard : U.card = Fintype.card V - C.length := by
    rw [hU, Finset.card_univ_diff, List.toFinset_card_of_nodup hC.1]
  have hUC : ∀ v ∈ U, v ∉ C := fun v hv => by
    rw [hU, Finset.mem_sdiff, List.mem_toFinset] at hv; exact hv.2
  have hh0U : h0 ∉ U := fun h => hUC h0 h hh0
  have hlenTs : Ts.map List.length = List.replicate Ts.length 3 := lens_eq hTs
  by_cases hk5 : C.length + 5 ≤ Fintype.card V
  · -- Case 1: five vertices off `C`; two triangles with an edge inside them; Lemma 34
    obtain ⟨W, hWU, hW5⟩ := Finset.exists_subset_card_eq (show 5 ≤ U.card by omega)
    have hWC : ∀ v ∈ W, v ∉ C := fun v hv => hUC v (hWU hv)
    have hh0W : h0 ∉ W := fun h => hh0U (hWU h)
    have hWne : W.Nonempty := Finset.card_pos.1 (by omega)
    have hcnt := tri_inW hD hall hWC hh0W hWne
    have hFW := fk_inW hD.1 W
    rw [hW5, show Nat.choose 5 2 = 10 from rfl] at hcnt
    rw [hW5] at hFW
    obtain ⟨e₁, he₁, e₂, he₂, T₁, hT₁, h1, h2⟩ := two_tris hTs (W := W) (by omega)
    obtain ⟨a₁, b₁, T₁', rfl, ha₁, hb₁, hab₁, -, -⟩ := mem_triW he₁
    obtain ⟨a₂, b₂, T₂, rfl, ha₂, hb₂, hab₂, hT₂, he₂'⟩ := mem_triW he₂
    have hT12 : T₂ ≠ T₁ := fun h => h2 (h ▸ he₂')
    have hT₁c := hcyc T₁ (by simp [hT₁])
    have hT₂c := hcyc T₂ (by simp [hT₂])
    have hT₁l := hTs T₁ hT₁
    have hT₂l := hTs T₂ hT₂
    have hT₂e : T₂ ∈ Ts.erase T₁ := (List.mem_erase_of_ne hT12).2 hT₂
    set rest := (Ts.erase T₁).erase T₂ with hrest
    have hp1 : Ts.Perm (T₁ :: T₂ :: rest) :=
      (List.perm_cons_erase hT₁).trans ((List.perm_cons_erase hT₂e).cons T₁)
    have hp : (C :: H :: Ts).Perm ((H :: rest) ++ [T₁, T₂, C]) := by
      refine ((hp1.cons H).cons C).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_append,
        List.count_nil]
      split_ifs <;> omega
    obtain ⟨hPk, -, hnd, hLs⟩ := split (hD.perm hp)
    have hcard := card_cycs hnd
    rw [← hLs] at hcard
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hT₁l, hT₂l] at hcard
    have hmem1 := (mem_cyc.1 h1)
    have hmem2 := (mem_cyc.1 he₂')
    have h := l34 hPk hT₁c hT₁l hT₂c hT₂l hC (by rw [hLs, cycs3']) (by omega)
      (tri_meet_le hT₁c hT₁l (mem_of_mem_cycleEdges hmem1 (Sym2.mem_mk_left _ _))
        (mem_of_mem_cycleEdges hmem1 (Sym2.mem_mk_right _ _)) hab₁ (hWC _ ha₁) (hWC _ hb₁))
      (tri_meet_le hT₂c hT₂l (mem_of_mem_cycleEdges hmem2 (Sym2.mem_mk_left _ _))
        (mem_of_mem_cycleEdges hmem2 (Sym2.mem_mk_right _ _)) hab₂ (hWC _ ha₂) (hWC _ hb₂))
      hk (fun h => by omega)
    have hrestl : ∀ c ∈ rest, c.length = 3 := fun c hc =>
      hTs c (hp1.mem_iff.2 (by simp [hc]))
    have hlr : rest.length + 2 = Ts.length := by
      have := hp1.length_eq; simp at this; omega
    refine (out_gl h).perm ?_
    rw [List.map_cons, lens_eq hrestl, hHl,
      show Ts.length - 1 = rest.length + 1 by omega]
    exact perm_lens2 _ _ _
  · -- Case 2: exactly four vertices off `C`
    have hk4 : C.length + 4 = Fintype.card V := by omega
    have hU4 : U.card = 4 := by omega
    have hUne : U.Nonempty := Finset.card_pos.1 (by omega)
    have hcnt := tri_inW hD hall hUC hh0U hUne
    have hFW := fk_inW hD.1 U
    rw [hU4, show Nat.choose 4 2 = 6 from rfl] at hcnt
    rw [hU4] at hFW
    obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < (triW Ts U).card by omega)
    obtain ⟨a, b', T, rfl, ha, hb, hab, hT, heT⟩ := mem_triW he
    have hTc := hcyc T (by simp [hT])
    have hTl := hTs T hT
    have haT := mem_of_mem_cycleEdges (mem_cyc.1 heT) (Sym2.mem_mk_left _ _)
    have hbT := mem_of_mem_cycleEdges (mem_cyc.1 heT) (Sym2.mem_mk_right _ _)
    obtain ⟨x, hax, hbx, hTm, hTcyc⟩ := tri_norm hTc hTl haT hbT hab
    set rest := Ts.erase T with hrest
    have hp1 : Ts.Perm (T :: rest) := List.perm_cons_erase hT
    have hp : (C :: H :: Ts).Perm ((H :: rest) ++ [T, C]) := by
      refine ((hp1.cons H).cons C).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.cons_append, List.nil_append, List.count_cons, List.count_append,
        List.count_nil]
      split_ifs <;> omega
    obtain ⟨hPk, -, hnd, hLs⟩ := split (hD.perm hp)
    have hcard := card_cycs hnd
    rw [← hLs] at hcard
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hTl] at hcard
    have hrestl : ∀ c ∈ rest, c.length = 3 := fun c hc =>
      hTs c (hp1.mem_iff.2 (by simp [hc]))
    have hlr : rest.length + 1 = Ts.length := by
      have := hp1.length_eq; simp at this; omega
    have haC := hUC a ha
    have hbC := hUC b' hb
    have hC5 : 5 ≤ C.length := by omega
    have hfin : Out (V := V) b ((H :: rest).map List.length ++ [C.length + 3]) →
        Out (V := V) b (List.replicate (Ts.length - 1) 3 ++ [C.length + 3, Fintype.card V]) := by
      intro h
      refine h.perm ?_
      rw [List.map_cons, lens_eq hrestl, hHl, show Ts.length - 1 = rest.length by omega]
      exact perm_lens1 _ _ _
    apply hfin
    by_cases hxC : x ∈ C
    · -- Case 2b
      obtain ⟨w, hw⟩ : ((U.erase a).erase b').Nonempty := by
        apply Finset.card_pos.1
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hU4]
        omega
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      obtain ⟨hwb, hwa, hwU⟩ := hw
      have hL : evenLeave F (H :: rest) = cyc [x, a, b'] ∪ cyc C := by
        rw [hLs, cycs2, hTcyc]
        congr 1
        exact cyc_tri_eq (tri_isCycle hab hax hbx) rfl
          (tri_isCycle (fun h => haC (h ▸ hxC)) (fun h => hbC (h ▸ hxC)) hab) rfl
          (fun v => by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
      exact case2b hPk hrestl hC hC5 (by omega) hxC haC hbC (hUC w hwU) hab hwa hwb hL
        (by rw [hcard]; omega)
    · -- Case 2a
      have hL : evenLeave F (H :: rest) = cyc [a, b', x] ∪ cyc C := by
        rw [hLs, cycs2, hTcyc]
      exact case2a hPk hrestl hC hC5 (by omega) hab hax hbx haC hbC hxC hL (by rw [hcard]; omega)

/-- Unpack an `(M)`-decomposition in the form matching the parity of `|V|`. -/
theorem out_of_mdecomp {M : List ℕ} (h : MDecomp V M) :
    Out (V := V) (decide (Even (Fintype.card V))) M := by
  obtain ⟨F, cs, hodd, heven, hD, hM⟩ := h
  refine ⟨F, cs, ⟨?_, hD⟩, hM ▸ List.Perm.refl _⟩
  by_cases he : Even (Fintype.card V)
  · rw [decide_eq_true he]; exact heven he
  · rw [decide_eq_false he]; exact hodd (Nat.not_even_iff_odd.1 he)

theorem mdecomp_of_out {M : List ℕ} (h : Out (V := V) (decide (Even (Fintype.card V))) M) :
    MDecomp V M := by
  obtain ⟨F, X, ⟨hF, hD⟩, hX⟩ := h
  refine MDecomp.of_perm ⟨F, X, fun ho => ?_, fun he => ?_, hD, rfl⟩ hX
  · have hne : ¬ Even (Fintype.card V) := Nat.not_even_iff_odd.2 ho
    rw [decide_eq_false hne] at hF
    exact hF
  · rw [decide_eq_true he] at hF
    exact hF

/-- **V Lemma 35** (`Add3Tok`): if `3 ≤ k ≤ n - 4`, `n ≥ 15`, and `K_V` (`|V| = n`) has a
`(3^t, k, n)`-decomposition, then it has a `(3^{t-1}, k + 3, n)`-decomposition. (`k ≥ 3` is
automatic: a `k`-cycle has `k ≥ 3`.) -/
theorem add3Tok {t k : ℕ} (h15 : 15 ≤ Fintype.card V) (hk : k + 4 ≤ Fintype.card V)
    (h : MDecomp V (List.replicate t 3 ++ [k, Fintype.card V])) :
    MDecomp V (List.replicate (t - 1) 3 ++ [k + 3, Fintype.card V]) := by
  obtain ⟨F, X, hD, hX⟩ := out_of_mdecomp h
  have hX' : (X.map List.length).Perm (k :: Fintype.card V :: List.replicate t 3) :=
    hX.trans (List.perm_append_comm (l₁ := List.replicate t 3) (l₂ := [k, Fintype.card V]))
  obtain ⟨cs, hp, hcs⟩ := exists_perm_map_eq List.length _ X hX'
  obtain _ | ⟨C, _ | ⟨H, Ts⟩⟩ := cs
  · simp at hcs
  · simp at hcs
  simp only [List.map_cons, List.cons.injEq] at hcs
  obtain ⟨hCl, hHl, hTl⟩ := hcs
  have hTs : ∀ T ∈ Ts, T.length = 3 := fun T hT => by
    have hm : T.length ∈ Ts.map List.length := List.mem_map_of_mem hT
    rw [hTl] at hm
    exact List.eq_of_mem_replicate hm
  have hTsl : Ts.length = t := by
    have := congrArg List.length hTl
    simpa using this
  have h := add3 (hD.perm hp) hHl hTs h15 (by rw [hCl]; exact hk)
  rw [hTsl, hCl] at h
  exact mdecomp_of_out h

end L35

end O3K

end Alspach
