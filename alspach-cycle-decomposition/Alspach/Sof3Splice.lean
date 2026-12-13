module

public import Alspach.Sof3L47

@[expose] public section

/-!
# SOF, strip `S = {1,2,3}`: the `J⁺` splice of V §6.1.1 (before Lemma 48)

For `y ≥ 1`, `J_{x+y}` is `J_x` minus the edge `{x, x+2}` plus `J⁺_y` shifted by `x`. If the
`k`-cycle `C` of `J_x → M, k∗` uses `{x, x+2}` and `J⁺_y → M', l⁺` has the path `A` from `0` to `2`,
replacing that edge of `C` by `A + x` gives a `(k+l)`-cycle (`splice`); with `y⁺∗` it is a
`(k+y)∗`-cycle of `J_{x+y}` (`splice_star`).

* path edges: `pathEdges_cons_cons`, `pathEdges_append`, `pathEdges_map`, `pathEdges_reverse`;
* cycles: `cycleEdges_cons`, `cyc_split`, rotations (`cycleEdges_rotate`), `exists_open`;
* `isDecomp_of_perm`, `IsDecomp.perm'`, `lt_of_mem_cycle`;
* `HasStar n k M` (`J_n → M, k∗`, the `k`-cycle first), `star_shift`, `glue48` (used by Lemma 48).
-/

namespace Alspach.JFW.Sof3

open Alspach.JFW

/-! ## Path edges -/

theorem pathEdges_cons_cons (a b : ℕ) (t : List ℕ) :
    pathEdges (a :: b :: t) = s(a, b) :: pathEdges (b :: t) := rfl

theorem pathEdges_single (a : ℕ) : pathEdges [a] = [] := rfl

theorem pathEdges_append (s t : List ℕ) (v : ℕ) :
    pathEdges (s ++ v :: t) = pathEdges (s ++ [v]) ++ pathEdges (v :: t) := by
  induction s with
  | nil => simp [pathEdges_single]
  | cons a s ih =>
    cases s with
    | nil => simp [pathEdges_cons_cons, pathEdges_single]
    | cons b s =>
      simp only [List.cons_append, pathEdges_cons_cons] at ih ⊢
      rw [ih]

theorem pathEdges_map (f : ℕ → ℕ) :
    ∀ p : List ℕ, pathEdges (p.map f) = (pathEdges p).map (Sym2.map f)
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := pathEdges_map f (b :: t)
    rw [List.map_cons, List.map_cons, pathEdges_cons_cons, ← List.map_cons, ih,
      pathEdges_cons_cons, List.map_cons]
    rfl

theorem pathEdges_reverse : ∀ p : List ℕ, pathEdges p.reverse = (pathEdges p).reverse
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    have ih := pathEdges_reverse (b :: t)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      pathEdges_append, ← List.reverse_cons, ih]
    simp [pathEdges_cons_cons, pathEdges_single, Sym2.eq_swap]
termination_by p => p.length

/-! ## Cycle edges as path edges -/

theorem rotate_one_cons (a : ℕ) (t : List ℕ) : (a :: t).rotate 1 = t ++ [a] := by
  have := List.rotate_cons_succ t a 0
  simpa using this

theorem zip_aux (x : ℕ) (t : List ℕ) (a : ℕ) :
    ((x :: t).zip (t ++ [a])).map (fun p => s(p.1, p.2)) = pathEdges (x :: (t ++ [a])) := by
  induction t generalizing x with
  | nil => rfl
  | cons y t ih =>
    show _ = pathEdges (x :: y :: (t ++ [a]))
    rw [pathEdges_cons_cons, ← ih]
    rfl

theorem cycleEdges_cons (a : ℕ) (t : List ℕ) : cycleEdges (a :: t) = pathEdges (a :: (t ++ [a])) := by
  unfold cycleEdges
  rw [rotate_one_cons]
  exact zip_aux a t a

/-- Cutting the cycle `b, mid, a, I` at `a` and `b`. -/
theorem cyc_split (a b : ℕ) (mid I : List ℕ) :
    cycleEdges (b :: (mid ++ [a]) ++ I) =
      pathEdges (b :: (mid ++ [a])) ++ pathEdges (a :: (I ++ [b])) := by
  rw [List.cons_append, cycleEdges_cons,
    show b :: (mid ++ [a] ++ I ++ [b]) = (b :: mid) ++ a :: (I ++ [b]) by simp, pathEdges_append]
  simp

theorem cycleEdges_rotate_one (l : List ℕ) : (cycleEdges (l.rotate 1)).Perm (cycleEdges l) := by
  cases l with
  | nil => simp
  | cons a t =>
    rw [rotate_one_cons]
    cases t with
    | nil => simp
    | cons b t =>
      have h1 := cyc_split a b t []
      have h2 : cycleEdges (a :: b :: t) = s(a, b) :: pathEdges (b :: (t ++ [a])) := by
        rw [cycleEdges_cons, List.cons_append, pathEdges_cons_cons]
      simp only [List.append_nil, List.nil_append, pathEdges_cons_cons, pathEdges_single] at h1
      rw [List.cons_append, h1, h2]
      exact List.perm_append_singleton _ _

theorem cycleEdges_rotate (l : List ℕ) (k : ℕ) : (cycleEdges (l.rotate k)).Perm (cycleEdges l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact (cycleEdges_rotate_one _).trans ih

/-- Any edge `e` of a cycle `C` closes a rotation `b, mid, a` of `C`: `e = {a, b}`. -/
theorem exists_open {C : List ℕ} (h2 : 2 ≤ C.length) {e : Sym2 ℕ} (he : e ∈ cycleEdges C) :
    ∃ a b mid, e = s(a, b) ∧ (b :: (mid ++ [a])).Perm C ∧
      (cycleEdges (b :: (mid ++ [a]))).Perm (cycleEdges C) := by
  obtain ⟨i, hi, rfl⟩ := mem_cycleEdges.1 he
  have hlen := List.length_rotate C i
  have hj' : (i + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
  have g0 : (C.rotate i)[0]? = some C[i] := by
    rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hi,
      List.getElem?_eq_getElem hi]
  have g1 : (C.rotate i)[1]? = some (C[(i + 1) % C.length]'hj') := by
    rw [List.getElem?_rotate (by omega), Nat.add_comm 1 i, List.getElem?_eq_getElem hj']
  rcases hR : C.rotate i with _ | ⟨u, _ | ⟨w, t⟩⟩
  · rw [hR] at hlen; simp at hlen; omega
  · rw [hR] at hlen; simp at hlen; omega
  rw [hR] at g0 g1
  have hu : u = C[i] := by simpa using g0
  have hw : w = C[(i + 1) % C.length]'hj' := by simpa using g1
  have hrot : w :: (t ++ [u]) = (C.rotate i).rotate 1 := by
    rw [hR, rotate_one_cons]; rfl
  refine ⟨u, w, t, by rw [hu, hw], ?_, ?_⟩
  · rw [hrot]; exact (List.rotate_perm _ _).trans (List.rotate_perm _ _)
  · rw [hrot]; exact (cycleEdges_rotate _ _).trans (cycleEdges_rotate _ _)

/-! ## Decompositions from edge-list permutations -/

theorem isDecomp_of_perm {E : Finset (Sym2 ℕ)} {cs : List (List ℕ)} {L : List (Sym2 ℕ)}
    (hc : ∀ c ∈ cs, IsCycleList c) (hp : (edgesOf cs).Perm L) (hn : L.Nodup)
    (hE : ∀ e, e ∈ L ↔ e ∈ E) : IsDecomp E cs :=
  ⟨⟨hc, hp.nodup_iff.2 hn, fun e he => (hE e).1 (hp.subset he)⟩,
    fun e he => hp.symm.subset ((hE e).2 he)⟩

theorem edgesOf_perm {cs ds : List (List ℕ)} (hp : cs.Perm ds) :
    (edgesOf cs).Perm (edgesOf ds) := by
  induction hp with
  | nil => exact List.Perm.refl _
  | cons c _ ih => rw [edgesOf_cons, edgesOf_cons]; exact ih.append_left _
  | swap c d l =>
    rw [edgesOf_cons, edgesOf_cons, edgesOf_cons, edgesOf_cons, ← List.append_assoc,
      ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem isDecomp_perm {E : Finset (Sym2 ℕ)} {cs ds : List (List ℕ)} (h : IsDecomp E cs)
    (hp : cs.Perm ds) : IsDecomp E ds := by
  have he := edgesOf_perm hp
  exact ⟨⟨fun c hc => h.isCycle c (hp.symm.subset hc), he.nodup_iff.1 h.nodup,
    fun e hx => h.subset e (he.symm.subset hx)⟩, fun e hx => he.subset (h.cover e hx)⟩

/-- The vertices of a cycle of a decomposition of `J_n` lie below `n + width`. -/
theorem lt_of_mem_cycle {P : Shape} {n : ℕ} {cs : List (List ℕ)} (h : IsDecomp (edges P n) cs)
    {l : List ℕ} (hc : l ∈ cs) {v : ℕ} (hv : v ∈ l) : v < n + P.width := by
  have h3 := (h.isCycle l hc).2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  have he : s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges l :=
    mem_cycleEdges.2 ⟨i, hi, rfl⟩
  have := vertex_of_mem_edges (h.subset _ (mem_edgesOf.2 ⟨l, hc, he⟩))
    (Sym2.mem_iff.2 (Or.inl rfl))
  simpa [vertices] using this

/-! ## The splice -/

theorem ms_aux {α : Type*} [AddCommMonoid α] {C PR E ED PQ J ER : α} (h1 : C = PR + E)
    (h2 : ED + PQ = E + J) : PR + PQ + (ER + ED) = C + ER + J := by
  rw [h1]
  calc PR + PQ + (ER + ED) = PR + ER + (ED + PQ) := by abel
    _ = PR + ER + (E + J) := by rw [h2]
    _ = PR + E + ER + J := by abel

theorem shift_inj (x : ℕ) : Function.Injective (fun v : ℕ => x + v) :=
  fun _ _ h => Nat.add_left_cancel h

/-- The splice with the orientation fixed: `C` read as `b, mid, a` closes with `{a, b} = {x, x+2}`,
and the shifted path, read from `a` to `b`, has interior `I`. -/
theorem splice_core {x y k l a b : ℕ} {C mid I : List ℕ} {rest ds : List (List ℕ)}
    {sp : List ℕ}
    (hC : IsDecomp (edges .s3 x) (C :: rest)) (hk : Star x k C)
    (hRp : (b :: (mid ++ [a])).Perm C)
    (hRe : (cycleEdges (b :: (mid ++ [a]))).Perm (cycleEdges C)) (hab : s(a, b) = s(x, x + 2))
    (hds : ∀ d ∈ ds, IsCycleList d) (hJn : (jList .s3 y).Nodup)
    (hJ : (edgesOf (ds.map (List.map (fun v => x + v))) ++ pathEdges sp).Perm
      (s(x, x + 2) :: (jList .s3 y).map (Sym2.map (fun v => x + v))))
    (hPQ : (pathEdges (a :: (I ++ [b]))).Perm (pathEdges sp))
    (hI : ∀ v ∈ I, x + 3 ≤ v) (hIn : I.Nodup) (hIl : I.length = l) :
    ∃ C', IsDecomp (edges .s3 (x + y)) (C' :: (rest ++ ds.map (List.map (fun v => x + v)))) ∧
      C'.length = k + l ∧ (∀ v ∈ C', x + 3 ≤ v + k) ∧
      ∀ e ∈ pathEdges sp, e ∈ cycleEdges C' := by
  set R := b :: (mid ++ [a]) with hRdef
  have hCc := hC.isCycle C List.mem_cons_self
  have hRb : ∀ v ∈ R, v < x + 3 := fun v hv => by
    have := lt_of_mem_cycle hC List.mem_cons_self (hRp.subset hv)
    simpa [Shape.width] using this
  have hcyc : IsCycleList (R ++ I) := by
    refine ⟨List.Nodup.append (hRp.nodup_iff.2 hCc.1) hIn ?_, ?_⟩
    · intro u hu hv
      have := hRb u hu
      have := hI u hv
      omega
    · rw [List.length_append, hRp.length_eq]; have := hCc.2; omega
  have hsplit := cyc_split a b mid I
  have hsplit0 := cyc_split a b mid []
  simp only [List.append_nil, List.nil_append, pathEdges_cons_cons, pathEdges_single] at hsplit0
  rw [← hRdef] at hsplit hsplit0
  refine ⟨R ++ I, ?_, ?_, ?_, ?_⟩
  · refine isDecomp_of_perm (L := edgesOf (C :: rest) ++ (jList .s3 y).map (Sym2.map (fun v => x + v)))
      ?_ ?_ ?_ ?_
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hcyc
      rcases List.mem_append.1 hc with hc | hc
      · exact hC.isCycle c (List.mem_cons_of_mem _ hc)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        exact (hds d hd).map (shift_inj x)
    · rw [edgesOf_cons, edgesOf_cons, edgesOf_append, hsplit]
      have h1 : (cycleEdges C).Perm (pathEdges R ++ [s(x, x + 2)]) := by
        rw [← hab, ← hsplit0]; exact hRe.symm
      have h2 : (edgesOf (ds.map (List.map (fun v => x + v))) ++ pathEdges (a :: (I ++ [b]))).Perm
          ([s(x, x + 2)] ++ (jList .s3 y).map (Sym2.map (fun v => x + v))) :=
        (hPQ.append_left _).trans hJ
      rw [← Multiset.coe_eq_coe] at h1 h2 ⊢
      simp only [← Multiset.coe_add] at h1 h2 ⊢
      exact ms_aux h1 h2
    · refine List.Nodup.append hC.nodup (hJn.map (Sym2.map.injective (shift_inj x))) ?_
      intro e h1 h2
      have hx := hC.subset e h1
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h2
      exact Finset.disjoint_left.1 (disjoint_concat .s3 x y) hx
        (Finset.mem_image_of_mem _ (mem_jList.1 hf))
    · intro e
      rw [edges_concat, Finset.mem_union, List.mem_append, Finset.mem_image]
      refine or_congr ⟨hC.subset e, hC.cover e⟩ ?_
      rw [List.mem_map]
      exact ⟨fun ⟨f, hf, he⟩ => ⟨f, mem_jList.1 hf, he⟩, fun ⟨f, hf, he⟩ => ⟨f, mem_jList.2 hf, he⟩⟩
  · rw [List.length_append, hRp.length_eq, hk.1, hIl]
  · intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact hk.2.1 v (hRp.subset hv)
    · have := hI v hv; omega
  · intro e he
    rw [hsplit]
    exact List.mem_append_right _ (hPQ.symm.subset he)

/-- A path of `J⁺_y → M, l⁺` is `0, I₀, 2` with `I₀` of length `l` on vertices `≥ 3`. -/
theorem path_form {l : ℕ} {p : List ℕ} (h : PlusPath l p) (hn : p.Nodup) :
    ∃ I0 : List ℕ, p = 0 :: (I0 ++ [2]) ∧ I0.length = l ∧ I0.Nodup ∧ ∀ v ∈ I0, 3 ≤ v := by
  obtain ⟨hh, hlast, h1, hlen⟩ := h
  rcases p with _ | ⟨a, t⟩
  · simp at hh
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  rcases List.eq_nil_or_concat t with rfl | ⟨I0, z, rfl⟩
  · simp at hlen
  try simp only [List.concat_eq_append] at hlast hlen hn h1 ⊢
  have hz : z = 2 := by
    rw [← List.cons_append, List.getLast?_concat] at hlast
    exact Option.some.inj hlast
  subst hz
  refine ⟨I0, rfl, by simpa using hlen, ?_, ?_⟩
  · exact (List.nodup_cons.1 hn).2.of_append_left
  · intro v hv
    have h0 : v ≠ 0 := by
      rintro rfl; exact (List.nodup_cons.1 hn).1 (List.mem_append_left _ hv)
    have h2 : v ≠ 2 := by
      rintro rfl
      exact List.disjoint_of_nodup_append (List.nodup_cons.1 hn).2 hv (List.mem_singleton_self _)
    have h1' : v ≠ 1 := by
      rintro rfl; exact h1 (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    omega

/-- **The splice** (V §6.1.1, before Lemma 48): `J_x → M, k∗` and `J⁺_y → M', l⁺` give
`J_{x+y} → M, M', k + l`; the new cycle keeps the vertex bound of `k∗` and contains the shifted
path. -/
theorem splice {x y k l : ℕ} {C : List ℕ} {rest ds : List (List ℕ)} {p : List ℕ}
    (hC : IsDecomp (edges .s3 x) (C :: rest)) (hk : Star x k C)
    (hP : IsPlusDecomp [s(0, 2)] .s3 y ds p) (hl : PlusPath l p) :
    ∃ C', IsDecomp (edges .s3 (x + y)) (C' :: (rest ++ ds.map (List.map (fun v => x + v)))) ∧
      C'.length = k + l ∧ (∀ v ∈ C', x + 3 ≤ v + k) ∧
      ∀ e ∈ pathEdges p, Sym2.map (fun v => x + v) e ∈ cycleEdges C' := by
  obtain ⟨I0, rfl, hIl, hIn, hI3⟩ := path_form hl hP.pathNodup
  have hCc := hC.isCycle C List.mem_cons_self
  obtain ⟨a, b, mid, hab, hRp, hRe⟩ := exists_open (by have := hCc.2; omega) hk.2.2
  obtain ⟨sp, hsp⟩ : ∃ sp, sp = (0 :: (I0 ++ [2])).map (fun v => x + v) := ⟨_, rfl⟩
  have hsp' : sp = x :: (I0.map (fun v => x + v) ++ [x + 2]) := by rw [hsp]; simp
  have hJ : (edgesOf (ds.map (List.map (fun v => x + v))) ++ pathEdges sp).Perm
      (s(x, x + 2) :: (jList .s3 y).map (Sym2.map (fun v => x + v))) := by
    have := hP.perm.map (Sym2.map (fun v => x + v))
    rw [List.map_append, List.map_append, ← edgesOf_map, ← pathEdges_map, ← hsp] at this
    have e0 : [s(0, 2)].map (Sym2.map (fun v => x + v)) = [s(x, x + 2)] := by simp
    rw [e0] at this
    exact this
  have hJn : (jList .s3 y).Nodup := (List.nodup_append.1 hP.nodup).2.1
  have hds : ∀ d ∈ ds, IsCycleList d := hP.isCycle
  have hIs : ∀ v ∈ I0.map (fun v => x + v), x + 3 ≤ v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := hI3 u hu; omega
  have hIsn : (I0.map (fun v => x + v)).Nodup := hIn.map (shift_inj x)
  have hfin : ∀ C' : List ℕ, (∀ e ∈ pathEdges sp, e ∈ cycleEdges C') →
      ∀ e ∈ pathEdges (0 :: (I0 ++ [2])), Sym2.map (fun v => x + v) e ∈ cycleEdges C' := by
    intro C' h e he
    apply h
    rw [hsp, pathEdges_map]
    exact List.mem_map_of_mem he
  rcases Sym2.eq_iff.1 hab.symm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hPQ : (pathEdges (a :: (I0.map (fun v => x + v) ++ [b]))).Perm (pathEdges sp) := by
      rw [hsp', ha, hb]
    obtain ⟨C', h1, h2, h3, h4⟩ := splice_core (l := l) hC hk hRp hRe hab.symm hds hJn hJ hPQ hIs
      hIsn (by simp [hIl])
    exact ⟨C', h1, h2, h3, hfin C' h4⟩
  · have hPQ : (pathEdges (a :: ((I0.map (fun v => x + v)).reverse ++ [b]))).Perm
        (pathEdges sp) := by
      have : a :: ((I0.map (fun v => x + v)).reverse ++ [b]) = sp.reverse := by
        rw [hsp', ha, hb]; simp
      rw [this, pathEdges_reverse]
      exact List.reverse_perm _
    obtain ⟨C', h1, h2, h3, h4⟩ := splice_core (l := l) hC hk hRp hRe hab.symm hds hJn hJ hPQ
      (fun v hv => hIs v (List.mem_reverse.1 hv)) (List.nodup_reverse.2 hIsn) (by simp [hIl])
    exact ⟨C', h1, h2, h3, hfin C' h4⟩

/-- The splice with `J⁺_y → M', y⁺∗`: the new cycle is a `(k+y)∗`-cycle of `J_{x+y}`. -/
theorem splice_star {x y k : ℕ} {C : List ℕ} {rest ds : List (List ℕ)} {p : List ℕ}
    (hC : IsDecomp (edges .s3 x) (C :: rest)) (hk : Star x k C)
    (hP : IsPlusDecomp [s(0, 2)] .s3 y ds p) (hl : PlusStar y p) :
    ∃ C', IsDecomp (edges .s3 (x + y)) (C' :: (rest ++ ds.map (List.map (fun v => x + v)))) ∧
      Star (x + y) (k + y) C' := by
  obtain ⟨C', h1, h2, h3, h4⟩ := splice hC hk hP hl.1
  refine ⟨C', h1, h2, fun v hv => by have := h3 v hv; omega, ?_⟩
  have := h4 _ hl.2
  simpa [Sym2.map_mk, Nat.add_assoc] using this

/-! ## `J_n → M, k∗` with the `k∗`-cycle first; Lemma 48's glue -/

/-- `J_n → M, k∗`: the `k∗`-cycle first, the other lengths a reordering of `M`. -/
def HasStar (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges .s3 n) (C :: rest) ∧ Star n k C ∧ (rest.map List.length).Perm M

/-- Shifting a `k∗`-cycle of `J_x` by `y` gives a `k∗`-cycle of `J_{y+x}`. -/
theorem star_shift {x y k : ℕ} {C : List ℕ} (h : Star x k C) :
    Star (y + x) k (C.map (fun v => y + v)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := h2 u hu; omega
  · rw [cycleEdges_map]
    have := List.mem_map_of_mem (f := Sym2.map (fun v => y + v)) h3
    simpa [Sym2.map_mk, Nat.add_assoc] using this

/-- V Lemma 48, proof: `J_y → Y` from Lemma 46, then a Table 2 entry `J_x → X, k∗` shifted. -/
theorem glue48 {x k a b c n : ℕ} {cs : List (List ℕ)} {M : List ℕ}
    (hdec : IsDecomp (edges .s3 x) cs) (hside : Star x k (cs.headD []))
    (hlen : (cs.tail.map List.length).Perm (rep a b c)) (hne : cs ≠ [])
    (hx : 3 * a + 4 * b + 5 * c + k = 3 * x)
    (hM : Small M) (hs : M.sum + k = 3 * n) (h3 : a ≤ M.count 3) (h4 : b ≤ M.count 4)
    (h5 : c ≤ M.count 5) : HasStar n k M := by
  obtain ⟨C, rest, rfl⟩ : ∃ C rest, cs = C :: rest := by
    cases cs with
    | nil => exact absurd rfl hne
    | cons C rest => exact ⟨C, rest, rfl⟩
  obtain ⟨Y, hY, hYs, hsum⟩ := split_rep hM h3 h4 h5
  obtain ⟨ds, hds, hdl⟩ := lemma46 (n - x) Y hYs (by omega)
  obtain ⟨h, -⟩ := Alspach.JFW.concat hds hdec
  have hsh := star_shift (y := n - x) hside
  rw [show n - x + x = n by omega] at h hsh
  refine ⟨C.map (fun v => n - x + v), ds ++ rest.map (List.map (fun v => n - x + v)),
    isDecomp_perm h ?_, hsh, ?_⟩
  · rw [List.map_cons]; exact List.perm_middle
  · rw [List.map_append, map_length_map]
    exact (hdl.append hlen).trans (List.perm_append_comm.trans hY.symm)

end Alspach.JFW.Sof3
