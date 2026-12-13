module

public import Alspach.Sof3Splice

@[expose] public section

/-!
# SOF, all strips: the `J⁺` splice with `m` paths (V §6.1.2-6.1.6, before Lemmas 54, 60, 66, 72, 78)

`J⁺_y` is `J_y` plus the edges `Shape.plus` (`{a_i, b_i}`, `m = 1..4` of them). A decomposition
`J⁺_y → M, l⁺` lists, for each added edge, the interior of a path from `a_i` to `b_i` (`qs`, entries
`((a_i, b_i), interior)`); the paths are vertex-disjoint and their interiors lie at or above the
strip width. Replacing the edges `{x + a_i, x + b_i}` of a cycle of `J_x` by the shifted paths gives
one cycle (`cycle_spliceM`, one edge at a time), hence `spliceM`, and with `y⁺∗` the starred form
`splice_starM`. `checkPlusM` is the kernel checker for the data files.

The S3 instance of the paper (`Alspach/Sof3Splice.lean`) is the case `m = 1`.
-/

namespace Alspach.JFW

open Alspach.JFW.Sof3

/-- V §6.1.1-6.1.6: the edges added to `J_y` to form `J⁺_y`. -/
def Shape.plus : Shape → List (ℕ × ℕ)
  | .s3 => [(0, 2)]
  | .s4 => [(0, 2), (1, 3)]
  | .s5 => [(0, 3), (1, 4), (2, 5)]
  | .s6 => [(4, 6)]
  | .s7 => [(4, 6)]
  | .s8 => [(1, 5), (2, 6), (3, 7), (4, 8)]

namespace SofM

/-- The added edge of an entry `((a, b), interior)`. -/
def qEdge (q : (ℕ × ℕ) × List ℕ) : Sym2 ℕ := s(q.1.1, q.1.2)

/-- The path `a, interior, b` of an entry. -/
def qPath (q : (ℕ × ℕ) × List ℕ) : List ℕ := q.1.1 :: (q.2 ++ [q.1.2])

/-- All path edges of the entries. -/
def qPaths (qs : List ((ℕ × ℕ) × List ℕ)) : List (Sym2 ℕ) := qs.flatMap (fun q => pathEdges (qPath q))

/-- `cs` and the paths `qs` decompose `J⁺_y` (V §6.1.2-6.1.6, `J⁺_y → M, l⁺`). -/
structure IsPlusDecompM (P : Shape) (y : ℕ) (cs : List (List ℕ))
    (qs : List ((ℕ × ℕ) × List ℕ)) : Prop where
  isCycle : ∀ c ∈ cs, IsCycleList c
  ends : qs.map Prod.fst = P.plus
  interior : ∀ q ∈ qs, ∀ v ∈ q.2, P.width ≤ v
  vnodup : (qs.flatMap Prod.snd).Nodup
  perm : (edgesOf cs ++ qPaths qs).Perm (qs.map qEdge ++ jList P y)
  enodup : (qs.map qEdge ++ jList P y).Nodup

def checkPlusM (P : Shape) (y : ℕ) (cs : List (List ℕ)) (qs : List ((ℕ × ℕ) × List ℕ)) : Bool :=
  cs.all (fun c => decide (IsCycleList c)) && decide (qs.map Prod.fst = P.plus) &&
    qs.all (fun q => q.2.all (fun v => decide (P.width ≤ v))) &&
    decide (qs.flatMap Prod.snd).Nodup &&
    decide (((edgesOf cs ++ qPaths qs).map nkey).Perm ((qs.map qEdge ++ jList P y).map nkey)) &&
    decide (((qs.map qEdge ++ jList P y).map nkey).Nodup)

theorem isPlusDecompM_of_check {P : Shape} {y : ℕ} {cs : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)} (h : checkPlusM P y cs qs = true) : IsPlusDecompM P y cs qs := by
  simp only [checkPlusM, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hc, he⟩, hi⟩, hv⟩, hp⟩, hn⟩ := h
  exact ⟨hc, he, hi, hv, perm_of_map_nkey hp, hn.of_map _⟩

/-- `J⁺_y → M, l⁺`: the paths have `l + m` edges in all. -/
def PlusLenM (l : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) : Prop := (qs.map (fun q => q.2.length)).sum = l

instance (l : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) : Decidable (PlusLenM l qs) := by
  unfold PlusLenM; infer_instance

/-- `J⁺_y → M, y⁺∗`: `l = y` and the paths use the edges `Shape.plus` shifted by `y`. -/
def PlusStarM (P : Shape) (y : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) : Prop :=
  PlusLenM y qs ∧ ∀ ab ∈ P.plus, s(y + ab.1, y + ab.2) ∈ qPaths qs

instance (P : Shape) (y : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) : Decidable (PlusStarM P y qs) := by
  unfold PlusStarM; infer_instance

/-- `J_n → M, k∗` (V §6.1.1-6.1.6): the `k`-cycle lies on `{n-k+w, …, n+w-1}` and uses the edges
`Shape.plus` shifted by `n`. -/
def StarM (P : Shape) (n k : ℕ) (c : List ℕ) : Prop :=
  c.length = k ∧ (∀ v ∈ c, n + P.width ≤ v + k) ∧ ∀ ab ∈ P.plus, s(n + ab.1, n + ab.2) ∈ cycleEdges c

instance (P : Shape) (n k : ℕ) (c : List ℕ) : Decidable (StarM P n k c) := by
  unfold StarM; infer_instance

/-! ## One edge of a cycle replaced by a path -/

theorem ms_one {α : Type*} [AddCommMonoid α] {CE PR PQ PQ' E : α} (h1 : CE = PR + E)
    (h2 : PQ' = PQ) : PR + PQ' + E = CE + PQ := by
  rw [h1, h2]; abel

theorem cycle_splice1 {C I : List ℕ} {a b : ℕ} (hC : IsCycleList C) (he : s(a, b) ∈ cycleEdges C)
    (hI : (C ++ I).Nodup) :
    ∃ C', IsCycleList C' ∧ C'.Perm (C ++ I) ∧
      (cycleEdges C' ++ [s(a, b)]).Perm (cycleEdges C ++ pathEdges (a :: (I ++ [b]))) := by
  obtain ⟨a', b', mid, hab, hRp, hRe⟩ := exists_open (by have := hC.2; omega) he
  have hsplit0 := cyc_split a' b' mid []
  simp only [List.append_nil, List.nil_append, pathEdges_cons_cons, pathEdges_single] at hsplit0
  have hcyc : ∀ J : List ℕ, J.Perm I → IsCycleList ((b' :: (mid ++ [a'])) ++ J) ∧
      ((b' :: (mid ++ [a'])) ++ J).Perm (C ++ I) := fun J hJ =>
    ⟨⟨(hRp.append hJ).nodup_iff.2 hI, by
      rw [List.length_append, hRp.length_eq]; have := hC.2; omega⟩, hRp.append hJ⟩
  rcases Sym2.eq_iff.1 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    obtain ⟨h1, h2⟩ := hcyc I (List.Perm.refl _)
    refine ⟨_, h1, h2, ?_⟩
    rw [cyc_split]
    have hc : (cycleEdges C).Perm (pathEdges (b' :: (mid ++ [a'])) ++ [s(a', b')]) := by
      rw [← hsplit0]; exact hRe.symm
    rw [← Multiset.coe_eq_coe] at hc ⊢
    simp only [← Multiset.coe_add] at hc ⊢
    exact ms_one hc rfl
  · rw [ha, hb]
    obtain ⟨h1, h2⟩ := hcyc I.reverse (List.reverse_perm I)
    refine ⟨_, h1, h2, ?_⟩
    rw [cyc_split]
    have hc : (cycleEdges C).Perm (pathEdges (b' :: (mid ++ [a'])) ++ [s(b', a')]) := by
      rw [Sym2.eq_swap, ← hsplit0]; exact hRe.symm
    have hq : (pathEdges (a' :: (I.reverse ++ [b']))).Perm (pathEdges (b' :: (I ++ [a']))) := by
      have : a' :: (I.reverse ++ [b']) = (b' :: (I ++ [a'])).reverse := by simp
      rw [this, pathEdges_reverse]; exact List.reverse_perm _
    rw [← Multiset.coe_eq_coe] at hc hq ⊢
    simp only [← Multiset.coe_add] at hc ⊢
    exact ms_one hc hq

/-! ## Several edges, one at a time -/

theorem ms_two {α : Type*} [AddCommMonoid α] {C2 C1 C e E Pq Pqs : α} (h1 : C1 + e = C + Pq)
    (h2 : C2 + E = C1 + Pqs) : C2 + (e + E) = C + (Pq + Pqs) := by
  calc C2 + (e + E) = (C2 + E) + e := by abel
    _ = C1 + Pqs + e := by rw [h2]
    _ = (C1 + e) + Pqs := by abel
    _ = C + Pq + Pqs := by rw [h1]
    _ = C + (Pq + Pqs) := by abel

theorem cycle_spliceM : ∀ (qs : List ((ℕ × ℕ) × List ℕ)) {C : List ℕ}, IsCycleList C →
    (∀ q ∈ qs, qEdge q ∈ cycleEdges C) → (qs.map qEdge).Nodup → (C ++ qs.flatMap Prod.snd).Nodup →
    ∃ C', IsCycleList C' ∧ C'.Perm (C ++ qs.flatMap Prod.snd) ∧
      (cycleEdges C' ++ qs.map qEdge).Perm (cycleEdges C ++ qPaths qs)
  | [], C, hC, _, _, _ => ⟨C, hC, by simp, by simp [qPaths]⟩
  | q :: qs, C, hC, he, hn, hd => by
    rw [List.flatMap_cons] at hd ⊢
    have hd1 : (C ++ q.2).Nodup :=
      hd.sublist ((List.sublist_append_left q.2 _).append_left C)
    obtain ⟨C1, h1c, h1p, h1e⟩ := cycle_splice1 hC (he q List.mem_cons_self) hd1
    have hn' : qEdge q ∉ qs.map qEdge ∧ (qs.map qEdge).Nodup := List.nodup_cons.1 hn
    have he' : ∀ r ∈ qs, qEdge r ∈ cycleEdges C1 := by
      intro r hr
      have : qEdge r ∈ cycleEdges C ++ pathEdges (qPath q) :=
        List.mem_append_left _ (he r (List.mem_cons_of_mem _ hr))
      rcases List.mem_append.1 (h1e.symm.subset this) with h | h
      · exact h
      · exfalso
        rw [List.mem_singleton] at h
        have h' : qEdge r = qEdge q := h
        apply hn'.1
        rw [← h']
        exact List.mem_map_of_mem hr
    have hd' : (C1 ++ qs.flatMap Prod.snd).Nodup :=
      ((h1p.append_right _).trans (by rw [List.append_assoc])).nodup_iff.2 hd
    obtain ⟨C2, h2c, h2p, h2e⟩ := cycle_spliceM qs h1c he' hn'.2 hd'
    refine ⟨C2, h2c, h2p.trans ((h1p.append_right _).trans (by rw [List.append_assoc])), ?_⟩
    have h1e' : (cycleEdges C1 ++ [qEdge q]).Perm (cycleEdges C ++ pathEdges (qPath q)) := h1e
    rw [List.map_cons, qPaths, List.flatMap_cons, ← qPaths]
    rw [← Multiset.coe_eq_coe] at h1e' h2e ⊢
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add] at h1e' h2e ⊢
    exact ms_two h1e' h2e

/-! ## The splice in a strip -/

/-- The entry shifted by `x`. -/
def shiftQ (x : ℕ) (q : (ℕ × ℕ) × List ℕ) : (ℕ × ℕ) × List ℕ :=
  ((x + q.1.1, x + q.1.2), q.2.map (fun v => x + v))

theorem qEdge_shift (x : ℕ) (q : (ℕ × ℕ) × List ℕ) :
    qEdge (shiftQ x q) = Sym2.map (fun v => x + v) (qEdge q) := by
  simp [qEdge, shiftQ]

theorem qPath_shift (x : ℕ) (q : (ℕ × ℕ) × List ℕ) :
    qPath (shiftQ x q) = (qPath q).map (fun v => x + v) := by
  simp [qPath, shiftQ]

theorem map_qEdge_shift (x : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) :
    (qs.map (shiftQ x)).map qEdge = (qs.map qEdge).map (Sym2.map (fun v => x + v)) := by
  simp only [List.map_map]
  exact List.map_congr_left (fun q _ => qEdge_shift x q)

theorem qPaths_shift (x : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) :
    qPaths (qs.map (shiftQ x)) = (qPaths qs).map (Sym2.map (fun v => x + v)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [qPaths, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih, qPath_shift, pathEdges_map]

theorem interiors_shift (x : ℕ) (qs : List ((ℕ × ℕ) × List ℕ)) :
    (qs.map (shiftQ x)).flatMap Prod.snd = (qs.flatMap Prod.snd).map (fun v => x + v) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; rfl

theorem ms_three {α : Type*} [AddCancelCommMonoid α] {CE' Ex CE Pa ED J ER : α}
    (h1 : CE' + Ex = CE + Pa) (h2 : ED + Pa = Ex + J) : CE' + (ER + ED) = CE + ER + J := by
  apply add_right_cancel (b := Ex)
  calc CE' + (ER + ED) + Ex = (CE' + Ex) + ER + ED := by abel
    _ = CE + Pa + ER + ED := by rw [h1]
    _ = CE + ER + (ED + Pa) := by abel
    _ = CE + ER + (Ex + J) := by rw [h2]
    _ = CE + ER + J + Ex := by abel

/-- **The splice with `m` paths** (V §6.1.2-6.1.6): if the cycle `C` of `J_x` uses the added
edges shifted by `x`, then replacing them by the shifted paths of `J⁺_y → M', l⁺` gives a
decomposition of `J_{x+y}` whose new cycle is `C` plus the shifted interiors and contains every
shifted path edge. -/
theorem spliceM {P : Shape} {x y : ℕ} {C : List ℕ} {rest ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)}
    (hC : IsDecomp (edges P x) (C :: rest))
    (hE : ∀ q ∈ qs, Sym2.map (fun v => x + v) (qEdge q) ∈ cycleEdges C)
    (hP : IsPlusDecompM P y ds qs) :
    ∃ C', IsDecomp (edges P (x + y)) (C' :: (rest ++ ds.map (List.map (fun v => x + v)))) ∧
      C'.Perm (C ++ (qs.flatMap Prod.snd).map (fun v => x + v)) ∧
      ∀ e ∈ qPaths qs, Sym2.map (fun v => x + v) e ∈ cycleEdges C' := by
  have hCc := hC.isCycle C List.mem_cons_self
  have hExn : (qs.map qEdge).Nodup := (List.nodup_append.1 hP.enodup).1
  have hJn : (jList P y).Nodup := (List.nodup_append.1 hP.enodup).2.1
  have hinj := shift_inj x
  have hsinj := Sym2.map.injective hinj
  have he : ∀ q ∈ qs.map (shiftQ x), qEdge q ∈ cycleEdges C := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    rw [qEdge_shift]; exact hE r hr
  have hn : ((qs.map (shiftQ x)).map qEdge).Nodup := by
    rw [map_qEdge_shift]; exact hExn.map hsinj
  have hd : (C ++ (qs.map (shiftQ x)).flatMap Prod.snd).Nodup := by
    rw [interiors_shift]
    refine List.Nodup.append hCc.1 (hP.vnodup.map hinj) ?_
    intro u hu hv
    have h1 := lt_of_mem_cycle hC List.mem_cons_self hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    obtain ⟨q, hq, hwq⟩ := List.mem_flatMap.1 hw
    have := hP.interior q hq w hwq
    omega
  obtain ⟨C', h1c, h1p, h1e⟩ := cycle_spliceM _ hCc he hn hd
  rw [map_qEdge_shift, qPaths_shift] at h1e
  rw [interiors_shift] at h1p
  have h2 := hP.perm.map (Sym2.map (fun v => x + v))
  rw [List.map_append, List.map_append, ← edgesOf_map] at h2
  refine ⟨C', ?_, h1p, ?_⟩
  · refine isDecomp_of_perm
      (L := edgesOf (C :: rest) ++ (jList P y).map (Sym2.map (fun v => x + v))) ?_ ?_ ?_ ?_
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact h1c
      rcases List.mem_append.1 hc with hc | hc
      · exact hC.isCycle c (List.mem_cons_of_mem _ hc)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        exact (hP.isCycle d hd).map hinj
    · rw [edgesOf_cons, edgesOf_cons, edgesOf_append]
      have h1e' := h1e
      have h2' := h2
      rw [← Multiset.coe_eq_coe] at h1e' h2' ⊢
      simp only [← Multiset.coe_add] at h1e' h2' ⊢
      exact ms_three h1e' h2'
    · refine List.Nodup.append hC.nodup (hJn.map hsinj) ?_
      intro e h1 h2
      have hx := hC.subset e h1
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h2
      exact Finset.disjoint_left.1 (disjoint_concat P x y) hx
        (Finset.mem_image_of_mem _ (mem_jList.1 hf))
    · intro e
      rw [edges_concat, Finset.mem_union, List.mem_append, Finset.mem_image]
      refine or_congr ⟨hC.subset e, hC.cover e⟩ ?_
      rw [List.mem_map]
      exact ⟨fun ⟨f, hf, he⟩ => ⟨f, mem_jList.1 hf, he⟩,
        fun ⟨f, hf, he⟩ => ⟨f, mem_jList.2 hf, he⟩⟩
  · intro e he'
    set f := Sym2.map (fun v => x + v) e with hf
    have hmem : f ∈ (qPaths qs).map (Sym2.map (fun v => x + v)) := List.mem_map_of_mem he'
    have hcnt := h1e.count_eq f
    rw [List.count_append, List.count_append] at hcnt
    have hEx1 : ((qs.map qEdge).map (Sym2.map (fun v => x + v))).count f ≤ 1 :=
      List.nodup_iff_count_le_one.1 (hExn.map hsinj) f
    have hP1 : 1 ≤ ((qPaths qs).map (Sym2.map (fun v => x + v))).count f :=
      List.count_pos_iff.2 hmem
    by_cases hin : f ∈ (qs.map qEdge).map (Sym2.map (fun v => x + v))
    · have hC1 : 1 ≤ (cycleEdges C).count f := by
        apply List.count_pos_iff.2
        obtain ⟨g, hg, hgf⟩ := List.mem_map.1 hin
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
        rw [← hgf]; exact hE q hq
      exact List.count_pos_iff.1 (by omega)
    · have h0 : ((qs.map qEdge).map (Sym2.map (fun v => x + v))).count f = 0 :=
        List.count_eq_zero.2 hin
      exact List.count_pos_iff.1 (by omega)

/-- The splice with `J⁺_y → M', y⁺∗`: a `(k+y)∗`-cycle of `J_{x+y}`. -/
theorem splice_starM {P : Shape} {x y k : ℕ} {C : List ℕ} {rest ds : List (List ℕ)}
    {qs : List ((ℕ × ℕ) × List ℕ)}
    (hC : IsDecomp (edges P x) (C :: rest)) (hk : StarM P x k C)
    (hP : IsPlusDecompM P y ds qs) (hs : PlusStarM P y qs) :
    ∃ C', IsDecomp (edges P (x + y)) (C' :: (rest ++ ds.map (List.map (fun v => x + v)))) ∧
      StarM P (x + y) (k + y) C' := by
  have hE : ∀ q ∈ qs, Sym2.map (fun v => x + v) (qEdge q) ∈ cycleEdges C := by
    intro q hq
    have hq1 : q.1 ∈ P.plus := hP.ends ▸ List.mem_map_of_mem hq
    have := hk.2.2 q.1 hq1
    simpa [qEdge] using this
  obtain ⟨C', h1, h2, h3⟩ := spliceM hC hE hP
  refine ⟨C', h1, ?_, ?_, ?_⟩
  · have hs1 : (qs.map (fun q => q.2.length)).sum = y := hs.1
    rw [h2.length_eq, List.length_append, List.length_map, hk.1, List.length_flatMap, hs1]
  · intro v hv
    rcases List.mem_append.1 (h2.subset hv) with hv | hv
    · have := hk.2.1 v hv; omega
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
      obtain ⟨q, hq, hwq⟩ := List.mem_flatMap.1 hw
      have := hP.interior q hq w hwq
      omega
  · intro ab hab
    have := h3 _ (hs.2 ab hab)
    simpa [Nat.add_assoc] using this

end SofM

end Alspach.JFW
