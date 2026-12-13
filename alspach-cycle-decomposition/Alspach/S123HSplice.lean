module

public import Alspach.S123HData19
public import Alspach.Sof3Splice

@[expose] public section

/-!
# S123H splices: the three concatenations of V §6.2 (p. 48, 49, 51)

Bryant–Horsley–Pettersson (arXiv:1204.3709) §6.2 glue decompositions of the piece graphs of
`S123HCheck` (`lGraph`, `pGraph`, `qGraph`, `rGraph`) into decompositions of `L_n` and `J_n`:

* `concatP` (V p. 48): `L_x → M, k⁺, (x-1)H` and `P_y → M', k'⁺, yH` give
  `L_{x+y} → M, M', (k+k')⁺, (x+y-1)H` (used by Lemmas 82, 83);
* `concatQ` (V p. 49): `L_x → M, k⁺, (x-1)H` and `Q_y → M', k'⁺, (y+1)H` give
  `J_{x+y} → M, M', k+k', (x+y)H` with the separation condition (`HasJH`; Lemmas 84, 85);
* `concatR` (V p. 51): `J_x → M, k, xH` and `R_y → M', yH` give `J_{x+y} → M, M', k, (x+y)H`
  (the edge `{x, x+2}` of the `x`-cycle is replaced by the shifted `R` path; Lemma 86).

The second piece is shifted by `x` (V's permutation `v ↦ v + (n - y)`). The generic tools are
`path_join` (two paths meeting only at a shared end), `cycle_join` (two paths with the same ends
and no other common vertex) and `cycle_open` (a cycle minus one edge); the edge bookkeeping is
done in `Multiset` and closed by `abel`. Path and cycle list lemmas come from `Sof3Splice`.
The hypotheses on `x, y` are those of V (`n - y ≥ 2` for `P`, `n - y ≥ 3` for `Q` and `R`).
-/

namespace Alspach.JFW.S123H

open Alspach.JFW Alspach.JFW.Sof3

/-! ## The four predicates (V p. 47-51) -/

/-- `L_n → M, k⁺, (n-1)H`. -/
def HasL (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ cs : List (List ℕ), ∃ A B : List ℕ, IsPieceDecomp (lGraph n) cs [A, B] ∧ LSide n k A B ∧
    (cs.map List.length).Perm M

/-- `P_y → M, k⁺, yH`. -/
def HasP (y k : ℕ) (M : List ℕ) : Prop :=
  ∃ cs : List (List ℕ), ∃ A₁ A₂ B₁ B₂ : List ℕ, IsPieceDecomp (pGraph y) cs [A₁, A₂, B₁, B₂] ∧
    PSide y k A₁ A₂ B₁ B₂ ∧ (cs.map List.length).Perm M

/-- `Q_y → M, k⁺, (y+1)H`. -/
def HasQ (y k : ℕ) (M : List ℕ) : Prop :=
  ∃ cs : List (List ℕ), ∃ A B : List ℕ, IsPieceDecomp (qGraph y) cs [A, B] ∧ QSide y k A B ∧
    (cs.map List.length).Perm M

/-- `R_y → M, yH`. -/
def HasR (y : ℕ) (M : List ℕ) : Prop :=
  ∃ cs : List (List ℕ), ∃ A : List ℕ, IsPieceDecomp (rGraph y) cs [A] ∧ RSide y A ∧
    (cs.map List.length).Perm M

/-! ## From the Table 19 certificates -/

theorem hasL_of {y k : ℕ} {M : List ℕ} {cs ps : List (List ℕ)} (hd : IsPieceDecomp (lGraph y) cs ps)
    (hs : LSide y k (ps.getD 0 []) (ps.getD 1 [])) (hl : cs.map List.length = M)
    (hps : ps.length = 2) : HasL y k M := by
  rcases ps with _ | ⟨A, _ | ⟨B, _ | ⟨_, _⟩⟩⟩
  · simp at hps <;> omega
  · simp at hps <;> omega
  · exact ⟨cs, A, B, hd, hs, hl ▸ List.Perm.refl _⟩
  · simp at hps <;> omega

theorem hasP_of {y k : ℕ} {M : List ℕ} {cs ps : List (List ℕ)} (hd : IsPieceDecomp (pGraph y) cs ps)
    (hs : PSide y k (ps.getD 0 []) (ps.getD 1 []) (ps.getD 2 []) (ps.getD 3 []))
    (hl : cs.map List.length = M) (hps : ps.length = 4) : HasP y k M := by
  rcases ps with _ | ⟨A₁, _ | ⟨A₂, _ | ⟨B₁, _ | ⟨B₂, _ | ⟨_, _⟩⟩⟩⟩⟩
  · simp at hps <;> omega
  · simp at hps <;> omega
  · simp at hps <;> omega
  · simp at hps <;> omega
  · exact ⟨cs, A₁, A₂, B₁, B₂, hd, hs, hl ▸ List.Perm.refl _⟩
  · simp at hps <;> omega

theorem hasQ_of {y k : ℕ} {M : List ℕ} {cs ps : List (List ℕ)} (hd : IsPieceDecomp (qGraph y) cs ps)
    (hs : QSide y k (ps.getD 0 []) (ps.getD 1 [])) (hl : cs.map List.length = M)
    (hps : ps.length = 2) : HasQ y k M := by
  rcases ps with _ | ⟨A, _ | ⟨B, _ | ⟨_, _⟩⟩⟩
  · simp at hps <;> omega
  · simp at hps <;> omega
  · exact ⟨cs, A, B, hd, hs, hl ▸ List.Perm.refl _⟩
  · simp at hps <;> omega

theorem hasR_of {y : ℕ} {M : List ℕ} {cs ps : List (List ℕ)} (hd : IsPieceDecomp (rGraph y) cs ps)
    (hs : RSide y (ps.getD 0 [])) (hl : cs.map List.length = M) (hps : ps.length = 1) :
    HasR y M := by
  rcases ps with _ | ⟨A, _ | ⟨_, _⟩⟩
  · simp at hps <;> omega
  · exact ⟨cs, A, hd, hs, hl ▸ List.Perm.refl _⟩
  · simp at hps <;> omega

/-! ## The strip edge lists -/

theorem jList_add (P : Shape) (x y : ℕ) :
    jList P (x + y) = jList P x ++ (jList P y).map (Sym2.map (fun v => x + v)) := by
  simp [jList, List.range_add, List.flatMap_append, List.flatMap_map, List.map_flatMap,
    Function.comp_def, Sym2.map_mk, Nat.add_assoc]

theorem jList_nodup (n : ℕ) : (jList .s3 n).Nodup := by
  induction n with
  | zero => simp [jList]
  | succ n ih =>
    rw [jList_add .s3 n 1]
    refine List.Nodup.append ih (List.Nodup.map (Sym2.map.injective (shift_inj n)) ?_) ?_
    · exact (show ((jList .s3 1).map nkey).Nodup by decide +kernel).of_map _
    · intro e h1 h2
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h2
      exact Finset.disjoint_left.1 (disjoint_concat .s3 n 1) (mem_jList.1 h1)
        (Finset.mem_image_of_mem _ (mem_jList.1 hf))

theorem lGraph_nodup (n : ℕ) : (lGraph n).Nodup := by
  unfold lGraph
  refine List.Nodup.append (jList_nodup n) ?_ ?_
  · rw [List.nodup_cons]
    refine ⟨?_, List.nodup_singleton _⟩
    rw [List.mem_singleton, Sym2.eq_iff]
    omega
  · intro e h1 h2
    rw [List.mem_cons, List.mem_singleton] at h2
    obtain ⟨i, hi, p, hp, he⟩ := mem_edges.1 (mem_jList.1 h1)
    simp only [Shape.pattern, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases h2 with rfl | rfl <;> rcases hp with rfl | rfl | rfl <;>
      simp only [Sym2.eq_iff] at he <;> omega

/-- A decomposition of `J_n` lists exactly the edges of `jList .s3 n`. -/
theorem perm_of_isDecomp {n : ℕ} {cs : List (List ℕ)} (h : IsDecomp (edges .s3 n) cs) :
    (edgesOf cs).Perm (jList .s3 n) :=
  (List.perm_ext_iff_of_nodup h.nodup (jList_nodup n)).2 fun e =>
    ⟨fun he => mem_jList.2 (h.subset e he), fun he => h.cover e (mem_jList.1 he)⟩

theorem jList_two : jList .s3 2 = [s(0, 1), s(1, 3), s(0, 3), s(1, 2), s(2, 4), s(1, 4)] := rfl

/-- `J_y` is `Q_y` plus `{0,1}` and `{1,2}`. -/
theorem jList_perm_q {y : ℕ} (hy : 2 ≤ y) :
    (jList .s3 y).Perm ([s(0, 1), s(1, 2)] ++ qGraph y) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = 2 + z := ⟨y - 2, by omega⟩
  rw [qGraph, jList_add, jList_two]
  exact List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

/-- The shifted `{0,1}, {1,2}` of `J_y`. -/
theorem jList_perm_q_shift (x : ℕ) {y : ℕ} (hy : 2 ≤ y) :
    (↑((jList .s3 y).map (Sym2.map (fun v => x + v))) : Multiset (Sym2 ℕ)) =
      (↑([s(x, x + 1), s(x + 1, x + 2)] : List (Sym2 ℕ)) : Multiset (Sym2 ℕ)) +
        (↑((qGraph y).map (Sym2.map (fun v => x + v))) : Multiset (Sym2 ℕ)) := by
  have hq := (jList_perm_q hy).map (Sym2.map (fun v => x + v))
  rw [List.map_append] at hq
  have e1 : [s(0, 1), s(1, 2)].map (Sym2.map (fun v => x + v)) = [s(x, x + 1), s(x + 1, x + 2)] := by
    simp [Sym2.map_mk]
  rw [e1] at hq
  rw [Multiset.coe_eq_coe.2 hq, Multiset.coe_add]

/-- V p. 48: `L_{x+y}` is `L_x` plus `P_y` shifted by `x`. -/
theorem lGraph_add (x : ℕ) {y : ℕ} (hy : 2 ≤ y) :
    (↑(lGraph (x + y)) : Multiset (Sym2 ℕ)) =
      (↑(lGraph x) : Multiset (Sym2 ℕ)) +
        (↑((pGraph y).map (Sym2.map (fun v => x + v))) : Multiset (Sym2 ℕ)) := by
  have e2 : [s(y, y + 1), s(y + 1, y + 2)].map (Sym2.map (fun v => x + v)) =
      [s(x + y, x + y + 1), s(x + y + 1, x + y + 2)] := by
    simp [Sym2.map_mk, Nat.add_assoc]
  unfold lGraph pGraph
  rw [jList_add, List.map_append, e2]
  simp only [← Multiset.coe_add]
  rw [jList_perm_q_shift x hy]
  abel

/-- V p. 49: `J_{x+y}` is `L_x` plus `Q_y` shifted by `x`. -/
theorem jList_add_q (x : ℕ) {y : ℕ} (hy : 2 ≤ y) :
    (↑(jList .s3 (x + y)) : Multiset (Sym2 ℕ)) =
      (↑(lGraph x) : Multiset (Sym2 ℕ)) +
        (↑((qGraph y).map (Sym2.map (fun v => x + v))) : Multiset (Sym2 ℕ)) := by
  unfold lGraph
  rw [jList_add]
  simp only [← Multiset.coe_add]
  rw [jList_perm_q_shift x hy]
  abel

/-- V p. 51: `R_y` shifted by `x` is the shifted `J_y` plus `{x, x+2}`. -/
theorem rGraph_shift (x y : ℕ) :
    (rGraph y).map (Sym2.map (fun v => x + v)) =
      [s(x, x + 2)] ++ (jList .s3 y).map (Sym2.map (fun v => x + v)) := by
  simp [rGraph, Sym2.map_mk]

/-! ## Vertex bounds -/

/-- Every edge of `L` has both ends below `m`. -/
def VB (L : List (Sym2 ℕ)) (m : ℕ) : Prop := ∀ e ∈ L, ∀ v ∈ e, v < m

theorem vb_jList (y : ℕ) : VB (jList .s3 y) (y + 3) := fun e he v hv => by
  have := vertex_of_mem_edges (mem_jList.1 he) hv
  simpa [vertices, Shape.width] using this

theorem vb_lGraph (x : ℕ) : VB (lGraph x) (x + 3) := by
  intro e he v hv
  rcases List.mem_append.1 he with h | h
  · exact vb_jList x e h v hv
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp only [Sym2.mem_iff] at hv <;> omega

/-- A path with at least two vertices: every vertex lies on one of its edges. -/
theorem exists_edge_of_mem {p : List ℕ} (h2 : 2 ≤ p.length) {v : ℕ} (hv : v ∈ p) :
    ∃ e ∈ pathEdges p, v ∈ e := by
  induction p with
  | nil => simp at h2
  | cons a t ih =>
    rcases t with _ | ⟨b, t⟩
    · simp at h2
    rw [pathEdges_cons_cons]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, List.mem_cons_self, Sym2.mem_mk_left _ _⟩
    · rcases t with _ | ⟨c, t⟩
      · have : v = b := by simpa using hv
        subst this
        exact ⟨_, List.mem_cons_self, Sym2.mem_mk_right _ _⟩
      · obtain ⟨e, he, hve⟩ := ih (by simp) hv
        exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

theorem vb_path {L : List (Sym2 ℕ)} {m : ℕ} {cs ps : List (List ℕ)} (h : IsPieceDecomp L cs ps)
    (hL : VB L m) {p : List ℕ} (hp : p ∈ ps) (h2 : 2 ≤ p.length) {v : ℕ} (hv : v ∈ p) : v < m := by
  obtain ⟨e, he, hve⟩ := exists_edge_of_mem h2 hv
  exact hL e (h.perm.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, he⟩))) v hve

theorem vb_cycle {L : List (Sym2 ℕ)} {m : ℕ} {cs ps : List (List ℕ)} (h : IsPieceDecomp L cs ps)
    (hL : VB L m) {l : List ℕ} (hc : l ∈ cs) {v : ℕ} (hv : v ∈ l) : v < m := by
  have h3 := (h.isCycle l hc).2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  have he : s(l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) ∈ cycleEdges l :=
    mem_cycleEdges.2 ⟨i, hi, rfl⟩
  exact hL _ (h.perm.subset (List.mem_append_left _ (mem_edgesOf.2 ⟨l, hc, he⟩))) _
    (Sym2.mem_iff.2 (Or.inl rfl))

/-! ## Path ends -/

theorem ends_comm {p : List ℕ} {a b : ℕ} (h : Ends p a b) : Ends p b a := by
  unfold Ends at *
  tauto

theorem head_form {p : List ℕ} {a b : ℕ} (h1 : p.head? = some a) (h2 : p.getLast? = some b)
    (hab : a ≠ b) : ∃ t, p = a :: (t ++ [b]) := by
  rcases p with _ | ⟨c, r⟩
  · simp at h1
  simp only [List.head?_cons, Option.some.injEq] at h1
  subst h1
  rcases List.eq_nil_or_concat r with rfl | ⟨t, z, rfl⟩
  · simp at h2
    omega
  try simp only [List.concat_eq_append] at h2 ⊢
  rw [← List.cons_append, List.getLast?_concat] at h2
  obtain rfl := Option.some.inj h2
  exact ⟨t, rfl⟩

/-- A path with ends `a ≠ b`, read from `a` to `b`. -/
theorem orient {p : List ℕ} {a b : ℕ} (h : Ends p a b) (hab : a ≠ b) :
    ∃ t, (a :: (t ++ [b])).Perm p ∧ (pathEdges (a :: (t ++ [b]))).Perm (pathEdges p) ∧
      (a :: (t ++ [b])).length = p.length := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, rfl⟩ := head_form h1 h2 hab
    exact ⟨t, List.Perm.refl _, List.Perm.refl _, rfl⟩
  · obtain ⟨t, rfl⟩ := head_form h1 h2 (Ne.symm hab)
    have e : a :: (t.reverse ++ [b]) = (b :: (t ++ [a])).reverse := by simp
    refine ⟨t.reverse, ?_, ?_, ?_⟩
    · rw [e]; exact List.reverse_perm _
    · rw [e, pathEdges_reverse]; exact List.reverse_perm _
    · simp

theorem ends_mem {p : List ℕ} {a b : ℕ} (h : Ends p a b) (hab : a ≠ b) : a ∈ p ∧ b ∈ p := by
  obtain ⟨t, hp, -, -⟩ := orient h hab
  exact ⟨hp.subset List.mem_cons_self,
    hp.subset (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩

theorem two_le_of_ends {p : List ℕ} {a b : ℕ} (h : Ends p a b) (hab : a ≠ b) : 2 ≤ p.length := by
  obtain ⟨t, -, -, hl⟩ := orient h hab
  rw [← hl]
  simp

theorem ends_shift {p : List ℕ} {a b : ℕ} (x : ℕ) (h : Ends p a b) :
    Ends (p.map (fun v => x + v)) (x + a) (x + b) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [List.head?_map, List.getLast?_map, h1, h2]; exact ⟨rfl, rfl⟩
  · right; rw [List.head?_map, List.getLast?_map, h1, h2]; exact ⟨rfl, rfl⟩

theorem mem_shift {x v : ℕ} {p : List ℕ} (h : v ∈ p.map (fun u => x + u)) : ∃ u ∈ p, v = x + u := by
  obtain ⟨u, hu, e⟩ := List.mem_map.1 h
  exact ⟨u, hu, e.symm⟩

/-- A shifted path edge. -/
theorem shift_pathEdge {x a b : ℕ} {p : List ℕ} (h : s(a, b) ∈ pathEdges p) :
    s(x + a, x + b) ∈ pathEdges (p.map (fun u => x + u)) := by
  rw [pathEdges_map]
  exact List.mem_map_of_mem (f := Sym2.map (fun u => x + u)) h

/-! ## Joining paths -/

/-- Two paths meeting only at their shared end `b` make one path. -/
theorem path_join {P Q : List ℕ} {a b c : ℕ} (hP : Ends P a b) (hQ : Ends Q b c) (hab : a ≠ b)
    (hbc : b ≠ c) (hPn : P.Nodup) (hQn : Q.Nodup) (hdis : ∀ v ∈ P, v ∈ Q → v = b) :
    ∃ R : List ℕ, Ends R a c ∧ R.Nodup ∧ R.length + 1 = P.length + Q.length ∧
      (pathEdges R).Perm (pathEdges P ++ pathEdges Q) ∧ ∀ v ∈ R, v ∈ P ∨ v ∈ Q := by
  obtain ⟨s, hsP, hsE, hsL⟩ := orient hP hab
  obtain ⟨t, htP, htE, htL⟩ := orient hQ hbc
  refine ⟨a :: (s ++ b :: (t ++ [c])), ?_, ?_, ?_, ?_, ?_⟩
  · left
    refine ⟨rfl, ?_⟩
    rw [show a :: (s ++ b :: (t ++ [c])) = (a :: (s ++ b :: t)) ++ [c] by simp,
      List.getLast?_concat]
  · rw [show a :: (s ++ b :: (t ++ [c])) = (a :: (s ++ [b])) ++ (t ++ [c]) by simp]
    have hP' := hsP.nodup_iff.2 hPn
    have hQ' := List.nodup_cons.1 (htP.nodup_iff.2 hQn)
    refine List.Nodup.append hP' hQ'.2 ?_
    intro v h1 h2
    have := hdis v (hsP.subset h1) (htP.subset (List.mem_cons_of_mem _ h2))
    subst this
    exact hQ'.1 h2
  · simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at hsL htL ⊢
    omega
  · rw [show a :: (s ++ b :: (t ++ [c])) = (a :: s) ++ b :: (t ++ [c]) by simp, pathEdges_append,
      show (a :: s) ++ [b] = a :: (s ++ [b]) by simp]
    exact hsE.append htE
  · intro v hv
    have : v ∈ a :: (s ++ [b]) ∨ v ∈ b :: (t ++ [c]) := by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv ⊢
      tauto
    rcases this with h | h
    · exact Or.inl (hsP.subset h)
    · exact Or.inr (htP.subset h)

/-- Two paths with the same ends `a ≠ b` and no other common vertex make one cycle. -/
theorem cycle_join {P Q : List ℕ} {a b : ℕ} (hP : Ends P a b) (hQ : Ends Q a b) (hab : a ≠ b)
    (hPn : P.Nodup) (hQn : Q.Nodup) (hdis : ∀ v ∈ P, v ∈ Q → v = a ∨ v = b)
    (h5 : 5 ≤ P.length + Q.length) :
    ∃ C : List ℕ, IsCycleList C ∧ C.length + 2 = P.length + Q.length ∧
      (cycleEdges C).Perm (pathEdges P ++ pathEdges Q) ∧ ∀ v ∈ C, v ∈ P ∨ v ∈ Q := by
  obtain ⟨s, hsP, hsE, hsL⟩ := orient (ends_comm hP) (Ne.symm hab)
  obtain ⟨t, htP, htE, htL⟩ := orient hQ hab
  simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil] at hsL htL
  refine ⟨b :: (s ++ [a]) ++ t, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hP' := hsP.nodup_iff.2 hPn
    obtain ⟨haQ, hQ'⟩ := List.nodup_cons.1 (htP.nodup_iff.2 hQn)
    have ht : t.Nodup := hQ'.of_append_left
    have hbt : b ∉ t := fun hb => List.disjoint_of_nodup_append hQ' hb (List.mem_singleton_self _)
    refine List.Nodup.append hP' ht ?_
    intro v h1 h2
    rcases hdis v (hsP.subset h1)
        (htP.subset (List.mem_cons_of_mem _ (List.mem_append_left _ h2))) with rfl | rfl
    · exact haQ (List.mem_append_left _ h2)
    · exact hbt h2
  · simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil]
    omega
  · simp only [List.length_cons, List.length_append, List.length_singleton, List.length_nil]
    omega
  · rw [cyc_split]
    exact hsE.append htE
  · intro v hv
    have : v ∈ b :: (s ++ [a]) ∨ v ∈ a :: (t ++ [b]) := by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv ⊢
      tauto
    rcases this with h | h
    · exact Or.inl (hsP.subset h)
    · exact Or.inr (htP.subset h)

/-- A cycle with the edge `{u, v}` removed is a path from `u` to `v` on the same vertices. -/
theorem cycle_open {C : List ℕ} (hC : IsCycleList C) {u v : ℕ} (he : s(u, v) ∈ cycleEdges C) :
    ∃ P : List ℕ, Ends P u v ∧ P.Nodup ∧ P.length = C.length ∧ (∀ w, w ∈ P ↔ w ∈ C) ∧
      (pathEdges P ++ [s(u, v)]).Perm (cycleEdges C) := by
  obtain ⟨a, b, mid, hab, hRp, hRe⟩ := exists_open (by have := hC.2; omega) he
  have hs := cyc_split a b mid []
  simp only [List.append_nil, List.nil_append, pathEdges_cons_cons, pathEdges_single] at hs
  have hE : (pathEdges (b :: (mid ++ [a])) ++ [s(u, v)]).Perm (cycleEdges C) := by
    rw [hab, ← hs]; exact hRe
  have hl : (b :: (mid ++ [a])).getLast? = some a := by
    rw [← List.cons_append, List.getLast?_concat]
  refine ⟨b :: (mid ++ [a]), ?_, hRp.nodup_iff.2 hC.1, hRp.length_eq, fun w => hRp.mem_iff, hE⟩
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, hl⟩
  · exact Or.inl ⟨rfl, hl⟩

/-! ## The separation condition -/

theorem sep_of {n : ℕ} {cs : List (List ℕ)}
    (h : ∀ c ∈ cs, (∀ v ∈ c, 3 ≤ v) ∨ (∀ v ∈ c, v ≠ n ∧ v ≠ n + 1 ∧ v ≠ n + 2)) : Sep n cs := by
  unfold Sep
  intro c hc
  rcases h c hc with h | h
  · exact ⟨fun h' => by have := h _ h'.1; omega, fun h' => by have := h _ h'.1; omega,
      fun h' => by have := h _ h'.1; omega⟩
  · exact ⟨fun h' => (h _ h'.2).1 rfl, fun h' => (h _ h'.2).2.1 rfl, fun h' => (h _ h'.2).2.2 rfl⟩

/-- `sep_of` with a third kind of cycle: one missing `0`, `n + 1` and `n + 2`. -/
theorem sep_of0 {n : ℕ} {cs : List (List ℕ)}
    (h : ∀ c ∈ cs, (∀ v ∈ c, 3 ≤ v) ∨ (∀ v ∈ c, v ≠ n ∧ v ≠ n + 1 ∧ v ≠ n + 2) ∨
      (0 ∉ c ∧ ∀ v ∈ c, v ≠ n + 1 ∧ v ≠ n + 2)) : Sep n cs := by
  intro c hc
  rcases h c hc with h | h | ⟨h0, h⟩
  · exact ⟨fun h' => by have := h _ h'.1; omega, fun h' => by have := h _ h'.1; omega,
      fun h' => by have := h _ h'.1; omega⟩
  · exact ⟨fun h' => (h _ h'.2).1 rfl, fun h' => (h _ h'.2).2.1 rfl, fun h' => (h _ h'.2).2.2 rfl⟩
  · exact ⟨fun h' => h0 h'.1, fun h' => (h _ h'.2).1 rfl, fun h' => (h _ h'.2).2 rfl⟩

/-! ## Shifted pieces -/

theorem shift_cycles {x : ℕ} {ds : List (List ℕ)} (h : ∀ d ∈ ds, IsCycleList d) :
    ∀ d ∈ ds.map (List.map (fun v => x + v)), IsCycleList d := by
  intro d hd
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  exact (h d' hd').map (shift_inj x)

theorem shift_cycle_ge {x : ℕ} {ds : List (List ℕ)} {d : List ℕ}
    (hd : d ∈ ds.map (List.map (fun v => x + v))) : ∀ v ∈ d, x ≤ v := by
  intro v hv
  obtain ⟨d', -, rfl⟩ := List.mem_map.1 hd
  obtain ⟨u, -, rfl⟩ := mem_shift hv
  omega

/-! ## Concatenation with `P_y` (V p. 48) -/

/-- `concatP` with its witnesses exposed: the new `A` misses `0` whenever the old one does. -/
theorem concatP_core {x y k k' : ℕ} {M M' : List ℕ} {cs : List (List ℕ)} {A B : List ℕ}
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : IsPieceDecomp (lGraph x) cs [A, B]) (hLs : LSide x k A B)
    (hM : (cs.map List.length).Perm M) (hP : HasP y k' M') :
    ∃ cs' : List (List ℕ), ∃ R S : List ℕ, IsPieceDecomp (lGraph (x + y)) cs' [R, S] ∧
      LSide (x + y) (k + k') R S ∧ (0 ∉ A → 0 ∉ R) ∧ (cs'.map List.length).Perm (M ++ M') := by
  obtain ⟨hAe, hAl, hBe, hBl, hB0, hB1, hB2⟩ := hLs
  obtain ⟨ds, A₁, A₂, B₁, B₂, hd', ⟨hAends, hAdis, hA₁2, hA₂2, hAlen, hBends, hBdis, hB₁0, hB₂0,
    hBlen⟩, hM'⟩ := hP
  obtain ⟨c₁, c₂, hA₁e, hA₂e, hc⟩ : ∃ c₁ c₂, Ends A₁ 0 c₁ ∧ Ends A₂ 1 c₂ ∧
      ((c₁ = y ∧ c₂ = y + 1) ∨ (c₁ = y + 1 ∧ c₂ = y)) := by
    rcases hAends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨d₁, d₂, hB₁e, hB₂e, hdd⟩ : ∃ d₁ d₂, Ends B₁ 1 d₁ ∧ Ends B₂ 2 d₂ ∧
      ((d₁ = y + 1 ∧ d₂ = y + 2) ∨ (d₁ = y + 2 ∧ d₂ = y + 1)) := by
    rcases hBends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
  have hc₁ : 2 ≤ c₁ := by omega
  have hc₂ : 2 ≤ c₂ := by omega
  have hd₁ : 3 ≤ d₁ := by omega
  have hd₂ : 3 ≤ d₂ := by omega
  -- the pieces
  have hmemP : ∀ p ∈ [A₁, A₂, B₁, B₂], p.Nodup := hd'.pathNodup
  have hA₁n := hmemP A₁ (by simp)
  have hA₂n := hmemP A₂ (by simp)
  have hB₁n := hmemP B₁ (by simp)
  have hB₂n := hmemP B₂ (by simp)
  have hAn := hd.pathNodup A (by simp)
  have hBn := hd.pathNodup B (by simp)
  have hAv : ∀ v ∈ A, v < x + 3 := fun v hv =>
    vb_path hd (vb_lGraph x) (by simp) (two_le_of_ends hAe (by omega)) hv
  have hBv : ∀ v ∈ B, v < x + 3 := fun v hv =>
    vb_path hd (vb_lGraph x) (by simp) (two_le_of_ends hBe (by omega)) hv
  have h0A₁ := (ends_mem hA₁e (by omega)).1
  have h1A₂ := (ends_mem hA₂e (by omega)).1
  have h1B₁ := (ends_mem hB₁e (by omega)).1
  have h2B₂ := (ends_mem hB₂e (by omega)).1
  -- the new `A`: `A₁ + A + A₂`
  have eA₁ : Ends (A₁.map (fun v => x + v)) (x + c₁) x := by
    have := ends_comm (ends_shift x hA₁e); rwa [Nat.add_zero] at this
  have eA₂ : Ends (A₂.map (fun v => x + v)) (x + 1) (x + c₂) := ends_shift x hA₂e
  obtain ⟨R₁, hR₁e, hR₁n, hR₁l, hR₁E, hR₁m⟩ := path_join eA₁ hAe (by omega) (by omega)
    (hA₁n.map (shift_inj x)) hAn (by
      intro v hv hvA
      obtain ⟨u, hu, rfl⟩ := mem_shift hv
      have := hAv _ hvA
      have hu1 : u ≠ 1 := fun h => hAdis u hu (h ▸ h1A₂)
      have hu2 : u ≠ 2 := fun h => hA₁2 (h ▸ hu)
      omega)
  obtain ⟨R₂, hR₂e, hR₂n, hR₂l, hR₂E, hR₂m⟩ := path_join hR₁e eA₂ (by omega) (by omega) hR₁n
    (hA₂n.map (shift_inj x)) (by
      intro v hv hv2
      obtain ⟨u', hu', rfl⟩ := mem_shift hv2
      rcases hR₁m _ hv with h | h
      · obtain ⟨u, hu, he⟩ := mem_shift h
        have : u = u' := by omega
        subst this
        exact absurd hu' (hAdis u hu)
      · have := hAv _ h
        have hu0 : u' ≠ 0 := fun e => hAdis 0 h0A₁ (e ▸ hu')
        have hu2 : u' ≠ 2 := fun e => hA₂2 (e ▸ hu')
        omega)
  -- the new `B`: `B₁ + B + B₂`
  have eB₁ : Ends (B₁.map (fun v => x + v)) (x + d₁) (x + 1) := ends_comm (ends_shift x hB₁e)
  have eB₂ : Ends (B₂.map (fun v => x + v)) (x + 2) (x + d₂) := ends_shift x hB₂e
  obtain ⟨S₁, hS₁e, hS₁n, hS₁l, hS₁E, hS₁m⟩ := path_join eB₁ hBe (by omega) (by omega)
    (hB₁n.map (shift_inj x)) hBn (by
      intro v hv hvB
      obtain ⟨u, hu, rfl⟩ := mem_shift hv
      have := hBv _ hvB
      have hu0 : u ≠ 0 := fun h => hB₁0 (h ▸ hu)
      have hu2 : u ≠ 2 := fun h => hBdis u hu (h ▸ h2B₂)
      omega)
  obtain ⟨S₂, hS₂e, hS₂n, hS₂l, hS₂E, hS₂m⟩ := path_join hS₁e eB₂ (by omega) (by omega) hS₁n
    (hB₂n.map (shift_inj x)) (by
      intro v hv hv2
      obtain ⟨u', hu', rfl⟩ := mem_shift hv2
      rcases hS₁m _ hv with h | h
      · obtain ⟨u, hu, he⟩ := mem_shift h
        have : u = u' := by omega
        subst this
        exact absurd hu' (hBdis u hu)
      · have := hBv _ h
        have hu0 : u' ≠ 0 := fun e => hB₂0 (e ▸ hu')
        have hu1 : u' ≠ 1 := fun e => hBdis 1 h1B₁ (e ▸ hu')
        omega)
  simp only [List.length_map] at hR₁l hR₂l hS₁l hS₂l
  refine ⟨cs ++ ds.map (List.map (fun v => x + v)), R₂, S₂, ⟨?_, ?_, ?_, lGraph_nodup _⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hd.isCycle c hc
    · exact shift_cycles hd'.isCycle c hc
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hR₂n
    · exact hS₂n
  · rw [← Multiset.coe_eq_coe]
    have m1 := Multiset.coe_eq_coe.2 hd.perm
    have m2 := Multiset.coe_eq_coe.2 (hd'.perm.map (Sym2.map (fun v => x + v)))
    rw [List.map_append, ← edgesOf_map] at m2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
      ← pathEdges_map, ← Multiset.coe_add] at m1 m2
    have mR₁ := Multiset.coe_eq_coe.2 hR₁E
    have mR₂ := Multiset.coe_eq_coe.2 hR₂E
    have mS₁ := Multiset.coe_eq_coe.2 hS₁E
    have mS₂ := Multiset.coe_eq_coe.2 hS₂E
    simp only [← Multiset.coe_add] at mR₁ mR₂ mS₁ mS₂
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, edgesOf_append,
      ← Multiset.coe_add]
    rw [lGraph_add x hy, ← m1, ← m2, mR₂, mR₁, mS₂, mS₁]
    abel
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, show x + (y + 1) = x + y + 1 by omega] at hR₂e; exact hR₂e
    · rw [h1, h2, show x + (y + 1) = x + y + 1 by omega] at hR₂e; exact ends_comm hR₂e
  · omega
  · rcases hdd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, show x + (y + 1) = x + y + 1 by omega, show x + (y + 2) = x + y + 2 by omega] at hS₂e
      exact hS₂e
    · rw [h1, h2, show x + (y + 1) = x + y + 1 by omega, show x + (y + 2) = x + y + 2 by omega] at hS₂e
      exact ends_comm hS₂e
  · omega
  · -- `0, 1, 2 ∉ B`
    have key : ∀ v ∈ S₂, 3 ≤ v := by
      intro v hv
      rcases hS₂m v hv with h | h
      · rcases hS₁m v h with h | h
        · obtain ⟨u, hu, rfl⟩ := mem_shift h
          have : u ≠ 0 := fun e => hB₁0 (e ▸ hu)
          omega
        · have : v ≠ 0 := fun e => hB0 (e ▸ h)
          have : v ≠ 1 := fun e => hB1 (e ▸ h)
          have : v ≠ 2 := fun e => hB2 (e ▸ h)
          omega
      · obtain ⟨u, hu, rfl⟩ := mem_shift h
        have : u ≠ 0 := fun e => hB₂0 (e ▸ hu)
        omega
    exact ⟨fun h => by have := key _ h; omega, fun h => by have := key _ h; omega,
      fun h => by have := key _ h; omega⟩
  · -- `0 ∉ A` is kept (the shifted parts lie at `x ≥ 2` and above)
    intro hA0 h0
    rcases hR₂m 0 h0 with h | h
    · rcases hR₁m 0 h with h | h
      · obtain ⟨u, -, hu⟩ := mem_shift h
        omega
      · exact hA0 h
    · obtain ⟨u, -, hu⟩ := mem_shift h
      omega
  · rw [List.map_append, map_length_map]
    exact hM.append hM'

/-- **`L_x ⊕ P_y`** (V p. 48): `L_x → M, k⁺, (x-1)H` and `P_y → M', k'⁺, yH` give
`L_{x+y} → M, M', (k+k')⁺, (x+y-1)H`. -/
theorem concatP {x y k k' : ℕ} {M M' : List ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hL : HasL x k M)
    (hP : HasP y k' M') : HasL (x + y) (k + k') (M ++ M') := by
  obtain ⟨cs, A, B, hd, hLs, hM⟩ := hL
  obtain ⟨cs', R, S, h1, h2, -, h4⟩ := concatP_core hx hy hd hLs hM hP
  exact ⟨cs', R, S, h1, h2, h4⟩

/-! ## Concatenation with `Q_y` (V p. 49) -/

/-- `concatQ` with its witnesses exposed. The `(k+k')`-cycle meets the separation condition if
the `L_x` path misses `0` or the `Q_y` path misses `y` (`QSide` asks the second). -/
theorem concatQ_core {x y k k' : ℕ} {M M' : List ℕ} {cs ds : List (List ℕ)} {A B A' B' : List ℕ}
    (hx : 3 ≤ x) (hy : 3 ≤ y) (hk : 3 ≤ k + k')
    (hd : IsPieceDecomp (lGraph x) cs [A, B]) (hLs : LSide x k A B)
    (hM : (cs.map List.length).Perm M) (hd' : IsPieceDecomp (qGraph y) ds [A', B'])
    (hA'e : Ends A' 0 1) (hA'l : A'.length = k' + 1) (hA'2 : 2 ∉ A') (hA'y1 : y + 1 ∉ A')
    (hA'y2 : y + 2 ∉ A') (hB'e : Ends B' 1 2) (hB'l : B'.length = y + 2) (hB'0 : 0 ∉ B')
    (hB'yy : s(y, y + 2) ∈ pathEdges B') (hM' : (ds.map List.length).Perm M')
    (hor : 0 ∉ A ∨ y ∉ A') : HasJH (x + y) (k + k') (M ++ M') := by
  obtain ⟨hAe, hAl, hBe, hBl, hB0, hB1, hB2⟩ := hLs
  have hAn := hd.pathNodup A (by simp)
  have hBn := hd.pathNodup B (by simp)
  have hA'n := hd'.pathNodup A' (by simp)
  have hB'n := hd'.pathNodup B' (by simp)
  have hAv : ∀ v ∈ A, v < x + 3 := fun v hv =>
    vb_path hd (vb_lGraph x) (by simp) (two_le_of_ends hAe (by omega)) hv
  have hBv : ∀ v ∈ B, v < x + 3 := fun v hv =>
    vb_path hd (vb_lGraph x) (by simp) (two_le_of_ends hBe (by omega)) hv
  have hcv : ∀ c ∈ cs, ∀ v ∈ c, v < x + 3 := fun c hc v hv => vb_cycle hd (vb_lGraph x) hc hv
  have eA' : Ends (A'.map (fun v => x + v)) x (x + 1) := by
    have := ends_shift x hA'e; rwa [Nat.add_zero] at this
  have eB' : Ends (B'.map (fun v => x + v)) (x + 1) (x + 2) := ends_shift x hB'e
  -- the `(k+k')`-cycle: `A + A'`
  obtain ⟨C₁, hC₁, hC₁l, hC₁E, hC₁m⟩ := cycle_join hAe eA' (by omega) hAn
    (hA'n.map (shift_inj x)) (by
      intro v hv hv'
      obtain ⟨u, hu, rfl⟩ := mem_shift hv'
      have := hAv _ hv
      have : u ≠ 2 := fun e => hA'2 (e ▸ hu)
      omega) (by simp only [List.length_map]; omega)
  -- the `(x+y)`-cycle: `B + B'`
  obtain ⟨C₂, hC₂, hC₂l, hC₂E, hC₂m⟩ := cycle_join hBe eB' (by omega) hBn
    (hB'n.map (shift_inj x)) (by
      intro v hv hv'
      obtain ⟨u, hu, rfl⟩ := mem_shift hv'
      have := hBv _ hv
      have : u ≠ 0 := fun e => hB'0 (e ▸ hu)
      omega) (by simp only [List.length_map]; omega)
  simp only [List.length_map] at hC₁l hC₂l
  have hC₂ge : ∀ v ∈ C₂, 3 ≤ v := by
    intro v hv
    rcases hC₂m v hv with h | h
    · have : v ≠ 0 := fun e => hB0 (e ▸ h)
      have : v ≠ 1 := fun e => hB1 (e ▸ h)
      have : v ≠ 2 := fun e => hB2 (e ▸ h)
      omega
    · obtain ⟨u, -, rfl⟩ := mem_shift h
      omega
  refine ⟨cs ++ ds.map (List.map (fun v => x + v)), C₁, C₂, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine isDecomp_of_perm ?_ ?_ (jList_nodup _) (fun e => mem_jList)
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hc | hc) | rfl | rfl
      · exact hd.isCycle c hc
      · exact shift_cycles hd'.isCycle c hc
      · exact hC₁
      · exact hC₂
    · rw [← Multiset.coe_eq_coe]
      have m1 := Multiset.coe_eq_coe.2 hd.perm
      have m2 := Multiset.coe_eq_coe.2 (hd'.perm.map (Sym2.map (fun v => x + v)))
      rw [List.map_append, ← edgesOf_map] at m2
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
        ← pathEdges_map, ← Multiset.coe_add] at m1 m2
      have mC₁ := Multiset.coe_eq_coe.2 hC₁E
      have mC₂ := Multiset.coe_eq_coe.2 hC₂E
      simp only [← Multiset.coe_add] at mC₁ mC₂
      simp only [edgesOf_append, edgesOf_cons, edgesOf_nil, List.append_nil, ← Multiset.coe_add]
      rw [jList_add_q x (by omega), ← m1, ← m2, mC₁, mC₂]
      abel
  · omega
  · omega
  · exact fun h => by have := hC₂ge _ h; omega
  · exact fun h => by have := hC₂ge _ h; omega
  · exact fun h => by have := hC₂ge _ h; omega
  · have h1 : s(x + y, x + (y + 2)) ∈ pathEdges (B'.map (fun v => x + v)) := shift_pathEdge hB'yy
    rw [show x + (y + 2) = x + y + 2 by omega] at h1
    exact hC₂E.symm.subset (List.mem_append_right _ h1)
  · apply sep_of0
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (hc | hc) | rfl | rfl
    · right; left
      intro v hv
      have := hcv c hc v hv
      omega
    · left
      intro v hv
      have := shift_cycle_ge hc v hv
      omega
    · rcases hor with hA0 | hA'y
      · -- the `(k+k')`-cycle avoids `0`, `x+y+1` and `x+y+2`
        right; right
        refine ⟨fun h0 => ?_, fun v hv => ?_⟩
        · rcases hC₁m 0 h0 with h | h
          · exact hA0 h
          · obtain ⟨u, -, hu⟩ := mem_shift h
            omega
        · rcases hC₁m v hv with h | h
          · have := hAv _ h
            omega
          · obtain ⟨u, hu, rfl⟩ := mem_shift h
            have : u ≠ y + 1 := fun e => hA'y1 (e ▸ hu)
            have : u ≠ y + 2 := fun e => hA'y2 (e ▸ hu)
            omega
      · -- the `(k+k')`-cycle avoids `x+y`, `x+y+1` and `x+y+2`
        right; left
        intro v hv
        rcases hC₁m v hv with h | h
        · have := hAv _ h
          omega
        · obtain ⟨u, hu, rfl⟩ := mem_shift h
          have : u ≠ y := fun e => hA'y (e ▸ hu)
          have : u ≠ y + 1 := fun e => hA'y1 (e ▸ hu)
          have : u ≠ y + 2 := fun e => hA'y2 (e ▸ hu)
          omega
    · left
      exact hC₂ge
  · rw [List.map_append, map_length_map]
    exact hM.append hM'

/-- **`L_x ⊕ Q_y`** (V p. 49): `L_x → M, k⁺, (x-1)H` and `Q_y → M', k'⁺, (y+1)H` give
`J_{x+y} → M, M', k+k', (x+y)H`, with no cycle through both `i` and `i + x + y` (`i < 3`). -/
theorem concatQ {x y k k' : ℕ} {M M' : List ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hk : 3 ≤ k + k')
    (hL : HasL x k M) (hQ : HasQ y k' M') : HasJH (x + y) (k + k') (M ++ M') := by
  obtain ⟨cs, A, B, hd, hLs, hM⟩ := hL
  obtain ⟨ds, A', B', hd', ⟨hA'e, hA'l, hA'2, hA'y, hA'y1, hA'y2, hB'e, hB'l, hB'0, hB'yy⟩,
    hM'⟩ := hQ
  exact concatQ_core hx hy hk hd hLs hM hd' hA'e hA'l hA'2 hA'y1 hA'y2 hB'e hB'l hB'0 hB'yy hM'
    (Or.inr hA'y)

/-! ## Concatenation with `R_y` (V p. 51) -/

/-- **`J_x ⊕ R_y`** (V p. 51): `J_x → M, k, xH` and `R_y → M', yH` give `J_{x+y} → M, M', k,
(x+y)H`; the edge `{x, x+2}` of the `x`-cycle is replaced by the shifted path of `R_y`. -/
theorem concatR {x y k : ℕ} {M M' : List ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y) (hJ : HasJH x k M)
    (hR : HasR y M') : HasJH (x + y) k (M ++ M') := by
  obtain ⟨cs, kc, h, hd, ⟨hkl, hhl, hh0, hh1, hh2, hhe⟩, -, hM⟩ := hJ
  obtain ⟨ds, A, hd', ⟨hAe, hAl, hA1, hAyy⟩, hM'⟩ := hR
  have hmem : ∀ c ∈ cs ++ [kc, h], ∀ v ∈ c, v < x + 3 := fun c hc v hv => by
    have := lt_of_mem_cycle hd hc hv
    simpa [Shape.width] using this
  have hhc := hd.isCycle h (by simp)
  obtain ⟨P, hPe, hPn, hPl, hPm, hPE⟩ := cycle_open hhc hhe
  have hAn := hd'.pathNodup A (by simp)
  have eA : Ends (A.map (fun v => x + v)) x (x + 2) := by
    have := ends_shift x hAe; rwa [Nat.add_zero] at this
  obtain ⟨C, hC, hCl, hCE, hCm⟩ := cycle_join hPe eA (by omega) hPn (hAn.map (shift_inj x)) (by
      intro v hv hv'
      obtain ⟨u, hu, rfl⟩ := mem_shift hv'
      have := hmem h (by simp) _ ((hPm _).1 hv)
      have : u ≠ 1 := fun e => hA1 (e ▸ hu)
      omega) (by simp only [List.length_map]; omega)
  simp only [List.length_map] at hCl
  have hCge : ∀ v ∈ C, 3 ≤ v := by
    intro v hv
    rcases hCm v hv with h' | h'
    · have hv' := (hPm _).1 h'
      have : v ≠ 0 := fun e => hh0 (e ▸ hv')
      have : v ≠ 1 := fun e => hh1 (e ▸ hv')
      have : v ≠ 2 := fun e => hh2 (e ▸ hv')
      omega
    · obtain ⟨u, -, rfl⟩ := mem_shift h'
      omega
  refine ⟨cs ++ ds.map (List.map (fun v => x + v)), kc, C, ?_, ⟨hkl, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine isDecomp_of_perm ?_ ?_ (jList_nodup _) (fun e => mem_jList)
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hc | hc) | rfl | rfl
      · exact hd.isCycle c (by simp [hc])
      · exact shift_cycles hd'.isCycle c hc
      · exact hd.isCycle c (by simp)
      · exact hC
    · rw [← Multiset.coe_eq_coe]
      have mJ := Multiset.coe_eq_coe.2 (perm_of_isDecomp hd)
      have m2 := Multiset.coe_eq_coe.2 (hd'.perm.map (Sym2.map (fun v => x + v)))
      rw [List.map_append, ← edgesOf_map, rGraph_shift] at m2
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← pathEdges_map,
        ← Multiset.coe_add] at m2
      simp only [edgesOf_append, edgesOf_cons, edgesOf_nil, List.append_nil,
        ← Multiset.coe_add] at mJ
      have mh := Multiset.coe_eq_coe.2 hPE
      have mC := Multiset.coe_eq_coe.2 hCE
      simp only [← Multiset.coe_add] at mh mC
      simp only [edgesOf_append, edgesOf_cons, edgesOf_nil, List.append_nil, ← Multiset.coe_add]
      rw [jList_add, ← Multiset.coe_add, ← mJ, ← mh, mC]
      have e : ∀ a b c g p : Multiset (Sym2 ℕ), a + b + (c + (p + g)) =
          (a + c + p) + (b + g) := by intros; abel
      rw [e, m2]
      abel
  · omega
  · exact fun h => by have := hCge _ h; omega
  · exact fun h => by have := hCge _ h; omega
  · exact fun h => by have := hCge _ h; omega
  · have h1 : s(x + y, x + (y + 2)) ∈ pathEdges (A.map (fun v => x + v)) := shift_pathEdge hAyy
    rw [show x + (y + 2) = x + y + 2 by omega] at h1
    exact hCE.symm.subset (List.mem_append_right _ h1)
  · apply sep_of
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (hc | hc) | rfl | rfl
    · right
      intro v hv
      have := hmem c (by simp [hc]) v hv
      omega
    · left
      intro v hv
      have := shift_cycle_ge hc v hv
      omega
    · right
      intro v hv
      have := hmem c (by simp) v hv
      omega
    · left
      exact hCge
  · rw [List.map_append, map_length_map]
    exact hM.append hM'

/-! ## Checks on Table 19 data -/

end Alspach.JFW.S123H
