module

public import Iso335
public import Forest335
public import Even335
public import Finish335

@[expose] public section

/-! Even maximizers once an independent cover with bounded degree offsets is available. -/
noncomputable section
open Classical SimpleGraph Matrix Filter
namespace Trees335.Even

variable {V : Type} [Fintype V] (C : Set V) (G : SimpleGraph V)

def offset (q : ℕ) : Matrix C C ℤ :=
  Matrix.of fun i j => (shared C G i j : ℤ) - if i = j then (q:ℤ) else 0

def columns : Matrix C (↥(Cᶜ)) ℤ :=
  Matrix.of fun i u => if G.Adj i.val u.val then 1 else 0

theorem offset_diag (q : ℕ) (i : C) :
    offset C G q i i = (outside C G i : ℤ) - q := by
  simp [offset, shared, outside]

theorem offset_off (q : ℕ) (i j : C) (ne : i ≠ j) :
    offset C G q i j = (columns C G * (columns C G)ᵀ) i j := by
  simp only [offset, Matrix.of_apply, ne, ite_false, sub_zero, shared, ← Finset.sum_boole,
    Matrix.mul_apply, Matrix.transpose_apply, columns]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs <;> norm_num <;> tauto

theorem offset_hermitian (q : ℕ) :
    ((offset C G q).map (Int.cast : ℤ → ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  by_cases ne : i = j
  · subst j; rfl
  rw [transpose_apply, map_apply, map_apply, offset_off C G q i j ne,
    offset_off C G q j i (Ne.symm ne)]
  simp [Matrix.mul_apply, mul_comm]

theorem offset_gram [DecidableEq V] (q : ℕ) :
    incidence C G * (incidence C G)ᵀ =
      (q:ℝ) • (1 : Matrix C C ℝ) + (offset C G q).map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [gram_entry]
  by_cases eq : i = j
  · subst j
    simp [offset]
  simp [offset,eq]

variable {G}

theorem offset_ky [DecidableEq V] (q : ℕ) (tree : G.IsTree)
    (cover : G.IsVertexCover C) (indep : ∀ x y : C, ¬G.Adj x y) :
    ky (2*Fintype.card C) G = val (offset C G q) q := by
  let e := Equiv.Set.sumCompl C
  let iso := SimpleGraph.Iso.comap e G
  have hd : adj (G.comap e) = dilation (incidence C G) := by
    have sub : adj (G.comap e) = (adj G).submatrix e e := by
      ext i j
      simp [adj,adjMatrix_apply]
    rw [sub, cover_blocks C cover]
    have z : (adj G).submatrix (fun x : C => x.val) (fun x : C => x.val) = 0 := by
      ext i j
      simp [adj,adjMatrix_apply,indep]
    rw [z]
    rfl
  rw [← ky_iso iso]
  exact ky_dilation _ (iso.isTree_iff.mpr tree).isBipartite _ hd
    (offset_hermitian C G q) q (offset_gram C G q)

theorem cover_empty (indep : ∀ x y : C, ¬G.Adj x y) :
    (G.induce C).edgeFinset.card = 0 := by
  have empty : G.induce C = ⊥ := by
    ext i j
    exact iff_of_false (indep i j) (by simp)
  simp [empty]

theorem trace_offset {h q t : ℕ} (size : Fintype.card V = h*q+t+1)
    (tree : G.IsTree) (cover : G.IsVertexCover C) (card : Fintype.card C = h)
    (indep : ∀ x y : C, ¬G.Adj x y) :
    (offset C G q).trace = (t:ℤ) := by
  have edges := cover_edge_count C cover
  rw [cover_empty C indep, zero_add] at edges
  have total : ∑ i : C, outside C G i = h*q+t := by
    have := tree.card_edgeFinset
    omega
  simp only [Matrix.trace,diag_apply,offset_diag,Finset.sum_sub_distrib,← Nat.cast_sum,
    total, Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
  push_cast
  ring

theorem column_degree (cover : G.IsVertexCover C) (u : ↥(Cᶜ)) :
    (∑ i, columns C G i u) = (G.degree u.val : ℤ) := by
  rw [degree_of_outside C cover]
  simp [columns]

theorem column_excess [Nontrivial V] (tree : G.IsTree)
    (cover : G.IsVertexCover C) (indep : ∀ x y : C, ¬G.Adj x y) :
    (∑ u, ((∑ i, columns C G i u) - 1)) = (Fintype.card C : ℤ) - 1 := by
  have total := cover_excess C tree cover
  rw [cover_empty C indep, zero_add, ← Set.fintypeCard_eq_ncard] at total
  have each (u : ↥(Cᶜ)) : (∑ i, columns C G i u) - 1 = ((G.degree u.val - 1 : ℕ) : ℤ) := by
    rw [column_degree C cover, Nat.cast_sub (tree.preconnected.degree_pos_of_nontrivial u.val)]
    simp
  simp_rw [each]
  rw [← Nat.cast_sum]
  omega

theorem classify_offsets {h q t : ℕ} [Nontrivial V] (size : Fintype.card V = h*q+t+1)
    (tree : G.IsTree) (cover : G.IsVertexCover C) (card : Fintype.card C = h)
    (indep : ∀ x y : C, ¬ G.Adj x y)
    (binary : ∀ i, offset C G q i i = 0 ∨ offset C G q i i = 1)
    (low : ∀ v : ↥(Cᶜ), G.degree v.val ≤ 2) :
    ∃ P : Pair h, P.eligible t ∧ ∃ x : Fin h ≃ C,
      (∀ i, outside C G (x i) = q + P.mark i) ∧
      (∀ i j, (hubGraph C G).Adj (x i) (x j) ↔ P.T.Adj i j) := by
  let x := (Fintype.equivFinOfCardEq card).symm
  let P : Pair h := ⟨(hubGraph C G).comap x,
    Finset.univ.filter fun i => offset C G q (x i) (x i) = 1⟩
  have marked (i : Fin h) : (P.mark i : ℤ) = offset C G q (x i) (x i) := by
    rcases binary (x i) with e|e <;> simp [P,Pair.mark,e]
  have count : (P.marks.card : ℤ) = t := by
    calc
      _ = ∑ i, (P.mark i : ℤ) := by simp [Pair.mark]
      _ = (offset C G q).trace := by
          simp_rw [marked]
          exact Equiv.sum_comp x (fun j => offset C G q j j)
      _ = _ := trace_offset C size tree cover card indep
  have ht : P.T.IsTree := (SimpleGraph.Iso.comap x _).isTree_iff.mpr
    (hub_tree C tree cover indep low)
  refine ⟨P, ⟨ht,by exact_mod_cast count⟩, x, ?_, fun _ _ => Iff.rfl⟩
  intro i
  have d := marked i
  rw [offset_diag] at d
  omega

theorem balance (h : ℕ) (M : ℤ) (hm : 1 ≤ M) :
    ∀ᶠ q : ℕ in atTop, ∀ t < h, ∀ n, n = h*q+t+1 →
    ∀ G : SimpleGraph (Fin n), G.IsTree → Maximum n (2*h) (ky (2*h) G) →
    ∀ C : Set (Fin n), G.IsVertexCover C → Fintype.card C = h →
    (∀ x y : C, ¬ G.Adj x y) → (∀ i : C, |(outside C G i : ℤ) - q| ≤ M) →
    (∀ i, offset C G q i i = 0 ∨ offset C G q i i = 1) ∧
    ∀ v : ↥(Cᶜ), G.degree v.val ≤ 2 := by
  filter_upwards [bounded_selection h M hm,eventually_ge_atTop h] with q sel hq
  intro t ht n hn G tree max C cov card indep bound
  have bigger : 1 < n := by
    have : 0 < h*q := Nat.mul_pos (by omega) (by omega)
    omega
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr bigger
  obtain ⟨P,hp⟩ := Pair.exists_retained ht
  have pt := Pair.graph_tree hp.1.1 q
  have psize := P.graph_size hp.1 hq
  rw [← hn] at psize
  obtain ⟨H,htree,heq⟩ := realize _ pt psize (2*h)
  have wins := max.2 H htree
  have enough (i : Fin h) : P.T.degree i ≤ q + P.mark i := by
    have hi := P.T.degree_lt_card_verts i
    rw [Fintype.card_fin] at hi
    omega
  have eval := offset_ky C q tree cov indep
  rw [card] at eval
  rw [heq,P.graph_ky q pt enough,eval] at wins
  have tr := trace_offset C ((Fintype.card_fin n).trans hn) tree cov card indep
  rw [← hp.1.2] at tr
  have binary (i : C) (j : ↥(Cᶜ)) : columns C G i j = 0 ∨ columns C G i j = 1 := by
    simp [columns]
    tauto
  have unique (i j : C) (ne : i ≠ j) :
      offset C G q i j = 0 ∨ offset C G q i j = 1 := by
    have := shared_le_one C tree.isAcyclic ne
    simp [offset,ne]
    omega
  have ex := column_excess C tree cov indep
  rw [card] at ex
  obtain ⟨a,b⟩ := sel P hp.1.1 C (↥(Cᶜ)) card (offset C G q) (columns C G)
    (offset_hermitian C G q) tr (by simpa only [offset_diag] using bound)
    binary (offset_off C G q) unique ex wins
  refine ⟨a,fun i => ?_⟩
  have d := b i
  rw [column_degree C cov] at d
  omega

/-- Rigidity for even k follows once the optimizer has an independent h-cover
whose outside degrees stay within a fixed distance of the quotient. -/
theorem rigidity (h : ℕ) (M : ℤ) (hm : 1 ≤ M) :
    ∀ᶠ q : ℕ in atTop, ∀ t < h, ∀ n, n = h*q+t+1 →
    ∀ G : SimpleGraph (Fin n), G.IsTree → Maximum n (2*h) (ky (2*h) G) →
    ∀ C : Set (Fin n), G.IsVertexCover C → Fintype.card C = h →
    (∀ x y : C, ¬ G.Adj x y) → (∀ i : C, |(outside C G i : ℤ) - q| ≤ M) →
    ∃ P : Pair h, P.eligible t ∧ Nonempty (G ≃g P.graph q) := by
  filter_upwards [balance h M hm,eventually_ge_atTop h] with q sel hq
  intro t ht n hn G tree max C cov card indep bound
  have bigger : 1 < n := by
    have : 0 < h*q := Nat.mul_pos (by omega) (by omega)
    omega
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr bigger
  obtain ⟨binary,low⟩ := sel t ht n hn G tree max C cov card indep bound
  have size := (Fintype.card_fin n).trans hn
  obtain ⟨P,hp,x,degs,links⟩ := classify_offsets C size tree cov card indep binary low
  exact ⟨P,hp,P.reconstruct q hp hq size tree cov x low
    (fun i j => indep (x i) (x j)) degs links⟩
end Trees335.Even
