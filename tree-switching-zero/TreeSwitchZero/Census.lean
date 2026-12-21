module

public import TreeSwitchZero.PathFive

@[expose] public section


/-! Exact signing certificates, including the cases with repeated eigenvalues.
Input matches the reviewed witnesses, with the monic coefficient implicit and
the other coefficients listed here in *ascending* order. -/

namespace TreeSwitchZero.CensusCheck
open Matrix Polynomial TreeSwitch TreePilot

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def poly : List ℤ → ℝ[X]
  | [] => 1
  | c :: cs => X * poly cs + C (c : ℝ)

theorem poly_spec (cs : List ℤ) : (poly cs).Monic ∧ (poly cs).natDegree = cs.length := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    have hd : (X * poly cs).natDegree = cs.length + 1 := by
      rw [natDegree_mul X_ne_zero ih.1.ne_zero, ih.2, natDegree_X, add_comm]
    have lt : (C (c : ℝ)).natDegree < (X * poly cs).natDegree := by simp [hd]
    rw [poly, natDegree_add_eq_left_of_natDegree_lt lt, hd]
    exact ⟨(monic_X.mul ih.1).add_of_left (degree_lt_degree lt), rfl⟩

def horner (A : Matrix V V ℤ) : List ℤ → Matrix V V ℤ
  | [] => 1
  | c :: cs => A * horner A cs + c • (1 : Matrix V V ℤ)

theorem eval_poly (A : Matrix V V ℤ) (cs : List ℤ) :
    aeval (A.map (Int.castRingHom ℝ)) (poly cs) =
      (Int.castRingHom ℝ).mapMatrix (horner A cs) := by
  induction cs with
  | nil => simp [poly, horner]
  | cons c cs ih =>
    rw [poly, horner, map_add, map_mul, aeval_X, ih, aeval_C,
      Algebra.algebraMap_eq_smul_one, map_add, map_mul, map_zsmul, map_one, Int.cast_smul_eq_zsmul]
    rfl

/-- This is the conclusion demanded in the exceptional branch of the pilot. -/
def Certified (A : Matrix V V ℝ) : Prop :=
  ∃ (s : V → ℤˣ) (q : ℝ[X]), q.Monic ∧ aeval A q = 0 ∧
    LinearIndependent ℝ (fun i : Fin q.natDegree => (A ^ (i : ℕ)) *ᵥ val s)

theorem certify (A : Matrix V V ℤ) (s : V → ℤˣ) (cs : List ℤ)
    (rows : Fin cs.length → V) (L : Matrix (Fin cs.length) (Fin cs.length) (ZMod 1009))
    (hz : horner A cs = 0)
    (hi : L * (Int.castRingHom (ZMod 1009)).mapMatrix
      ((walks A s cs.length).submatrix rows id) = 1) :
    Certified (A.map (Int.castRingHom ℝ)) := by
  refine ⟨s, poly cs, (poly_spec cs).1, ?_, ?_⟩
  · rw [eval_poly, hz, map_zero]
  · rw [(poly_spec cs).2]
    exact modular_rank A s rows L hi


variable {W : Type} [Fintype W] [DecidableEq W]

/-- The certificate transports along any vertex relabelling, including between
distinct vertex types. The signing is pulled back by the inverse equivalence. -/
theorem Certified.reindex {A : Matrix V V ℝ} (ha : Certified A) (e : V ≃ W) :
    Certified (Matrix.reindex e e A) := by
  obtain ⟨s, q, hm, hz, hi⟩ := ha
  rw [← coe_reindexAlgEquiv ℝ]
  refine ⟨s ∘ e.symm, q, hm, ?_, ?_⟩
  · rw [aeval_algHom_apply, hz, map_zero]
  · apply LinearIndependent.of_comp (LinearMap.funLeft ℝ ℝ e)
    convert hi using 1
    funext i
    rw [Function.comp_apply, ← map_pow, coe_reindexAlgEquiv, reindex_apply,
      submatrix_mulVec_equiv]
    have h : val (s ∘ e.symm) ∘ e.symm.symm = val s := by
      funext j
      simp [val]
    rw [h]
    funext j
    change (_ *ᵥ _) (e.symm (e j)) = _
    rw [Equiv.symm_apply_apply]

theorem Certified.iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (ha : Certified (G.adjMatrix ℝ)) (e : G ≃g H) : Certified (H.adjMatrix ℝ) := by
  have eq : H.adjMatrix ℝ = Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) := by
    ext i j
    change H.adjMatrix ℝ i j = G.adjMatrix ℝ (e.symm i) (e.symm j)
    simp only [SimpleGraph.adjMatrix_apply, e.symm.map_rel_iff]
  rw [eq]
  exact ha.reindex _

theorem Certified.all_roots [Nonempty V] {A : Matrix V V ℝ}
    (ha : Certified A) (hs : A.IsSymm) :
    ∃ s : V → ℤˣ, ∀ l ∈ (switched A s).charpoly.roots, MainAt (switched A s) l := by
  obtain ⟨s, q, hm, hz, hi⟩ := ha
  exact ⟨s, main_of_certificate A hs s q hm hz hi⟩



/-! Sparse recurrences avoid recomputing high matrix powers in the kernel. -/

def adj (N : V → Finset V) : Matrix V V ℤ :=
  Matrix.of fun i j => if j ∈ N i then 1 else 0

theorem step (N : V → Finset V) (v : V → ℤ) (i : V) :
    (adj N *ᵥ v) i = ∑ j ∈ N i, v j := by
  simp [adj, mulVec, dotProduct]

def sparseHorner (N : V → Finset V) : List ℤ → Matrix V V ℤ
  | [] => 1
  | c :: cs => Matrix.of fun i j =>
    (∑ k ∈ N i, sparseHorner N cs k j) + if i = j then c else 0

theorem sparseHorner_eq (N : V → Finset V) (cs : List ℤ) :
    sparseHorner N cs = horner (adj N) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [sparseHorner, horner, ih]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    simp [adj, Matrix.mul_apply, mul_ite]

def walk (N : V → Finset V) (s : V → ℤˣ) : ℕ → V → ℤ
  | 0 => fun i => s i
  | d + 1 => fun i => ∑ j ∈ N i, walk N s d j

theorem walk_eq (N : V → Finset V) (s : V → ℤˣ) (d : ℕ) :
    walk N s d = (adj N ^ d) *ᵥ fun i => (s i : ℤ) := by
  induction d with
  | zero => simp [walk]
  | succ d ih =>
    rw [walk, pow_succ', ← mulVec_mulVec, ← ih]
    exact funext fun i => (step N _ i).symm

def minor (N : V → Finset V) (s : V → ℤˣ) {d : ℕ} (rows : Fin d → V) :
    Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => walk N s j.val (rows i)

theorem certify_sparse (N : V → Finset V) (s : V → ℤˣ) (cs : List ℤ)
    (rows : Fin cs.length → V) (L : Matrix (Fin cs.length) (Fin cs.length) (ZMod 1009))
    (hz : sparseHorner N cs = 0)
    (hi : L * (Int.castRingHom (ZMod 1009)).mapMatrix (minor N s rows) = 1) :
    Certified ((adj N).map (Int.castRingHom ℝ)) := by
  rw [sparseHorner_eq] at hz
  apply certify _ s cs rows L hz
  have eq : minor N s rows = (walks (adj N) s cs.length).submatrix rows id := by
    ext i j
    simp only [minor, of_apply, walk_eq, submatrix_apply, walks, id_eq]
  rwa [← eq]


/-- A finite adjacency table equipped with a checked signing certificate. -/
structure Representative where
  n : ℕ
  N : Fin n → Finset (Fin n)
  certified : Certified ((adj N).map (Int.castRingHom ℝ))

/-- The remaining coverage obligation talks only about the original graph,
its block count, and matching neighbour tables up to a vertex permutation. -/
def Covers (rs : List Representative) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree → 3 ≤ n →
    n + 1 < 2 * (blocks (G.adjMatrix ℝ)).card →
    ∃ r ∈ rs, ∃ e : Fin r.n ≃ Fin n, ∀ i j, G.Adj (e i) (e j) ↔ j ∈ r.N i

theorem census_of_covers {rs : List Representative} (h : Covers rs) : Census := by
  intro n G inst ht hn A hb
  change Certified (G.adjMatrix ℝ)
  obtain ⟨r, _, e, he⟩ := h G ht hn hb
  have eq : G.adjMatrix ℝ =
      Matrix.reindex e e ((adj r.N).map (Int.castRingHom ℝ)) := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp [SimpleGraph.adjMatrix_apply, he, reindex_apply, adj, apply_ite]
  rw [eq]
  exact r.certified.reindex e

end TreeSwitchZero.CensusCheck
