module
public import Critical.Witness
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

variable {d N : ℕ} {P : Data r}

def Phase (p : Fin r → ℝ) (t d : ℕ) :=
  ∀ P, Admissible p t P → root P = M p t → Binary P d

theorem phase_value (hp : Parameters p) (a : Phase p t d) : Mn p t d = M p t := by
  obtain ⟨P,h,e,_⟩ := compact_max hp t
  exact (finite_iff hp t d).mpr ⟨P,h,a P h e,e⟩

theorem closed_witness (r t d : ℕ) (ε η : ℝ) :
    IsClosed {P : Data r | Witness t ε η (P d)} := by
  let S := {A : Fin r → PointSet d // d-(univ.biUnion A).card < t}
  have e : {P : Data r | Witness t ε η (P d)} =
      ⋃ A : S, ⋂ i, {P : Data r | P d i (A.val i) ∈ Set.Icc ε (1-η)} := by
    ext P
    simp [Witness,S]
  rw [e]
  exact isClosed_iUnion_of_finite fun A => isClosed_iInter fun i =>
    isClosed_Icc.preimage (show Continuous fun P : Data r => P d i (A.val i) by fun_prop)

theorem not_binary (hp : Parameters p) (he : 0 < ε) (ha : 0 < η)
    (w : Witness t ε η (P d)) : ¬ Binary P d := by
  let i : Fin r := ⟨0,by have := hp.rows; omega⟩
  obtain ⟨A,_,g⟩ := w
  obtain ⟨a,b⟩ := g i
  intro f
  rcases f i (A i) with e|e <;> linarith

theorem phase_gap (hp : Parameters p) (a : Phase p t d) (he : 0 < ε) (ha : 0 < η) :
    ∃ u : ℝ, 0 ≤ u ∧ u < M p t ∧
      ∀ P, Admissible p t P → Witness t ε η (P d) → root P ≤ u := by
  let S := {P | Admissible p t P} ∩ {P | Witness t ε η (P d)}
  have l := (G_pos p).trans_le (G_le_M hp t)
  by_cases b : S.Nonempty
  · obtain ⟨P,⟨h,w⟩,g⟩ := ((admissible_compact p t).inter_right
      (closed_witness r t d ε η)).exists_isMaxOn b (root_cont r).continuousOn
    have v : root P < M p t := (h.le_M hp).lt_of_ne fun e => not_binary hp he ha w (a P h e)
    exact ⟨max 0 (root P),le_max_left _ _,max_lt l v,fun Q q z =>
      (g (show Q ∈ S from ⟨q,z⟩)).trans (le_max_right _ _)⟩
  exact ⟨0,le_rfl,l,fun Q q z => (b ⟨Q,q,z⟩).elim⟩

theorem binary_mono (hp : Parameters p) (h : Admissible p t P) (e : d ≤ k)
    (b : Binary P d) : Binary P k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le e
  intro i A
  let f := fun B : PointSet l => P (d+l) i (glue (front l A) B)
  have a : f (back d A) = P (d+l) i A := by simp [f]
  have v (B) : f B ∈ Set.Icc (0:ℝ) 1 := ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩
  have u : P d i (front l A) = avg (p i) f := h.law.cond l _ _
  have z (B : PointSet l) : 0 < atomMass (1-p i) B := wt_pos (hp.omit i) _ _
  rw [← a]
  rcases b i (front l A) with g|g
  · left
    apply ((v _).1.eq_or_lt.resolve_right ?_).symm
    intro y
    have w : 0 < avg (p i) f := sum_pos' (fun B _ => mul_nonneg (z B).le (v B).1)
      ⟨_,mem_univ _,mul_pos (z _) y⟩
    linarith
  right
  apply (v _).2.eq_or_lt.resolve_right
  intro y
  have w : avg (p i) f < ∑ B : PointSet l, atomMass (1-p i) B :=
    sum_lt_sum (fun B _ => mul_le_of_le_one_right (z B).le (v B).2)
      ⟨_,mem_univ _,mul_lt_of_lt_one_right (z _) y⟩
  have q : ∑ B : PointSet l, atomMass (1-p i) B = 1 := mass_univ _ _
  linarith

theorem uniform_phase (hp : Parameters p) {δ : ℝ} (he : 0 < ε) (ha : 0 < η) (hd : 0 < δ)
    (g : Rounding p ε η δ) (a : ∀ P, Admissible p t P → root P = M p t → ∃ d, Binary P d) :
    ∃ d, t ≤ d ∧ Phase p t d := by
  by_contra v
  unfold Phase at v
  push Not at v
  choose X h e n using fun j => v (j+t) (Nat.le_add_left t j)
  obtain ⟨Q,q,f,m,z⟩ := (admissible_compact p t).tendsto_subseq (x := X) h
  have u : root Q = M p t := tendsto_nhds_unique (((root_cont r).tendsto Q).comp z)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (e (f j)).symm))
  obtain ⟨d,b⟩ := a Q q u
  apply not_binary hp he ha (t := t) _ b
  apply (closed_witness r t d ε η).mem_of_tendsto z
  filter_upwards [m.tendsto_atTop.eventually (eventually_ge_atTop d)] with j hj
  exact maximizer_witness hp hd g (h _) (e _) (fun y => n _ (binary_mono hp (h _) (by omega) y))
end Critical.Cert
