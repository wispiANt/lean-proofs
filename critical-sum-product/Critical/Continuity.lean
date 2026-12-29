module
public import Critical.FaceCone
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

theorem Approach.cube (h : Approach t p a X) (z : Tendsto X atTop (𝓝 P)) : P ∈ Set.Icc 0 1 :=
  isClosed_Icc.mem_of_tendsto z (Eventually.of_forall fun n => (h.adm n).cube)

theorem supported_profile (h : Support e p) (u : Approach t p a X) (z : Tendsto X atTop (𝓝 P)) :
    Admissible (p ∘ e) t (restrict e P) := by
  apply actual_closure h.rows t
  apply dense_relaxed (n := r) h.rows
  have y := u.cube z
  refine ⟨⟨fun k i => y.1 k (e i),fun k i => y.2 k (e i)⟩,?_,?_,fun _ => face_cone h u z⟩
  · intro k
    constructor
    · intro i A B ab
      exact le_of_tendsto_of_tendsto' (cell_lim z (e i) B) (cell_lim z (e i) A)
        (fun j => ((u.adm j).order k).1 _ ab)
    intro i A x b w c d
    exact le_of_tendsto_of_tendsto' (cell_lim z (e i) A) (cell_lim z (e i) _)
      (fun j => ((u.adm j).order k).2 _ A x b w c d)
  intro k
  funext i A
  have l := tendsto_pi_nhds.mp u.lim (e i)
  apply tendsto_nhds_unique (cell_lim z (e i) A)
  apply ((l.mul (cell_lim z (e i) (liftSet A))).add
    ((tendsto_const_nhds.sub l).mul (cell_lim z (e i) (withLast A)))).congr'
  exact Eventually.of_forall fun j => (congrFun (congrFun ((u.adm j).law k) (e i)) A).symm

theorem limit_profile (h : Support e p) (u : Approach t p a X) (z : Tendsto X atTop (𝓝 P)) :
    Admissible (p ∘ e) t (restrict e P) ∧ root (restrict e P) = M (p ∘ e) t ∧
    root P = M (p ∘ e) t ∧ ∀ i ∈ outside e, P 0 i ∅ = 1 := by
  have b := supported_profile h u z
  have l : M (p ∘ e) t ≤ root P := lower_limit h u.valid u.lim
    ((((root_cont r).tendsto _).comp z).congr' (Eventually.of_forall fun n => u.opt n))
  let f := fun i => P 0 i ∅
  have v (i) : f i ∈ Set.Icc (0:ℝ) 1 := ⟨(u.cube z).1 _ _ _,(u.cube z).2 _ _ _⟩
  have m : root P = root (restrict e P)*(∏ i ∈ outside e, f i) := split_prod e f
  have y : 0 ≤ root (restrict e P) := prod_nonneg fun i _ => (v (e i)).1
  have w : root P ≤ root (restrict e P) := m.le.trans
    (mul_le_of_le_one_right y (prod_le_one₀ (fun i _ => (v i).1) (fun i _ => (v i).2)))
  have q := b.le_M h.rows
  refine ⟨b,le_antisymm q (l.trans w),le_antisymm (w.trans q) l,fun i hi => ?_⟩
  have d : (∏ j ∈ outside e, f j) ≤ f i := by
    rw [← mul_prod_erase _ _ hi]
    exact mul_le_of_le_one_right (v i).1 (prod_le_one₀ (fun j _ => (v j).1) (fun j _ => (v j).2))
  apply le_antisymm (v i).2
  apply le_of_mul_le_mul_left _ ((G_pos _).trans_le ((G_le_M h.rows t).trans (l.trans w)))
  rw [mul_one]
  exact (q.trans (l.trans m.le)).trans (mul_le_mul_of_nonneg_left d y)

theorem Approach.converges (u : Approach t p a X) {f : Data r → ℝ} (c : Continuous f) {v : ℝ}
    (b : ∀ {a X P}, Approach t p a X → Tendsto X atTop (𝓝 P) → f P = v) :
    Tendsto (fun n => f (X n)) atTop (𝓝 v) := by
  apply tendsto_of_subseq_tendsto
  intro g m
  obtain ⟨Q,_,j,d,z⟩ := (isCompact_Icc (a := (0:Data r)) (b := 1)).tendsto_subseq
    (x := X ∘ g) (fun n => (u.adm _).cube)
  have w : Approach t p (a ∘ g ∘ j) (X ∘ g ∘ j) :=
    ⟨fun _ => u.valid _,u.lim.comp (m.comp d.tendsto_atTop),fun _ => u.adm _,fun _ => u.opt _⟩
  exact ⟨j,(b w z) ▸ (c.tendsto Q).comp z⟩

theorem continuity (h : Support e p) (ha : ∀ n, Parameters (a n)) (l : Tendsto a atTop (𝓝 p))
    (t : ℕ) : Tendsto (fun n => M (a n) t) atTop (𝓝 (M (p ∘ e) t)) := by
  choose Y b w _ using fun n => compact_max (ha n) t
  have u : Approach t p a Y := ⟨ha,l,b,w⟩
  exact (u.converges (root_cont r) (fun v z => (limit_profile h v z).2.2.1)).congr'
    (Eventually.of_forall w)

theorem outside_limit (h : Support e p) (u : Approach t p a X) {i} (hi : i ∈ outside e) :
    Tendsto (fun n => X n 0 i ∅) atTop (𝓝 1) :=
  u.converges (f := fun Q => Q 0 i ∅) (by fun_prop) fun v z => (limit_profile h v z).2.2.2 i hi
end Critical.Face
