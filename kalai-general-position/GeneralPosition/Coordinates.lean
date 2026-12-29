module

public import GeneralPosition.Circuit

@[expose] public section

open Finset
namespace Cascade
noncomputable section
variable {d : ℕ} {x : Point d} {S : Finset (Point d)}

abbrev HomPoint (d : ℕ) := Point d × ℝ

def liftPoint (x : Point d) : HomPoint d := (x,1)

theorem Support.weights (h : Support x ↑S) :
    ∃ w : Point d → ℝ, (∀ i ∈ S, 0 < w i) ∧ ∑ i ∈ S, w i • liftPoint i = liftPoint x := by
  classical
  obtain ⟨I,inst,p,w,hr,hi,hp,ho,hx⟩ := h
  let a := Function.extend p w (fun _ => 0)
  have he (i) : a (p i) = w i := hi.injective.extend_apply _ _ _
  have hs : univ.image p = S := by ext x; simpa using Set.ext_iff.mp hr x
  refine ⟨a,?_,?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := (show i ∈ Set.range p by rw [hr]; exact hi)
    rw [he]; exact hp j
  rw [← hs,sum_image hi.injective.injOn]
  apply Prod.ext
  · simpa [liftPoint,Prod.fst_sum,he] using hx
  simpa [liftPoint,Prod.snd_sum,he] using ho

theorem support_of_weights {X : Finset (Point d)} (hg : GeneralPosition X)
    (hs : S ⊆ X) (hc : S.card ≤ d+1) {w : Point d → ℝ}
    (hp : ∀ i ∈ S, 0 < w i) (he : ∑ i ∈ S, w i • liftPoint i = liftPoint x) :
    Support x ↑S := by
  refine ⟨↥S,inferInstance,Subtype.val,fun i => w i.val,by ext; simp,
    hg S hs hc,fun i => hp _ i.property,?_,?_⟩
  · rw [sum_coe_sort S w]
    simpa [Prod.snd_sum,liftPoint] using congrArg Prod.snd he
  rw [sum_coe_sort S (fun i => w i • i)]
  simpa [Prod.fst_sum,liftPoint] using congrArg Prod.fst he

structure Chart (x : Point d) (S : Finset (Point d)) where
  w : Point d → ℝ
  pos : ∀ i ∈ S, 0 < w i
  rep : ∑ i ∈ S, w i • liftPoint i = liftPoint x
  coord : Point d → HomPoint d →ₗ[ℝ] ℝ
  at_vertex : ∀ i ∈ S, ∀ j ∈ S, coord i (w j • liftPoint j) = if i = j then 1 else 0

theorem Support.chart {X : Finset (Point d)} (h : Support x ↑S)
    (hg : GeneralPosition X) (hs : S ⊆ X) : Nonempty (Chart x S) := by
  classical
  obtain ⟨w,hp,he⟩ := h.weights
  have hc : S.card ≤ d+1 := by
    have hn := h.size
    rw [Set.ncard_coe_finset] at hn
    have hl := (vectorSpan ℝ (S : Set (Point d))).finrank_le
    rw [show Module.finrank ℝ (Point d) = d by simp [Point]] at hl
    omega
  let M : (↥S → ℝ) →ₗ[ℝ] HomPoint d :=
    { toFun := fun a => ∑ i : ↥S, a i • (w i.val • liftPoint i.val)
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have hinj : M.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    change ∑ i : ↥S, a i • (w i.val • liftPoint i.val) = 0 at ha
    have hz := affineIndependent_iff.mp (hg S hs hc) univ (fun i => a i * w i.val)
      (by simpa [liftPoint,Prod.snd_sum] using congrArg Prod.snd ha)
      (by simpa [liftPoint,Prod.fst_sum,mul_smul] using congrArg Prod.fst ha)
    exact funext fun i => (mul_eq_zero.mp (hz i (mem_univ _))).resolve_right
      (hp _ i.property).ne'
  obtain ⟨L,hL⟩ := M.exists_leftInverse_of_injective hinj
  refine ⟨w,hp,he,fun i => if hi : i ∈ S then (LinearMap.proj ⟨i,hi⟩).comp L else 0,?_⟩
  intro i hi j hj
  have hz : L (M (Pi.single (⟨j,hj⟩ : ↥S) 1)) = Pi.single ⟨j,hj⟩ 1 :=
    LinearMap.congr_fun hL _
  have hm : M (Pi.single (⟨j,hj⟩ : ↥S) 1) = w j • liftPoint j := by
    simp [M,Pi.single_apply,ite_smul]
  rw [hm] at hz
  rw [dite_eq_left hi]
  change L (w j • liftPoint j) ⟨i,hi⟩ = _
  rw [hz]
  simp [Pi.single_apply]

namespace Chart
variable (C : Chart x S)

def rebuild : HomPoint d →ₗ[ℝ] HomPoint d :=
  { toFun := fun z => ∑ i ∈ S, C.coord i z • (C.w i • liftPoint i)
    map_add' := by intros; simp [add_smul,sum_add_distrib]
    map_smul' := by intros; simp [smul_sum,mul_smul] }

theorem at_center (i : Point d) (hi : i ∈ S) : C.coord i (liftPoint x) = 1 := by
  rw [← C.rep,map_sum]
  simpa [hi] using sum_congr (s₁ := S) (s₂ := S) rfl (C.at_vertex i hi)

theorem rebuild_center : C.rebuild (liftPoint x) = liftPoint x := by
  refine Eq.trans (sum_congr rfl ?_) C.rep
  intro i hi
  rw [C.at_center i hi,one_smul]

theorem rebuild_point (j : Point d) (hj : j ∈ S) : C.rebuild (liftPoint j) = liftPoint j := by
  have he : C.rebuild (C.w j • liftPoint j) = C.w j • liftPoint j := by
    change ∑ i ∈ S, C.coord i _ • _ = _
    rw [sum_eq_single_of_mem j hj]
    · rw [C.at_vertex j hj j hj,ite_eq_left rfl,one_smul]
    intro i hi hne
    rw [C.at_vertex i hi j hj,ite_eq_right hne,zero_smul]
  rw [map_smul] at he
  exact smul_right_injective _ (C.pos j hj).ne' he

theorem rebuild_direction {z : Point d} (hz : z ∈ vectorSpan ℝ (S : Set (Point d))) :
    C.rebuild (z,0) = (z,0) := by
  let L := LinearMap.inl ℝ (Point d) ℝ
  let W := LinearMap.ker ((C.rebuild.comp L) - L)
  have hs : vectorSpan ℝ (S : Set (Point d)) ≤ W := by
    unfold vectorSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change C.rebuild (a-b,0) - (a-b,0) = 0
    rw [show (a-b,(0:ℝ)) = liftPoint a - liftPoint b by simp [liftPoint],
      map_sub,C.rebuild_point a ha,C.rebuild_point b hb,sub_self]
  exact sub_eq_zero.mp (show C.rebuild (z,0) - (z,0) = 0 from hs hz)

theorem rebuild_relation {A : Finset (Point d)} {u : Point d → ℝ}
    (hu : ∑ y ∈ A, u y • (vectorSpan ℝ (S : Set (Point d))).mkQ (y-x) = 0) :
    C.rebuild (∑ y ∈ A, u y • liftPoint y) = ∑ y ∈ A, u y • liftPoint y := by
  let z := ∑ y ∈ A, u y • (y-x)
  have hz : z ∈ vectorSpan ℝ (S : Set (Point d)) := by
    rw [← Submodule.ker_mkQ (vectorSpan ℝ (S : Set (Point d))),LinearMap.mem_ker]
    simpa [z,map_sum] using hu
  have he : ∑ y ∈ A, u y • liftPoint y = (z,(0:ℝ)) + (∑ y ∈ A, u y) • liftPoint x := by
    ext <;> simp [liftPoint,Prod.fst_sum,Prod.snd_sum,z,smul_sub,sum_sub_distrib,← sum_smul]
  rw [he,map_add,map_smul,C.rebuild_direction hz,C.rebuild_center]

end Chart
end
end Cascade
