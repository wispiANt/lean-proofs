module

public import Realize
public import StageNet
public import SparseCounting

@[expose] public section

namespace YK3.Base.Stage
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} {B : Base k} (S : B.Stage) (w : Fin k → Fin B.size) (F : Fiber)

/-- A weighted system with a sparse coordinate and any additional coordinates
for equalizing costs can be recoded directly as a new stage. -/
theorem realize {C : ℝ} (H : Net k) (flat : H.Flat) (gap : H.Expensive C)
    (p : H.V → Fin S.size) (a : H.V → Fin F.t)
    (maps : ∀ e, S.graph.Adj (p (H.src e)) (p (H.dst e)))
    (rest : ∀ e, (∃ i, (S.proj (p (H.src e)), S.proj (p (H.dst e))) = edge w i) →
      F.graph.Adj (a (H.src e)) (a (H.dst e)))
    (lab : ∀ e, B.label (S.proj (p (H.src e)), S.proj (p (H.dst e))) = H.x e)
    (marks : ∀ z, H.mark z → B.marked (fun i => S.proj (p (H.src (z i))))) :
    ∃ L : Lift S w F, L.stage.expensive C := by
  let L : Lift S w F := {
    n := Fintype.card H.V
    pos := Fintype.card_pos
    graph := H.graph
    parent := p ∘ H.num.symm
    index := a ∘ H.num.symm
    maps := by
      rintro u v ⟨e,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa using maps e
    restrict := by
      rintro u v ⟨e,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simpa using rest e }
  refine ⟨L,?_⟩
  intro U cover
  apply flat.pay gap L.stage.label _ _ U
  · intro z hz
    have hm : B.marked (L.stage.proj ∘ (H.num ∘ H.src ∘ z)) := by
      change B.marked (fun i => S.proj (p (H.num.symm (H.num (H.src (z i))))))
      simpa using marks z hz
    obtain ⟨i,hi⟩ := cover _ (Net.cycle_graph z hz) hm
    exact ⟨i,by rw [Net.cycle_code z hz]; exact hi⟩
  · intro e
    have ha : L.stage.graph.Adj (H.code e).1 (H.code e).2 := ⟨e,rfl⟩
    change L.stage.label (H.code e) = _
    unfold label
    rw [ite_eq_left ha]
    change B.label (S.proj (p (H.num.symm (H.num (H.src e)))),
      S.proj (p (H.num.symm (H.num (H.dst e))))) = _
    simpa using lab e
  · intro u v hu
    change L.stage.label (u,v) = 0
    unfold label
    exact ite_eq_right hu

def restricted (e : S.net.E) : Prop := ∃ i, (S.proj e.val.1,S.proj e.val.2) = edge w i

def matrix (e : S.net.E) (z : Fin F.t × Fin F.t) : ℝ :=
  if S.restricted w e then F.density z else 1

lemma matrix_nonneg (e : S.net.E) (z : Fin F.t × Fin F.t) : 0 ≤ S.matrix w F e z := by
  have hp := F.qpos
  unfold matrix Fiber.density
  split_ifs <;> positivity

lemma matrix_cut {ρ : ℝ} (hρ : 0 < ρ) (reg : F.Regular ρ) (e : S.net.E) :
    Cut.Bound (fun z => S.matrix w F e z - 1) ρ := by
  by_cases h : S.restricted w e
  · simpa only [matrix,h,↓reduceIte] using reg.1
  intro P Q
  simp [Cut.rect,matrix,h]
  positivity

lemma matrix_good {ρ : ℝ} (reg : F.Regular ρ)
    (free : ∀ z, B.marked z → ∃ i j, i ≠ j ∧ (∀ b, edge z i ≠ edge w b) ∧
      (∀ b, edge z j ≠ edge w b))
    (z : Fin k → S.net.E) (hz : S.net.mark z) :
    Transfer.Regime.sparse.good (S.matrix w F ∘ z) := by
  have one (i : Fin k)
      (hi : ∀ b, edge (fun a => S.proj (z a).val.1) i ≠ edge w b) :
      ∀ t, S.matrix w F (z i) t = 1 := by
    have hn : ¬ S.restricted w (z i) := by
      rintro ⟨b,hb⟩
      rw [hz.1 i] at hb
      exact hi b hb
    intro t
    exact ite_eq_right hn
  obtain ⟨i,j,hij,hi,hj⟩ := free _ hz.2
  refine ⟨?_,?_,i,j,hij,one i hi,one j hj⟩
  · intro l x
    by_cases h : S.restricted w (z l)
    · simpa [matrix,h] using reg.2.1 x
    simp [matrix,h]
    linarith [Nat.cast_nonneg (α := ℝ) F.t]
  · intro l x
    by_cases h : S.restricted w (z l)
    · simpa [matrix,h] using reg.2.2 x
    simp [matrix,h]
    linarith [Nat.cast_nonneg (α := ℝ) F.t]

end
end YK3.Base.Stage
