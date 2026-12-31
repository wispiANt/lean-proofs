module

public import Lifting
public import SparseSpec

@[expose] public section

/-! Realizing a network with separated endpoints and equal costs as an
oriented graph. Only the original marks are needed to transfer the gap. -/
namespace YK3.Net
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ} (G : Net k)

structure Flat : Prop where
  inj : ∀ e f, G.src e = G.src f → G.dst e = G.dst f → e = f
  asymm : ∀ e f, G.src e = G.dst f → G.dst e ≠ G.src f
  equal : ∃ a : ℝ, 0 < a ∧ ∀ e, G.w e = a

def num := Fintype.equivFin G.V

def code (e : G.E) := (G.num (G.src e), G.num (G.dst e))

def graph : Digraph (Fin (Fintype.card G.V)) where
  Adj a b := ∃ e, G.code e = (a,b)

variable {G}

lemma Flat.code_inj (h : G.Flat) : Function.Injective G.code := by
  intro e f he
  obtain ⟨hs,hd⟩ := Prod.mk.inj he
  exact h.inj e f (G.num.injective hs) (G.num.injective hd)

lemma Flat.oriented (h : G.Flat) : Oriented G.graph := by
  constructor
  · rintro i ⟨e,he⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    exact G.loopless e (G.num.injective (ha.trans hb.symm))
  · rintro i j ⟨e,he⟩ ⟨f,hf⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    obtain ⟨hc,hd⟩ := Prod.mk.inj hf
    exact h.asymm e f (G.num.injective (ha.trans hd.symm)) (G.num.injective (hb.trans hc.symm))

lemma cycle_code (z : Fin k → G.E) (hz : G.mark z) (i : Fin k) :
    G.code (z i) = edge (G.num ∘ G.src ∘ z) i :=
  Prod.ext rfl (congrArg G.num (G.follows z hz i))

lemma cycle_graph (z : Fin k → G.E) (hz : G.mark z) :
    IsDirCycle G.graph (G.num ∘ G.src ∘ z) :=
  ⟨G.num.injective.comp (G.simple z hz),fun i => ⟨z i,cycle_code z hz i⟩⟩

/-- Pull a hitting set back through the injective edge code, then cancel the
common positive cost. A hitting set can contain pairs outside the graph. -/
theorem Flat.pay (h : G.Flat) {C : ℝ} (gap : G.Expensive C)
    (label : Fin (Fintype.card G.V) × Fin (Fintype.card G.V) → ℝ)
    (lab : ∀ e, label (G.code e) = G.x e)
    (zero : ∀ a b, ¬ G.graph.Adj a b → label (a,b) = 0)
    (U : Finset (Fin (Fintype.card G.V) × Fin (Fintype.card G.V)))
    (cover : ∀ z, G.mark z → ∃ i, G.code (z i) ∈ U) :
    C * (∑ p, label p) < U.card := by
  let W := univ.filter fun e => G.code e ∈ U
  have hcard : W.card ≤ U.card := by
    apply card_le_card_of_injOn G.code
    · exact fun _ he => (mem_filter.mp he).2
    exact h.code_inj.injOn
  have charge : ∑ p, label p = ∑ e, G.x e := by
    have hs : ∑ p ∈ univ.image G.code, label p = ∑ p, label p := by
      apply sum_subset (subset_univ _)
      rintro ⟨i,j⟩ _ hn
      apply zero
      rintro ⟨e,he⟩
      exact hn (mem_image.mpr ⟨e,mem_univ _,he⟩)
    rw [← hs,sum_image h.code_inj.injOn]
    exact sum_congr rfl fun e _ => lab e
  have hg : C * (∑ e, G.w e * G.x e) < ∑ e ∈ W, G.w e := by
    apply gap
    intro z hz
    obtain ⟨i,hi⟩ := cover z hz
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨a,ha,hw⟩ := h.equal
  simp only [hw,← mul_sum,sum_const,nsmul_eq_mul] at hg
  rw [charge]
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr hcard)
  apply lt_of_mul_lt_mul_right _ ha.le
  rwa [mul_assoc,mul_comm (∑ e, G.x e)]

/-- Use the separated graph as its own first stage. Its high simple cycles
include every coded mark, even when the network marked only some cycles. -/
theorem Flat.initial (h : G.Flat) {C : ℝ} (gap : G.Expensive C) :
    ∃ B : Base k, ∃ S : B.Stage, S.expensive C := by
  let x (p : Fin (Fintype.card G.V) × Fin (Fintype.card G.V)) :=
    if hp : ∃ e, G.code e = p then G.x hp.choose else 0
  have hx (e : G.E) : x (G.code e) = G.x e := by
    have hp : ∃ f, G.code f = G.code e := ⟨e,rfl⟩
    exact (dite_eq_left hp).trans (congrArg G.x (h.code_inj hp.choose_spec))
  let B : Base k := {
    size := Fintype.card G.V
    graph := G.graph
    oriented := h.oriented
    label := x
    nonneg := by
      intro p
      unfold x
      split
      · exact G.hx _
      · exact le_rfl }
  let S : B.Stage := {
    size := Fintype.card G.V
    pos := Fintype.card_pos
    graph := G.graph
    oriented := h.oriented
    proj := id
    map := fun _ _ he => he }
  refine ⟨B,S,?_⟩
  intro U cover
  apply h.pay gap S.label _ _ U
  · intro z hz
    let y := G.num ∘ G.src ∘ z
    have high : 1 ≤ ∑ i, x (edge y i) := by
      have he (i) : x (edge y i) = G.x (z i) := by
        rw [← cycle_code z hz i]
        exact hx _
      simp_rw [he]
      exact G.high z hz
    have cyc := cycle_graph z hz
    obtain ⟨i,hi⟩ := cover y cyc ⟨cyc,high⟩
    exact ⟨i,by rw [cycle_code z hz]; exact hi⟩
  · intro e
    have ha : S.graph.Adj (G.code e).1 (G.code e).2 := ⟨e,rfl⟩
    rw [Base.Stage.label,ite_eq_left ha]
    exact hx e
  · intro a b hab
    rw [Base.Stage.label,ite_eq_right hab]

end
end YK3.Net
