module
public import Critical.Active
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

variable {F : Fin s → Family d} {D : Fin r → Family d} {q : Fin r → ℝ}

def extend (e : Fin s ↪ Fin r) (F : Fin s → Family d) :=
  added e F (fun _ => (active F)ᶜ.powerset)

def poly (e : Fin s ↪ Fin r) (F : Fin s → Family d) (q : Fin r → ℝ) :=
  weight (q ∘ e) F * ∏ j ∈ outside e, (q j)^(active F).card

theorem extension_value (e : Fin s ↪ Fin r) (F : Fin s → Family d) (q : Fin r → ℝ) :
    weight q (extend e F) = poly e F q := by
  unfold weight poly
  rw [split_prod e]
  simp only [extend,added_on]
  congr 1
  exact prod_congr rfl fun j hj => by rw [added_off _ _ hj,free_mass]

theorem extension_valid (h : Support e p) (ht : t ≤ d) (b : Canonical t F) :
    UnionBound (d-t) (extend e F) := by
  let j : Fin s := ⟨0,by have := h.rows.rows; omega⟩
  intro A a
  let B := fun i => A (e i) ∪ (active F)ᶜ
  have f (i) : B i ∈ F i := free_row F i (by simpa [extend] using a (e i)) Subset.rfl
  refine le_trans (card_le_card ?_) ((union_iff ht F).mp b.1 B f)
  intro x hx
  obtain ⟨i,_,g⟩ := mem_biUnion.mp hx
  by_cases w : i ∈ univ.map e
  · obtain ⟨l,_,rfl⟩ := mem_map.mp w
    exact mem_biUnion.mpr ⟨l,mem_univ _,mem_union_left _ g⟩
  have m := a i
  rw [extend,added_off _ _ (show i ∈ outside e from mem_compl.mpr w),mem_powerset] at m
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_union_right _ (m g)⟩

theorem projects (hq : Parameters q) (ht : t ≤ d) (b : Canonical t D)
    (pos : 0 < weight q D) (e : Fin s ↪ Fin r) : Canonical t (D ∘ e) := by
  refine ⟨(union_iff ht _).mpr ?_,fun i => b.2.1 _,fun i => b.2.2 _⟩
  intro A a
  let B := added e A (fun _ => ∅)
  have f (i) : B i ∈ D i := by
    by_cases w : i ∈ univ.map e
    · obtain ⟨l,_,rfl⟩ := mem_map.mp w
      simpa [B] using a l
    have g : (D i).Nonempty := by
      by_contra! m
      have l := pos.trans_le (coord hq D i)
      simp [m,μ] at l
    obtain ⟨Y,y⟩ := g
    rw [show B i = ∅ from added_off _ _ (mem_compl.mpr w)]
    exact b.2.1 i Y y _ (empty_subset _)
  refine le_trans (card_le_card ?_) ((union_iff ht D).mp b.1 B f)
  intro x hx
  obtain ⟨i,_,g⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨e i,mem_univ _,by simpa [B]⟩

theorem forced (h : Support e p) (ht : t ≤ d) (b : Canonical t D)
    (f : (D ∘ e) ∈ Winners (p ∘ e) t d) (pos : 0 < weight (p ∘ e) (D ∘ e))
    (z : ∀ i, ∅ ∈ D i) (i) : D i ⊆ extend e (D ∘ e) i := by
  by_cases w : i ∈ univ.map e
  · obtain ⟨j,_,rfl⟩ := mem_map.mp w
    simp [extend]
  have v : i ∈ outside e := mem_compl.mpr w
  rw [extend,added_off _ _ v]
  intro B hb
  apply mem_powerset.mpr
  intro x hx
  apply mem_compl.mpr
  intro g
  obtain ⟨A,m,y⟩ := active_tight h.rows ht f pos g
  let Y := added e A (fun j => if j=i then B else ∅)
  have l (j) : Y j ∈ D j := by
    by_cases d : j ∈ univ.map e
    · obtain ⟨a,_,rfl⟩ := mem_map.mp d
      simpa [Y] using m a
    rw [show Y j = _ from added_off _ _ (show j ∈ outside e from mem_compl.mpr d)]
    split
    · subst j; exact hb
    exact z _
  apply y.not_ge
  refine le_trans (card_le_card ?_) ((union_iff ht D).mp b.1 Y l)
  intro a ha
  rcases mem_insert.mp ha with rfl|ha
  · exact mem_biUnion.mpr ⟨i,mem_univ _,by unfold Y; rw [added_off _ _ v,ite_eq_left rfl]; exact hx⟩
  obtain ⟨j,_,u⟩ := mem_biUnion.mp ha
  exact mem_biUnion.mpr ⟨e j,mem_univ _,by simpa [Y]⟩
end Critical.Face
