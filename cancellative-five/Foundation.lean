module

public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace CancellativeFive

def Valid {n : ℕ} (H : Finset (Finset (Fin n))) : Prop :=
  (∀ E ∈ H, E.card = 5) ∧
  ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, A ∪ B = A ∪ C → B = C

noncomputable def ex₅ (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (Valid (n := n))).sup Finset.card

def P (n : ℕ) : ℕ := ∏ j ∈ Finset.range 5, ((n + j) / 5)

theorem attained (n : ℕ) : ∃ H : Finset (Finset (Fin n)), Valid H ∧ ex₅ n = H.card := by
  classical
  let S := Finset.univ.filter (Valid (n := n))
  have h : (∅ : Finset (Finset (Fin n))) ∈ S := by simp [S, Valid]
  obtain ⟨H,hH,e⟩ := Finset.exists_mem_eq_sup S ⟨_,h⟩ Finset.card
  exact ⟨H,(Finset.mem_filter.mp hH).2,e⟩

theorem upper {n : ℕ} {H : Finset (Finset (Fin n))} (h : Valid H) : H.card ≤ ex₅ n := by
  classical
  unfold ex₅
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem balanced (n : ℕ) : P n ≤ ex₅ n := by
  classical
  let V := fun i : Fin 5 => Fin ((n+i.val)/5)
  have size : Fintype.card (Sigma V) ≤ Fintype.card (Fin n) := by
    simp [V, Fintype.card_sigma, Fin.sum_univ_succ]
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le size
  let edge := fun f : (i : Fin 5) → V i => Finset.univ.image fun i => g ⟨i,f i⟩
  have mem (f : (i : Fin 5) → V i) (i : Fin 5) (v : V i) :
      g ⟨i,v⟩ ∈ edge f ↔ f i = v := by
    constructor
    · intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,he⟩ := Sigma.mk.inj (g.injective hj)
      exact eq_of_heq he
    · rintro rfl
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have inj : Function.Injective edge := by
    intro f h he
    funext i
    apply (mem f i (h i)).mp
    rw [he,mem]
  have good : Valid (Finset.univ.image edge) := by
    constructor
    · intro E h
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
      unfold edge
      rw [Finset.card_image_of_injective]
      · simp
      · exact fun _ _ h => (Sigma.mk.inj (g.injective h)).1
    · intro A ha B hb C hc e
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hc
      apply congrArg edge
      funext i
      have step (w : V i) := Finset.ext_iff.mp e (g ⟨i,w⟩)
      simp only [Finset.mem_union,mem] at step
      rcases (step (u i)).mp (.inr rfl) with h|h
      · rcases (step (v i)).mpr (.inr rfl) with k|k
        · exact h.symm.trans k
        · exact k
      · exact h.symm
  have h := upper good
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_pi] at h
  simpa [V, P, ← Fin.prod_univ_eq_prod_range (fun i => (n+i)/5) 5] using h

theorem belowFive {n : ℕ} (hn : n < 5) : ex₅ n = 0 ∧ P n = 0 := by
  obtain ⟨H,h,e⟩ := attained n
  have hem : H = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro E hE
    have hcard := Finset.card_le_univ E
    rw [Fintype.card_fin, h.1 E hE] at hcard
    omega
  have hle := balanced n
  rw [hem, Finset.card_empty] at e
  omega

theorem five : ex₅ 5 = P 5 := by
  refine le_antisymm ?_ (balanced 5)
  obtain ⟨H,h,e⟩ := attained 5
  rw [e, show P 5 = 1 by decide]
  have full (A) (ha : A ∈ H) : A = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h.1 A ha])
  exact Finset.card_le_one.mpr fun a ha b hb => (full a ha).trans (full b hb).symm

theorem six : ex₅ 6 = P 6 := by
  refine le_antisymm ?_ (balanced 6)
  obtain ⟨H,h,e⟩ := attained 6
  rw [e, show P 6 = 2 by decide]
  by_contra! ht
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp ht
  have full (x) (hx : x ∈ H) (hne : a ≠ x) : a ∪ x = Finset.univ := by
    have hs : a ⊂ a ∪ x := by
      refine ⟨Finset.subset_union_left, fun sub => hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans sub)
        (by rw [h.1 a ha,h.1 x hx])).symm
    have hlt := Finset.card_lt_card hs
    rw [h.1 a ha] at hlt
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  exact hbc (h.2 a ha b hb c hc ((full b hb hab).trans (full c hc hac).symm))

end CancellativeFive
