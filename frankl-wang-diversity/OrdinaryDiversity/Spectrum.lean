module

public import TauCeti.Data.Finset.Powerset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-! The containment filtration on a uniform slice. -/
noncomputable section
open Finset Matrix

abbrev Set.powersetCard (α : Type) (k : ℕ) := {A : Finset α // #A = k}

variable {α : Type} {k : ℕ}

@[simp] theorem Set.powersetCard.card_eq (A : Set.powersetCard α k) : #A.val = k := A.property

theorem Set.powersetCard.card_filter_val [Fintype α] (k : ℕ) (p : Finset α → Prop)
    [DecidablePred p] :
    #{A : Set.powersetCard α k | p A.val} = #((Finset.univ.powersetCard k).filter p) := by
  apply card_bij (fun A _ => A.val)
  · intro A h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,A.property⟩,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro A ha
  obtain ⟨hm,hp⟩ := mem_filter.mp ha
  exact ⟨⟨A,(mem_powersetCard.mp hm).2⟩,mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

theorem Set.powersetCard.fintypeCard [Fintype α] :
    Fintype.card (Set.powersetCard α k) = (Fintype.card α).choose k := by
  simp

namespace Finset
variable [DecidableEq α]

def containsVec (T : Finset α) (k : ℕ) : Set.powersetCard α k → ℝ :=
  fun A => if T ⊆ A.val then 1 else 0

theorem containsVec_apply (T : Finset α) (A : Set.powersetCard α k) :
    T.containsVec k A = if T ⊆ A.val then 1 else 0 := rfl

@[simp] theorem containsVec_empty (k : ℕ) : (∅ : Finset α).containsVec k = 1 := by
  ext; simp [containsVec]

theorem containsVec_mul (T U : Finset α) (k : ℕ) :
    T.containsVec k * U.containsVec k = (T ∪ U).containsVec k := by
  ext; simp only [Pi.mul_apply,containsVec_apply,union_subset_iff]; split_ifs <;> simp_all

end Finset

namespace FranklWang.Slice
abbrev Rank (α : Type) (k : ℕ) := Set.powersetCard α k
abbrev Vec (α : Type) (k : ℕ) := Rank α k → ℝ
variable {α : Type} [DecidableEq α] [Fintype α] {k j : ℕ}

def space (α : Type) [DecidableEq α] (k j : ℕ) : Submodule ℝ (Vec α k) :=
  Submodule.span ℝ (Set.range fun T : Rank α j => T.val.containsVec k)

def Level (j : ℕ) (v : Vec α k) : Prop :=
  v ∈ space α k j ∧ ∀ l < j, ∀ w ∈ space α k l, v ⬝ᵥ w = 0

theorem span_range_containsVec_mono {l : ℕ} (hl : l ≤ j) (hj : j ≤ k) :
    space α k l ≤ space α k j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨T,rfl⟩
  let I := univ.filter (fun U : Rank α j => T.val ⊆ U.val)
  have eq : ∑ U ∈ I, U.val.containsVec k =
      ((k-l).choose (j-l) : ℝ) • T.val.containsVec k := by
    ext A
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,containsVec_apply]
    simp_rw [containsVec_apply]
    rw [sum_boole]
    unfold I
    rw [filter_filter,Set.powersetCard.card_filter_val _ (fun U => T.val ⊆ U ∧ U ⊆ A.val)]
    have h : (univ.powersetCard j).filter (fun U => T.val ⊆ U ∧ U ⊆ A.val) =
        (A.val.powersetCard j).filter (fun U => T.val ⊆ U) := by ext; simp; tauto
    rw [h]
    split
    · next ht => rw [card_filter_powersetCard_subset _ _ _ ht (by rw [T.property]; exact hl),
        T.property,A.property,mul_one]
    next ht =>
      have z : (A.val.powersetCard j).filter (fun U => T.val ⊆ U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro U hu
        obtain ⟨m,s⟩ := mem_filter.mp hu
        exact ht (s.trans (mem_powersetCard.mp m).1)
      simp [z]
  have h : ∑ U ∈ I, U.val.containsVec k ∈ space α k j :=
    Submodule.sum_mem _ fun U _ => Submodule.subset_span ⟨U,rfl⟩
  rw [eq] at h
  have hp : (0:ℝ) < (k-l).choose (j-l) := by exact_mod_cast Nat.choose_pos (by omega)
  simpa [hp.ne'] using (space α k j).smul_mem (((k-l).choose (j-l) : ℝ)⁻¹) h

theorem span_range_containsVec_self_eq_top : space α k k = ⊤ := by
  apply top_unique
  intro v _
  have eq : ∑ A : Rank α k, v A • A.val.containsVec k = v := by
    ext B
    rw [Finset.sum_apply,sum_eq_single B]
    · simp [containsVec_apply]
    · intro A _ h
      have hn : ¬ A.val ⊆ B.val := fun e => h (Subtype.ext (eq_of_subset_of_card_le e
        (by rw [A.property,B.property])))
      simp [containsVec_apply,hn]
    simp
  rw [← eq]
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨A,rfl⟩)

private theorem split_off {ι : Type} [Fintype ι] (U : Submodule ℝ (ι → ℝ)) (v : ι → ℝ) :
    ∃ y ∈ U, ∃ z, v = y + z ∧ ∀ w ∈ U, z ⬝ᵥ w = 0 := by
  let e : EuclideanSpace ℝ ι ≃ₗ[ℝ] (ι → ℝ) := WithLp.linearEquiv 2 ℝ _
  let K := U.comap e.toLinearMap
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) (e.symm v)
  refine ⟨e y,hy,e z,by simpa using congrArg e h,?_⟩
  intro w hw
  have g : e.symm w ∈ K := by
    change e (e.symm w) ∈ U
    simpa
  have eq := (Submodule.mem_orthogonal K z).mp hz (e.symm w) g
  rw [EuclideanSpace.inner_eq_star_dotProduct] at eq
  simpa [e] using eq

theorem decompose_aux (hj : j ≤ k) (v : Vec α k) (hv : v ∈ space α k j) :
    ∃ f : ℕ → Vec α k, (∀ i ≤ j, Level i (f i)) ∧ ∑ i ∈ range (j+1), f i = v := by
  induction j generalizing v with
  | zero =>
    exact ⟨fun _ => v,fun i hi => by
      have : i = 0 := by omega
      subst i
      exact ⟨hv,by simp⟩,by simp⟩
  | succ j ih =>
    obtain ⟨y,hy,z,rfl,hz⟩ := split_off (space α k j) v
    obtain ⟨f,hf,he⟩ := ih (by omega) y hy
    refine ⟨fun i => if i = j+1 then z else f i,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · next e =>
          subst i
          have hy' : y ∈ space α k (j+1) := span_range_containsVec_mono (by omega : j ≤ j+1) hj hy
          refine ⟨by simpa using (space α k (j+1)).sub_mem hv hy',?_⟩
          intro l hl w hw
          exact hz w (span_range_containsVec_mono (by omega : l ≤ j) (by omega : j ≤ k) hw)
      exact hf i (by omega)
    · rw [sum_range_succ,ite_eq_left rfl]
      congr 1
      exact Eq.trans (sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne) he

theorem decompose (v : Vec α k) :
    ∃ f : ℕ → Vec α k, (∀ i ≤ k, Level i (f i)) ∧ ∑ i ∈ range (k+1), f i = v :=
  decompose_aux le_rfl v (by rw [span_range_containsVec_self_eq_top]; trivial)

end FranklWang.Slice
