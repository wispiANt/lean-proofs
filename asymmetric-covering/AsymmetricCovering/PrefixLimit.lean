module
public import AsymmetricCovering.PrefixModulus
public import AsymmetricCovering.Padding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quantitative reduction to directed compression and approximate outer codes. -/
@[expose] public section
namespace AsymmetricCovering.Prefix
open Finset Filter Topology
open scoped Classical
noncomputable section

def Outer (R m : ℕ) (b miss : ℝ) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (A : Finset (Finset D)),
    Fintype.card D = m ∧ norm A R ≤ b ∧ error A R ≤ miss

def OuterSequence (R : ℕ) : Prop :=
  ∃ (b miss : ℕ → ℝ) (m : ℕ → ℕ), Tendsto b atTop (𝓝 (R.factorial : ℝ)) ∧
    Tendsto miss atTop (𝓝 0) ∧ ∀ i, 0 < m i ∧ Outer R (m i) (b i) (miss i)

theorem outer_family {m R t : ℕ} {b miss η : ℝ} (h : Outer R m b miss)
    (hm : 0 < m) (ht : 0 < t) (hη : 0 < η) (hu : η < 1/4) (hf : Labeling t η) :
    PrefixFamily (m*t) R (2^R*b/(((m*t:ℕ):ℝ)^R*(1-3*η)^R)) (slack m miss η t) := by
  obtain ⟨D,_,_,A,rfl,hb,he⟩ := h
  obtain ⟨I,_,_,C,B,hcov,hC,hB⟩ := family A R hm ht hη hu hf
  refine ⟨I,inferInstance,inferInstance,C,B,hcov,hC.trans ?_,hB.trans ?_⟩
  · have hh : 0 < 1-3*η := by linarith
    gcongr
  · unfold slack
    gcongr

theorem limit_of_compression {R : ℕ} (hf : Labeling.Compression) (ho : OuterSequence R) :
    Tendsto (fun n : ℕ => (n : ℝ)^R * D n R / 2^n) atTop
      (𝓝 ((2 : ℝ)^R * R.factorial)) := by
  obtain ⟨b,miss,m,hb,hm,h⟩ := ho
  refine limit_with_slack R b miss m hb hm ?_ (fun i => (h i).1) ?_
  · intro i
    obtain ⟨D,_,_,A,_,_,hA⟩ := (h i).2
    exact le_trans (by unfold error; positivity) hA
  · intro i η he hu
    filter_upwards [Labeling.all_lengths hf η he hu,eventually_gt_atTop (0:ℕ)] with t ht hp
    exact outer_family (h i).2 (h i).1 hp he hu ht

theorem one_outer : OuterSequence 1 := by
  refine ⟨fun _ => 1,fun _ => 0,fun _ => 2,?_,tendsto_const_nhds,
    fun _ => ⟨by norm_num,?_⟩⟩
  · simp only [Nat.factorial_one,Nat.cast_one]
    exact tendsto_const_nhds
  obtain ⟨A,hc,hm⟩ := Liu.outer_one (G := ZMod 2) (by decide)
  refine ⟨ZMod 2,inferInstance,inferInstance,A,?_,?_,?_⟩
  · rw [ZMod.card]
  · unfold norm
    rw [ZMod.card] at hc ⊢
    have hh : A.card = 2 := by omega
    norm_num [hh]
  · unfold error
    simp [hm]

theorem one_limit (hf : Labeling.Compression) :
    Tendsto (fun n : ℕ => (n:ℝ) * D n 1 / 2^n) atTop (𝓝 (2:ℝ)) := by
  simpa using limit_of_compression hf one_outer

def OuterApprox (R : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (A : Finset (Finset D)), 0 < Fintype.card D ∧
      |norm A R - (R.factorial:ℝ)| ≤ ε ∧ error A R ≤ ε

theorem sequence_of_approx {R : ℕ} (ha : OuterApprox R) : OuterSequence R := by
  let e := fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (n : ℕ) : ∃ m, 0 < m ∧ Outer R m (R.factorial + e n) (e n) := by
    obtain ⟨D,_,_,A,hp,hn,hm⟩ := ha (e n) (by unfold e; positivity)
    exact ⟨_,hp,D,inferInstance,inferInstance,A,rfl,by linarith [(abs_le.mp hn).2],hm⟩
  choose m hm using h
  refine ⟨fun i => R.factorial + e i,e,m,?_,he,hm⟩
  simpa using he.const_add (R.factorial:ℝ)

theorem target_of_compression (hf : Labeling.Compression) (ho : ∀ R : ℕ, 2 ≤ R → OuterApprox R) :
    Target := by
  intro R hr
  apply limit_of_compression hf
  by_cases h : R = 1
  · exact h.symm ▸ one_outer
  exact sequence_of_approx (ho R (by omega))

end
end AsymmetricCovering.Prefix
