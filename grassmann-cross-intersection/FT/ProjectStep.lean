module

public import FT.Induction
public import FT.Projection

@[expose] public section

/-! Restrict a transversal to the pivot and apply the induction bound there. -/

noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {I : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {a : ℕ} {A : Gr K V a}

theorem CrossIn.project (hc : CrossIn F I A.val) (h : ι → ℕ) :
    Cross (fun i => projected (h i) A (F i)) I := by
  intro g hg
  have hx : ∀ i ∈ I, ∃ B ∈ F i, B.val.comap A.val.subtype = g i := by
    intro i hi
    obtain ⟨T,ht,he⟩ := hg i hi
    rw [← he]
    exact mem_projected.mp ht
  let f : ι → Submodule K V := fun i => if hi : i ∈ I then (hx i hi).choose.val else ⊤
  have hf : ChoiceOn F I f := by
    intro i hi
    exact ⟨_,(hx i hi).choose_spec.1,by simp [f,hi]⟩
  intro he
  apply hc f hf
  rw [top_inf_eq] at he
  refine eq_bot_iff.mpr ?_
  intro x hx'
  let y : A.val := ⟨x,hx'.1⟩
  have hy : y ∈ I.inf g := by
    rw [Submodule.mem_finsetInf]
    intro i hi
    rw [← (hx i hi).choose_spec.2]
    have hxi : x ∈ f i := Finset.inf_le (f := f) hi hx'.2
    simpa [f,hi,y] using hxi
  rw [he,Submodule.mem_bot] at hy
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val hy

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)
variable {S : Finset ι}

lemma project_dens (ih : Bound K S) (A : Gr K V a) (ha : a < n)
    (hk : ∀ i ∈ S, n-a < k i ∧ k i ≤ a) (hm : a ≤ S.card * (n-a))
    (hc : CrossIn F S A.val) :
    (∏ i ∈ S, dens (projected (a + k i - n) A (F i))) ≤
      ∏ i ∈ S, Numeric.density q a (n-k i) := by
  have hr (i : ι) (hi : i ∈ S) :
      0 < a + k i - n ∧ a + k i - n < finrank K A.val := by
    have := hk i hi
    rw [A.property]
    omega
  have hd (i : ι) (hi : i ∈ S) :
      finrank K A.val ≤ S.card * (finrank K A.val - (a + k i - n)) := by
    have := hk i hi
    rw [A.property]
    exact hm.trans (Nat.mul_le_mul_left _ (by omega))
  refine (ih.density hr hd (hc.project (fun i => a + k i - n))).trans_eq ?_
  refine prod_congr rfl fun i hi => ?_
  have := hk i hi
  rw [Numeric.density, A.property, show a - (n - k i) = a + k i - n by omega]

lemma project_avg (ih : Bound K S) (G : Finset (Gr K V a)) (ha : a < n)
    (hk : ∀ i ∈ S, n-a < k i ∧ k i ≤ a) (hm : a ≤ S.card * (n-a))
    (hc : ∀ A ∈ G, CrossIn F S A.val) :
    ∀ A ∈ dualFam G, (∏ i ∈ S, disjAvg (n-a) (ind (dualFam (F i))) A) ≤
      ∏ i ∈ S, Numeric.density q a (n-k i) := by
  rw [dualFam_eq G ha.le]
  intro D hD
  obtain ⟨A,hA,rfl⟩ := mem_map.mp hD
  refine le_trans ?_ (project_dens ih A ha hk hm (hc A hA))
  apply prod_le_prod₀
  · intro i _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro B _
    unfold ind
    split <;> simp
  · intro i hi
    have hi' := hk i hi
    have hb := hi'.2.trans ha.le
    exact projected_bound A (F i) ha.le hb (by omega) (ind (dualFam (F i)))
      (by rw [dualFam_eq _ hb]; exact fun _ => le_rfl)

end FT
