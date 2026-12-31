module
public import OneSymbol.Moments

@[expose] public noncomputable section
namespace OneSymbol
open Finset
variable {n k : ℕ} {K : Type} [Field K] {F : Finset (Fin n → Fin k)}

/-- Coefficient description of the homogeneous ideal. Different degrees
may use different linear combinations of the input words. -/
def layers (F : Finset (Fin n → Fin k)) (v : Tests n k K) :
    Submodule K (Coeff K n) where
  carrier := {f | ∀ d : ℕ, ∃ w : F → K, Low d w ∧
    ∀ V : Finset (Fin n), V.card = d → f Vᶜ = moment w V v}
  zero_mem' := fun _ => ⟨0, fun _ _ _ => by simp [moment], fun _ _ => by simp [moment]⟩
  add_mem' := by
    intro f g hf hg d
    obtain ⟨x,hx,ex⟩ := hf d
    obtain ⟨y,hy,ey⟩ := hg d
    have add (V) (u) : moment (x+y) V u = moment x V u + moment y V u := by
      simp [moment, mul_add, sum_add_distrib]
    exact ⟨x+y, fun V h u => by rw [add, hx V h, hy V h, add_zero],
      fun V h => by rw [Pi.add_apply, ex V h, ey V h, add]⟩
  smul_mem' := by
    intro c f hf d
    obtain ⟨x,hx,ex⟩ := hf d
    have sm (V) (u) : moment (c • x) V u = c * moment x V u := by
      simp [moment, mul_sum, mul_left_comm]
    exact ⟨c • x, fun V h u => by rw [sm, hx V h, mul_zero],
      fun V h => by rw [Pi.smul_apply, smul_eq_mul, ex V h, sm]⟩

variable {v : Tests n k K} {f : Coeff K n}

theorem shift_one (hf : f ∈ layers F v) (i : Fin n) :
    shift {i} f ∈ layers F v := by
  intro d
  obtain ⟨w,hw,e⟩ := hf (d+1)
  refine ⟨reweight w i (v i), hw.reweight i (v i), ?_⟩
  intro V hV
  by_cases hi : i ∈ V
  · rw [reweight_zero hw V i _ _ (by rw [insert_eq_of_mem hi, hV]; omega)]
    simp [shift,hi]
  · have h : Vᶜ \ {i} = (insert i V)ᶜ := by
      ext j
      simp [and_comm]
    rw [← moment_insert w V v hi]
    unfold shift
    rw [ite_eq_left (by simpa using hi : ({i} : Finset (Fin n)) ⊆ Vᶜ), h]
    exact e _ (by rw [card_insert_of_notMem hi,hV])

theorem shift_closed (hf : f ∈ layers F v) (A : Finset (Fin n)) :
    shift A f ∈ layers F v := by
  induction A using Finset.induction_on with
  | empty =>
    have h : shift ∅ f = f := by ext; simp [shift]
    rwa [h]
  | @insert i A hi ih =>
    have e : shift (insert i A) f = shift {i} (shift A f) := by
      funext S
      have sub : A ⊆ S \ {i} ↔ A ⊆ S := by
        refine ⟨fun h => h.trans sdiff_subset, fun h j hj => mem_sdiff.mpr ⟨h hj, ?_⟩⟩
        simpa using (show j ≠ i from fun he => hi (he ▸ hj))
      have he : (S \ {i}) \ A = S \ insert i A := by
        ext j
        simp [and_assoc]
      by_cases hs : i ∈ S <;> simp [shift, hs, sub, he, insert_subset_iff]
    rw [e]
    exact shift_one ih i

def piece (d : ℕ) (f : Coeff K n) : Coeff K n :=
  fun S => if Sᶜ.card = d then f S else 0

theorem piece_mem (hf : f ∈ layers F v) (d : ℕ) : piece d f ∈ layers F v := by
  intro e
  by_cases h : e = d
  · obtain ⟨w,hw,he⟩ := hf e
    exact ⟨w,hw,fun V hv => by simp [piece,hv,h,he V hv]⟩
  · exact ⟨0, fun _ _ _ => by simp [moment], fun V hv => by simp [piece,hv,h,moment]⟩

end OneSymbol
