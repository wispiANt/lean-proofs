module
public import AsymmetricCovering.LiuDensity

/-! Index the projective line by an optional slope and combine the finite estimates. -/
@[expose] public section
namespace AsymmetricCovering.Liu
open Finset Module
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

def beam : Option K → K →ₗ[K] K × K
  | none => LinearMap.prod 0 LinearMap.id
  | some t => LinearMap.prod LinearMap.id (LinearMap.id.smulRight t)

def line (j : Option K) := LinearMap.range (beam j)

theorem line_rank (j : Option K) : finrank K (line j) = 1 := by
  have h : Function.Injective (beam j) := by
    intro x y h
    cases j
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  exact (LinearMap.finrank_range_of_inj h).trans (finrank_self K)

theorem line_injective : Function.Injective (line (K := K)) := by
  intro i j h
  have ht : beam i 1 ∈ line j := by rw [← h]; exact ⟨1,rfl⟩
  obtain ⟨x,hx⟩ := ht
  cases i <;> cases j
  · rfl
  · have h1 : x = 0 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    rw [h1,map_zero] at h2
    exact False.elim (zero_ne_one h2)
  · exact False.elim (zero_ne_one (congrArg Prod.fst hx))
  · have h1 : x = 1 := congrArg Prod.fst hx
    rw [h1] at hx
    exact congrArg some (by simpa [beam] using (congrArg Prod.snd hx).symm)

theorem line_cover (a : K × K) : ∃ j, a ∈ line j := by
  rcases a with ⟨x,y⟩
  by_cases h : x = 0
  · subst x
    exact ⟨none,y,rfl⟩
  · refine ⟨some (y/x),x,?_⟩
    exact Prod.ext rfl (show x * (y/x) = y by rw [mul_comm,div_mul_cancel₀ y h])

variable {I H W : Type} [Fintype I] [AddCommGroup H] [Fintype H] [Fintype K]
    [AddCommGroup W] [Module K W] [Fintype W] [Module.Finite K W]

theorem syndrome_bound (S : H → Option K → Finset I)
    (a : I → H) (ha : ∀ y j, ∑ i : S y j, a i = y)
    (hd : ∀ z j k i, i ∈ S z j → i ∈ S z k → j = k)
    {R : ℕ} (hr : 0 < R) (hc : ∀ y j, (S y j).card = R)
    (hw : finrank K W = (R - 1) * (Fintype.card H * 2) + 1) :
    ∃ v : I × (H → K × K) → H × (H → K × K) × W,
      (univ.filter (fun g => ¬represented R v g)).card * Fintype.card K * (Fintype.card K - 1) ≤
        Fintype.card (H × (H → K × K) × W) * (Fintype.card K + 1) := by
  have he : finrank K (K × K) = 2 := by rw [finrank_prod,finrank_self]
  obtain ⟨v,B,hb,h⟩ := column_coverage S line a ha he line_rank line_injective hd hr hc hw
  refine ⟨v,?_⟩
  rw [← Fintype.card_option]
  exact missed_count v he line line_rank line_cover B hb h

end
end AsymmetricCovering.Liu
