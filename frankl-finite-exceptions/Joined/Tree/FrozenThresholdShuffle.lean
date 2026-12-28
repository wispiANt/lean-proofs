module

public import Joined.Tree.FrozenFramePairing

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- All feasible split tests are preserved by a small shuffle except
for the sum of their two fixed-rank exchange errors. -/
theorem frozen_threshold_shuffle_bound {m N : ℕ} {I : Type*}
    (R : Finset I) (A B : Row m) (C D : Row N)
    (θ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin N))
    (hθ : ∀ x, (x ∈ A ↔ x ∈ B) → θ x = x)
    (hτ : ∀ y, (y ∈ C ↔ y ∈ D) → τ y = y)
    (X : Bool → I → Row m) (Y : Bool → I → Row N)
    (base : Bool → I → Prop)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hroom : ∀ b : Bool, ∀ i ∈ R,
      0 < (X b i).card ∧ 0 < (Y b i).card ∧
      p*m ≤ (m : ℝ)-(X b i).card ∧ q*N ≤ (N : ℝ)-(Y b i).card)
    (test : Row m → Row N → Prop)
    (hI : ∀ U V, ∀ x ∈ U, ∀ y ∉ U, x < y → test U V → test (rightShift U x y) V)
    (hO : ∀ U V, ∀ x ∈ V, ∀ y ∉ V, x < y → test U V → test U (rightShift V x y))
    (F : Equiv.Perm (Fin m) × Equiv.Perm (Fin N) → ℝ)
    (hF : ∀ r, F r = if ∃ i ∈ R,
      (base false i ∨ test (r.1 • X false i) (r.2 • Y false i)) ∧
      (base true i ∨ test (r.1 • X true i) (r.2 • Y true i)) then 1 else 0) :
    (𝔼 r : Equiv.Perm (Fin m) × Equiv.Perm (Fin N), |F r-F (r*(θ,τ))|) ≤
      ∑ b : Bool, ∑ i ∈ R,
        ((((A \ B).card+(B \ A).card : ℕ) : ℝ)*(2*Real.sqrt 2/(p*Real.sqrt (X b i).card))+
        (((C \ D).card+(D \ C).card : ℕ) : ℝ)*(2*Real.sqrt 2/(q*Real.sqrt (Y b i).card))) := by
  let T (b : Bool) (i : I) (U : Row m) (V : Row N) : ℝ :=
    @ite ℝ (base b i ∨ test U V) (Classical.propDecidable _) 1 0
  let err (b : Bool) (i : I) :=
    (((A \ B).card+(B \ A).card : ℕ) : ℝ)*(2*Real.sqrt 2/(p*Real.sqrt (X b i).card))+
      (((C \ D).card+(D \ C).card : ℕ) : ℝ)*(2*Real.sqrt 2/(q*Real.sqrt (Y b i).card))
  let P (b : Bool) (r : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : I) :=
    base b i ∨ test (r.1 • X b i) (r.2 • Y b i)
  have hr (b : Bool) (i : I) (hi : i ∈ R) :
      (𝔼 r : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
        |(@ite ℝ (P b r i) (Classical.propDecidable _) 1 0)-
          (@ite ℝ (P b (r*(θ,τ)) i) (Classical.propDecidable _) 1 0)|) ≤ err b i := by
    obtain ⟨hk,hl,hpi,hqi⟩ := hroom b i hi
    have ht₁ (U : Row m) (V : Row N) (x : Fin m) (hx : x ∈ U) (y : Fin m) (hy : y ∉ U) (hxy : x < y) :
        T b i U V ≤ T b i (rightShift U x y) V := by
      by_cases hf : base b i ∨ test U V
      · have f' : base b i ∨ test (rightShift U x y) V :=
          hf.imp id (hI U V x hx y hy hxy)
        simp [T,hf,f']
      · simp [T,hf]; split <;> norm_num
    have ht₂ (U : Row m) (V : Row N) (x : Fin N) (hx : x ∈ V) (y : Fin N) (hy : y ∉ V) (hxy : x < y) :
        T b i U V ≤ T b i U (rightShift V x y) := by
      by_cases hf : base b i ∨ test U V
      · have f' : base b i ∨ test U (rightShift V x y) :=
          hf.imp id (hO U V x hx y hy hxy)
        simp [T,hf,f']
      · simp [T,hf]; split <;> norm_num
    exact private_frame_test_bound A B (X b i) C D (Y b i) θ τ hθ hτ
      (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩) (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)
      hm hN hk hl (by simpa using card_le_univ (X b i)) (by simpa using card_le_univ (Y b i))
      p q hp hq hpi hqi (T b i) (by intro U _ V _; dsimp only [T]; split <;> norm_num)
      (fun U _ V _ => ht₁ U V) (fun U _ V _ => ht₂ U V)
  let F' (r : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
    if ∃ i ∈ R, P false r i ∧ P true r i then (1 : ℝ) else 0
  have he : F = F' := funext fun r => (hF r).trans (if_congr Iff.rfl rfl rfl)
  rw [he]
  have hf' := split_threshold_test_distance univ R (P false) (P true)
    (fun r i => P false (r*(θ,τ)) i) (fun r i => P true (r*(θ,τ)) i)
  refine (le_of_eq (expect_congr rfl (fun r _ => ?_))).trans (hf'.trans ?_)
  · dsimp only [F']
    split_ifs <;> rfl
  calc
    _ ≤ ∑ i ∈ R, (err false i+err true i) := by
      simp only [expect_add_distrib]
      exact sum_le_sum fun i hi => add_le_add (hr false i hi) (hr true i hi)
    _ = _ := by simp only [err,sum_add_distrib,Fintype.sum_bool,add_comm] <;> ring

end WindowTree
