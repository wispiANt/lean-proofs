module
public import EvenHulls.CutsSmallChecks
public import EvenHulls.CutsSmallPath
@[expose] public section
noncomputable section
namespace EvenHulls.Small
open Real

variable {m s : ℕ} {U V W : ℤ}

def PointBound (m s : ℕ) (C : ℤ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a+b+c = s →
  ∀ i < 2*m, ∀ j < 2*m, ∀ k < 2*m,
    let x := (a:ℝ) • dir m i
    let y := (b:ℝ) • dir m j
    let z := (c:ℝ) • dir m k
    scale m * (edge m x y + edge m y z + edge m z x) ≤ C

theorem three (h : Bound m 1 1 U V) (hu : U ≤ V) :
    PointBound m 3 (2*V+U) := by
  intro a b c ha hb hc hs i hi j hj k hk
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 1 := by omega
  obtain rfl : c = 1 := by omega
  dsimp only
  have h₁ := h i hi j hj
  have h₂ := h j hj k hk
  have h₃ := h k hk i hi
  have hu' : (U:ℝ) ≤ V := by exact_mod_cast hu
  rw [mul_add,mul_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  split_ifs at h₁ h₂ h₃ <;> first | omega | linarith

theorem four (h : Bound m 1 1 U V) (hu : U ≤ V)
    (ha : Bound m 1 2 W W) (hb : Bound m 2 1 W W) :
    PointBound m 4 (2*W+V) := by
  have a1 (i) (hi : i < 2*m) (j) (hj : j < 2*m) :=
    (h i hi j hj).trans (show _ ≤ (V:ℝ) by split; exact_mod_cast hu; exact le_rfl)
  have a2 (i) (hi : i < 2*m) (j) (hj : j < 2*m) := ha i hi j hj
  have a3 (i) (hi : i < 2*m) (j) (hj : j < 2*m) := hb i hi j hj
  simp only [ite_self] at a2 a3
  intro a b c h1 h2 h3 hs i hi j hj k hk
  dsimp only
  rw [mul_add,mul_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have hcases : (a=2 ∧ b=1 ∧ c=1) ∨ (a=1 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=1 ∧ c=2) := by omega
  rcases hcases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · linarith only [a3 i hi j hj,a1 j hj k hk,a2 k hk i hi]
  · linarith only [a2 i hi j hj,a3 j hj k hk,a1 k hk i hi]
  · linarith only [a1 i hi j hj,a2 j hj k hk,a3 k hk i hi]

def Certificate (m s : ℕ) : Prop :=
  ∃ C : ℤ, PointBound m s C ∧ ∃ q ∈ scores m s, (C:ℝ) ≤ scale m * (base m * s + q)

theorem certify {T : ℕ → ℤ} {C : ℤ} (hm : 4 ≤ m) (ht : Table m T)
    (hb : PointBound m s C) (c : Fin m → ℕ)
    (hs : ∑ i, c i = s) (hc : 2*C ≤ evalPath m T c) :
    Certificate m s := by
  refine ⟨C,hb,_,⟨c,hs,rfl⟩,?_⟩
  have h := path_lower hm ht c
  rw [hs] at h
  have h' : 2*(C:ℝ) ≤ evalPath m T c := by exact_mod_cast hc
  linarith

end EvenHulls.Small

