module
public import SignBounds.TailCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Tail
open Finset

/-- A family of antipodal cells with the first and second most occupied
indices specified. Averaging their tail cubes gives the overall support p,
mean m, normalized second moment 1, and residual flip energy E. -/
structure Cells (ι : Type) [Fintype ι] (n : ℕ) (p m E : ℝ) where
  g : ι → Cube n → ℝ
  i : ι
  j : ι
  distinct : i ≠ j
  nonneg : ∀ k x, 0 ≤ g k x
  top : occup (g j) ≤ occup (g i)
  rest : ∀ k, k ≠ i → occup (g k) ≤ occup (g j)
  occupancy : ∑ k, occup (g k) = Fintype.card ι*p
  mean : ∑ k, avg (g k) = Fintype.card ι*m
  second : ∑ k, mass2 (g k) = Fintype.card ι
  residual : ∑ k, energy (g k) = Fintype.card ι*E

namespace Cells
variable {ι : Type} [Fintype ι] {n : ℕ} {p m E : ℝ}

def first (A : Cells ι n p m E) := occup (A.g A.i)
def next (A : Cells ι n p m E) := occup (A.g A.j)

theorem maximal (A : Cells ι n p m E) (k : ι) : occup (A.g k) ≤ A.first := by
  by_cases hk : k = A.i
  · rw [hk]; exact le_rfl
  · exact (A.rest k hk).trans A.top

theorem lower (A : Cells ι n p m E) : p ≤ A.first := by
  have := sum_le_sum (s := univ) (fun k _ => A.maximal k)
  rw [A.occupancy, sum_const, card_univ, nsmul_eq_mul] at this
  have hι : Nonempty ι := ⟨A.i⟩
  exact le_of_mul_le_mul_left this (by positivity)

theorem combined (A : Cells ι n p m E) : A.first+A.next ≤ Fintype.card ι*p := by
  classical
  rw [← A.occupancy, ← add_sum_erase univ _ (mem_univ A.i)]
  exact add_le_add le_rfl (single_le_sum (f := fun k => occup (A.g k))
    (fun _ _ => occup_nonneg _) (mem_erase.mpr ⟨Ne.symm A.distinct,mem_univ _⟩))

theorem compare (A : Cells ι n p m E) {x d : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hm : m^2 = (1-d)*p)
    (hx : A.first = x*(Fintype.card ι*p)) (hxd : x+d ≤ 1) :
    share x d*rate A.first + (1-share x d)*rate A.next ≤ E := by
  classical
  have hι : Nonempty ι := ⟨A.i⟩
  have h : (∑ k, avg (A.g k))^2 = (1-d)*(Fintype.card ι*p*Fintype.card ι) := by
    rw [A.mean, mul_pow, hm]
    ring
  have hc := compare_cells A.g A.i A.j A.nonneg A.top A.rest A.occupancy
    A.second (by positivity) (by positivity) hd hxd hx h
  rw [A.residual, mul_div_cancel_left₀ _ (by positivity)] at hc
  exact hc
end Cells

/-- The two consequences of parity and the enlarged-mean estimate (D),
together with the cell decomposition, exclude p in [1/8,2/15]. -/
theorem exclude_cells {ι κ : Type} [Fintype ι] [Fintype κ] {n k : ℕ}
    {p m s t d : ℝ}
    (A : Cells ι n p m s) (B : Cells κ k p m (s-t))
    (h4 : Fintype.card ι = 8) (h5 : Fintype.card κ = 16)
    (hp : 1/8 ≤ p) (hp' : p ≤ 2/15)
    (hd : 0 ≤ d) (hd' : d ≤ 3/20) (hm : m^2 = (1-d)*p)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+4*t ≤ 2)
    (hpar : A.first ≤ 8*p-3/8) (hpar' : B.first+B.next ≤ 16*p-3/4)
    (var : ∀ v : ℝ, 9/20-3*d ≤ v → v < s →
      (s-v)^2*(1-d) ≤ d*min (v*(s+4*t-v))
        (v*(s+t-v)+4*t*(s+4*t)*(1-A.first/(8*p)-A.next/(8*p)))) : False := by
  let x := A.first/(8*p)
  let y := B.first/(16*p)
  have hp0 : 0 < p := by linarith
  have ha : A.first = x*(8*p) := (div_mul_cancel₀ _ (by positivity)).symm
  have hc : B.first = y*(16*p) := (div_mul_cancel₀ _ (by positivity)).symm
  have hx : 1/8 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < 8*p)).mpr
    linarith [A.lower]
  have hx' : x ≤ 83/128 := by
    apply (div_le_iff₀ (by positivity : 0 < 8*p)).mpr
    linarith
  have hy : 0 ≤ y := div_nonneg (occup_nonneg _) (by positivity)
  have hy' : y ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 16*p)).mpr
    have : B.first ≤ 1 := support_le _
    linarith
  have hb := A.combined
  rw [h4] at hb
  norm_num at hb
  have hm0 : 0 ≤ 1-x-A.next/(8*p) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < 8*p)).mpr
    linarith
  have hm' : A.next/(16/15) ≤ A.next/(8*p) :=
    div_le_div_of_nonneg_left (occup_nonneg _) (by positivity) (by linarith)
  have h4' : (Fintype.card ι:ℝ) = 8 := by exact_mod_cast h4
  have h5' : (Fintype.card κ:ℝ) = 16 := by exact_mod_cast h5
  exact contradiction
    { d := d, x := x, y := y, s := s, t := t, μ := 1-x-A.next/(8*p)
      a := A.first, b := A.next, c := B.first, e := B.next
      hd := hd, hd' := hd', hx := hx, hx' := hx', hy := hy, hy' := hy'
      hs := hs, ht := ht, hst := hst, hm := hm0
      hm' := by linarith
      ha := support_le _, hb := support_le _, hc := support_le _, he := support_le _
      hb0 := occup_nonneg _
      ha' := by linarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ x by linarith)]
      hb' := A.top
      hb'' := by linarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ 1-x by linarith)]
      hc' := by linarith [mul_le_mul_of_nonneg_right hp' hy]
      he' := B.top
      he'' := by linarith [mul_le_mul_of_nonneg_right hp' (show 0 ≤ 1-y by linarith)]
      four := A.compare hp0 hd hm (by rw [h4']; exact ha) (by linarith)
      five := B.compare hp0 hd hm (by rw [h5']; exact hc) (by linarith)
      variance := var }
end QuadraticSigns.Tail
