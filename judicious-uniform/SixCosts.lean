module

public import SixEnvelope
public import Exact

@[expose] public section

namespace TwoColours.Six
open Reduced

def binFr (n j : ℕ) (lo hi : Fr) : Fr :=
  ((hi.pow j).mul (((Fr.nat 1).sub lo).pow (n-j))).mul (Fr.nat (n.choose j))

def prefixFr (hi : Fr) : ℕ → Fr
  | 0 => Fr.nat 0
  | j+1 => (prefixFr hi j).add (binFr 5 j hi hi)

def chargeFr (j : ℕ) (b lo hi d q S : Fr) : Fr :=
  let p := (Fr.nat 1).sub lo
  let t := (Fr.nat 1).sub (prefixFr hi (j+1))
  let extra := if j = 0 then Fr.nat 0 else
    (((((d.mul (Fr.nat (Nat.choose 4 j))).mul (p.pow (4-j))).mul S).mul
      (hi.pow (j-1))).div (q.pow 2))
  b.mul (((p.mul (binFr 4 j lo hi)).add (((Fr.nat 6).div (Fr.nat 5)).mul t)).add extra)

def costs (A B : ℕ → Fr) (a b c lo hi d q u R S : Fr) : Bool :=
  let e := ((Fr.nat 2).mul c).mul
    ((hi.mul ((Fr.nat 1).add ((Fr.nat 2).mul hi))).add (d.mul (S.div (q.pow 2))))
  let l := ((a.mul R).mul ((hi.div u).pow 2)).mul ((Fr.nat 11).div (Fr.nat 4))
  lo.le (Fr.nat 1) &&
    e.le ((Fr.nat 9).div (Fr.nat 25)) &&
    l.le ((Fr.nat 3).div (Fr.nat 25)) &&
    (List.range 5).all fun j =>
      (chargeFr j b lo hi d q S).le (A j) &&
      (((a.div u).mul (R.mul hi)).mul (binFr 4 j lo hi)).le (B j)

private lemma binFr_val {lo : Fr} (hl : lo.val ≤ 1) (hi : Fr) (n j : ℕ) :
    (binFr n j lo hi).val = probHi n j lo.val hi.val := by
  simp [binFr, probHi, max_eq_right (sub_nonneg.mpr hl)]

private lemma prefixFr_val {hi : Fr} (hh : hi.val ≤ 1) (j : ℕ) :
    (prefixFr hi j).val = ∑ i ∈ Finset.range j, Binomial.prob 5 i hi.val := by
  induction j with
  | zero => simp [prefixFr]
  | succ j ih =>
    rw [prefixFr,Fr.vadd,ih,binFr_val hh,Finset.sum_range_succ]
    rfl

private lemma chargeFr_val {lo hi : Fr} (hl : lo.val ≤ 1) (hh : hi.val ≤ 1)
    (j : ℕ) (hj : j < 5) (b d q S : Fr) :
    (chargeFr j b lo hi d q S).val = chargeHi j b.val lo.val hi.val d.val q.val S.val := by
  have ht := tail_nn hj (show hi.val ∈ Set.Icc (0:ℝ) 1 from ⟨hi.nn, hh⟩)
  unfold Binomial.tail at ht
  simp [chargeFr,chargeHi,apply_ite Fr.val,binFr_val hl,prefixFr_val hh,
    max_eq_right (sub_nonneg.mpr hl),max_eq_right ht,Binomial.tail]

theorem costs_ok {A B : ℕ → Fr} {a b c lo hi d q u R S : Fr}
    (hh : hi.val ≤ 1/4) (hc : costs A B a b c lo hi d q u R S = true) :
    2*c.val*(hi.val*(1+2*hi.val)+d.val*(S.val/q.val^2)) ≤ 0.36 ∧
    a.val*R.val*(hi.val/u.val)^2*(11/4) ≤ 0.12 ∧
    (∀ j < 5, chargeHi j b.val lo.val hi.val d.val q.val S.val ≤ (A j).val) ∧
    (∀ j < 5, a.val/u.val*(R.val*hi.val)*probHi 4 j lo.val hi.val ≤ (B j).val) := by
  simp only [costs,Bool.and_eq_true,List.all_eq_true,List.mem_range,Fr.vle] at hc
  obtain ⟨⟨⟨hl,he⟩,hlate⟩,h⟩ := hc
  simp at hl
  refine ⟨?_,?_,?_,?_⟩
  · norm_num at he ⊢
    exact he
  · norm_num at hlate ⊢
    exact hlate
  · intro j hj
    rw [← chargeFr_val hl (by linarith : hi.val ≤ 1) j hj]
    exact (h j hj).1
  · intro j hj
    simpa only [Fr.vmul,Fr.vdiv,binFr_val hl] using (h j hj).2

end TwoColours.Six
