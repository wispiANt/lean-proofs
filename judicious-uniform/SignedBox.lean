module

public import BinomialBlock
public import MiddleTail

@[expose] public section

open Set Finset TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

def cdfHigh (n prec : ℕ) (x : Fr) : ℕ → Fr
  | 0 => nat 0
  | j+1 => (cdfHigh n prec x j).add (massHi n n j prec x x)

def tailLow (n j prec : ℕ) (x : Fr) := (nat 1).sub (cdfHigh n prec x (j+1))

lemma cdf_high {x : Fr} (hx : x.val ≤ 1) (n prec j : ℕ) :
    ∑ i ∈ range j, Binomial.prob n i x.val ≤ (cdfHigh n prec x j).val := by
  induction j with
  | zero => simp [cdfHigh]
  | succ j ih =>
    rw [sum_range_succ,cdfHigh,vadd]
    exact add_le_add ih (massHi_ok _ _ le_rfl le_rfl le_rfl le_rfl hx)

lemma tail_low {l n j : ℕ} {x : Fr} {z : ℝ} (hj : j < l) (hl : l ≤ n)
    (hz : x.val ≤ z) (hh : z ≤ 1) (prec : ℕ) :
    (tailLow l j prec x).val ≤ Binomial.tail n j z := by
  apply le_trans _ (Binomial.tail_block hj hl x.nn hz hh)
  rw [tailLow,vsub,vnat,Nat.cast_one]
  exact max_le (Six.tail_nn hj ⟨x.nn,hz.trans hh⟩)
    (sub_le_sub_left (cdf_high (hz.trans hh) l prec _) _)

/-- cp − cm bounds the signed coefficient divided by n. -/
structure Costs where
  lo : Fr
  hi : Fr
  rem : Fr
  cp : Fr
  cm : Fr
  B : Fr
  late : Fr

namespace Costs
variable {r l h i : ℕ} {a b d w v : ℝ} {P : Data r a b d w} {R : ℝ → ℝ}
    {C : Costs}

def ord (C : Costs) (l h i prec : ℕ) :=
  let m := massHi (l-1) (h-1) i prec C.lo C.hi
  let up := C.cp.sub C.cm
  let dn := C.cm.sub C.cp
  let pos := up.mul (tailHi h i prec C.hi)
  let neg := dn.mul (tailLow l i prec C.lo)
  C.B.mul (((C.rem.mul m).add pos).sub neg)

def lateCost (C : Costs) (l h i prec : ℕ) :=
  C.late.mul (massHi (l-1) (h-1) i prec C.lo C.hi)

structure Covers (C : Costs) (P : Data r a b d w) (R : ℝ → ℝ) (v : ℝ) : Prop where
  lo : C.lo.val ≤ eta P.clock v
  hi : eta P.clock v ≤ C.hi.val
  one : C.hi.val ≤ 1
  rem : P.A v * (1-eta P.clock v-slope a w v) ≤ C.rem.val
  sign : P.signed v / (↑(r-1:ℕ):ℝ) ≤ C.cp.val-C.cm.val
  pref : P.pref v ≤ C.B.val
  late : P.A v * R v * (eta P.clock v/P.clock.h v) ≤ C.late.val

lemma ordinary (e : C.Covers P R v) (hv : v ∈ Ioo (0:ℝ) 1)
    (hi : i < l) (hl : l ≤ r-1) (hu : r-1 ≤ h) (prec : ℕ) :
    P.ordinary i v ≤ (C.ord l h i prec).val := by
  have hz := P.en hv
  have hh := e.hi.trans e.one
  have hm := massHi_ok i prec (Nat.sub_le_sub_right hl 1) (Nat.sub_le_sub_right hu 1)
    e.lo e.hi hh
  have ht := tailHi_ok prec (hi.trans_le hl) hu hz e.hi e.one
  have hb := tail_low hi hl e.lo hh prec
  have hn := Six.tail_nn (hi.trans_le hl) ⟨hz,hh⟩
  have hs : P.signed v / (↑(r-1:ℕ):ℝ) ≤ (C.cp.sub C.cm).val - (C.cm.sub C.cp).val := by
    rw [vsub,vsub]
    rcases le_total C.cp.val C.cm.val with h'|h' <;>
      simp only [max_eq_left (sub_nonpos.mpr h'),max_eq_right (sub_nonneg.mpr h')] <;> linarith [e.sign]
  rw [Data.ordinary,ord,vmul,vsub,vadd,vmul,vmul,vmul]
  apply mul_le_mul e.pref _ (le_max_left _ _) C.B.nn
  apply max_le_max le_rfl
  have h1 := mul_le_mul e.rem hm (Binomial.nn _ _ ⟨hz,hh⟩) C.rem.nn
  have h2 := mul_le_mul_of_nonneg_right hs hn
  have h3 := mul_le_mul_of_nonneg_left ht (C.cp.sub C.cm).nn
  have h4 := mul_le_mul_of_nonneg_left hb (C.cm.sub C.cp).nn
  linarith only [h1,h2,h3,h4]

lemma late_bound (e : C.Covers P R v) (hv : v ∈ Ioo (0:ℝ) 1)
    (hi : 0 < i) (hl : l ≤ r-1) (hu : r-1 ≤ h) (prec : ℕ) :
    P.late R 1 i v ≤ (C.lateCost l h i prec).val := by
  have hh := e.hi.trans e.one
  rw [P.late_mass R hv (.inl (by omega)),pow_one,lateCost,vmul]
  exact mul_le_mul e.late (massHi_ok i prec (Nat.sub_le_sub_right hl 1)
    (Nat.sub_le_sub_right hu 1) e.lo e.hi hh) (Binomial.nn _ _ ⟨P.en hv,hh⟩) C.late.nn

end Costs
end AllColours.Bounded
