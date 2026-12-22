module

public import EH26.GeoCode
public import EH26.GeoDyadic

/-!
Interpolation for product traces with rational strict slack. A fixed
stride handles common denominators. No regularity or monotonicity of the
successive numbers of retained words is assumed.
-/

@[expose] public section
namespace EH26.Geo
open Erdos838.Geometry EH25.Opt.Log

/-- The finite witnesses expected after a type-class construction:
d times a fixed stride gives the number of units of entropy. The first
word is charged log₂ n + 1 bits on each side. -/
def Traces (L U : Rat) :=
  ∃ stride D : Nat, 0 < stride ∧ ∀ d ≥ D,
    ∃ n : Nat, ∃ p : Product n, ∃ charge, ∃ a b,
      Nonempty (p.Code charge) ∧ p.Valid ∧
      p.Bounds charge .cup a ∧ p.Bounds charge .cap b ∧
      (d:Rat)*stride*L ≤ n.log2 ∧
      ((2*(n.log2+1) + subtotal a p.copies + subtotal b p.copies : Nat) : Rat)
        ≤ ((d:Rat)*stride)^2*U

theorem Traces.bound {L U : Rat} (t : Traces L U) :
    ∃ stride D : Nat, 0 < stride ∧ ∀ d ≥ D, ∃ n : Nat,
      (d:Rat)*stride*L ≤ n.log2 ∧ ((g n).log2 : Rat) ≤ ((d:Rat)*stride)^2*U := by
  obtain ⟨s,D,h,tr⟩ := t
  refine ⟨s,D,h,?_⟩
  intro d hd
  obtain ⟨n,p,c,a,b,⟨e⟩,v,cu,ca,lo,hi⟩ := tr d hd
  have z := code_upper e v cu ca
  have w := Nat.le_of_lt (Nat.lt_log2_self (n:=n))
  have l := log_mono (Nat.le_trans z (Nat.mul_le_mul_right _ (Nat.mul_le_mul w w)))
  rw [← Nat.pow_add,← Nat.pow_add,Nat.log2_two_pow] at l
  refine ⟨n,lo,Rat.le_trans ?_ hi⟩
  exact Rat.natCast_le_natCast.mpr (by omega)

theorem ceiling (h : Rat) (ph : 0 < h) (x : Rat) (px : 0 ≤ x) :
    ∃ d : Nat, x < (d:Rat)*h ∧ (d:Rat)*h ≤ x+h := by
  obtain ⟨n,_,_,hn⟩ := huge _ x ph 0
  obtain ⟨d,p,r⟩ := least (P:=fun d => x < (d:Rat)*h) ⟨n,hn⟩
  refine ⟨d,p,?_⟩
  cases d with
  | zero => simp; grind
  | succ d =>
    have e : ¬x < (d:Rat)*h := fun u => Nat.not_succ_le_self _ (r d u)
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    grind

/-- A strict lower test of the limsup is bounded by U/L². -/
theorem interpolate {L U z : Rat} (l : 0 < L) (u : 0 < U)
    (tr : Traces L U) (hz : tests.belowSup z) : z*L^2 ≤ U := by
  obtain ⟨w,zw,cof⟩ := (dyadic_below z).mp hz
  obtain ⟨s,D,ps,t⟩ := tr.bound
  let h := (s:Rat)*L
  have ph : 0 < h := Rat.mul_pos (Rat.natCast_pos.mpr ps) l
  apply Classical.byContradiction
  intro bad
  have p := Rat.pow_pos (n:=2) l
  have gap : 0 < w*L^2-U := by
    have := Rat.mul_lt_mul_of_pos_right zw p
    grind
  obtain ⟨A,_,_,ha⟩ := huge 1 ((D:Rat)*h+h) (by decide) 0
  obtain ⟨B,_,_,hb⟩ := huge _ (3*h*U) gap 0
  obtain ⟨k,hk,low⟩ := cof (A+B+1)
  have pk := Rat.natCast_pos.mpr (show 0 < k by omega)
  have ka := Rat.natCast_le_natCast.mpr (show A ≤ k by omega)
  have kb := Rat.natCast_le_natCast.mpr (show B ≤ k by omega)
  have non := Rat.mul_nonneg (Rat.natCast_nonneg (a:=D)) (Rat.le_of_lt ph)
  obtain ⟨d,gt,le⟩ := ceiling h ph k (Rat.le_of_lt pk)
  have hd : D ≤ d := by
    apply Rat.natCast_le_natCast.mp
    apply Rat.le_of_mul_le_mul_right _ ph
    grind
  obtain ⟨n,lo,hi⟩ := t d hd
  rw [Rat.mul_assoc] at lo
  have lt : k < n.log2 := Rat.natCast_lt_natCast.mp (by change _ ≤ _ at lo; unfold h at gt; grind)
  have kn : 2^k ≤ n := by
    have nz : n ≠ 0 := by intro e; subst n; exact Nat.not_lt_zero _ lt
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lt)) (Nat.log2_self_le nz)
  have log := Rat.natCast_le_natCast.mpr (log_mono (g_mono kn))
  simp only [scale,Nat.log2_two_pow] at low
  have a := Rat.mul_le_mul_of_nonneg_right low (Rat.pow_nonneg (n:=2) (Rat.le_of_lt pk))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.pow_pos pk))] at a
  have aa := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a (Rat.le_trans log hi))
    (Rat.le_of_lt p)
  have kh : h ≤ (k:Rat) := by grind
  have sq : ((d:Rat)*h)^2 ≤ (k:Rat)^2 + 3*(k:Rat)*h := by
    have q := Rat.mul_nonneg (show 0 ≤ (k:Rat)+h-d*h by grind)
      (show 0 ≤ (k:Rat)+h+d*h by grind)
    have b := Rat.mul_nonneg (Rat.le_of_lt ph) (show 0 ≤ (k:Rat)-h by grind)
    simp only [Rat.pow_succ,Rat.pow_zero] at *
    grind
  have r := Rat.mul_le_mul_of_nonneg_right sq (Rat.le_of_lt u)
  have large := Rat.mul_le_mul_of_nonneg_right kb (Rat.le_of_lt gap)
  have final := Rat.mul_pos pk (show 0 < (k:Rat)*(w*L^2-U)-3*h*U by grind)
  unfold h at r final
  simp only [Rat.pow_succ,Rat.pow_zero] at aa r final
  grind

end EH26.Geo
