module

public import FiniteScan
public import Grid

@[expose] public section

open Set Real
namespace TwoColours.Cells
open Reduced

/-- Rational upper bounds for a probability cell, together with a lower
bound for q and a proposed upper bound for the suffix maximum. -/
structure Entry where
  qlo : Fr
  qhi : Fr
  price : Fr
  y : Fr
  speed : Fr
  b : Fr
  A : Fr
  t : Fr
  suffix : Fr

noncomputable def Entry.row (a : Entry) : Row :=
  ⟨a.qlo.val,a.qhi.val,a.price.val,a.y.val,a.speed.val,a.b.val,a.A.val,a.t.val⟩

open Reduced.Fr in
def Entry.accept (a : Entry) (upper X Y : Fr) : Bool :=
  let h := (nat 1).add ((((upper.sub (nat 2)).mul a.y).div (nat 2)))
  let k := a.suffix.div (a.qlo.pow 2)
  ((a.price.mul a.y).mul (a.qhi.pow 2)).le a.suffix &&
  (((nat 2).mul a.b).mul ((a.y.mul h).add (a.speed.mul k))).le X &&
  (((a.A.mul a.price).mul (a.t.pow 2)).mul (Fr.frac 11 4)).le Y

variable {upper X Y δ : Fr}

lemma Entry.sound {a : Entry} (hu : 2 ≤ upper.val) (ha : a.accept upper X Y) :
    a.row.check upper.val a.suffix.val X.val Y.val := by
  simpa only [Entry.accept,Fr.frac,Bool.and_eq_true,Fr.vle,Fr.vmul,Fr.vdiv,
    Fr.vpow,Fr.vadd,Fr.vsub,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,
    max_eq_right (sub_nonneg.mpr hu),and_assoc,Row.check,row] using ha

open Reduced.Fr in
def totalCheck (upper δ X Y : Fr) : Bool :=
  let T := X.add Y
  let goal := Fr.frac 127 128
  T.le goal &&
    ((((upper.sub (nat 3)).mul δ).div ((nat 1).sub δ)).mul (T.pow 2)).le ((goal.sub T).pow 2)

lemma total_ok (hu : 3 ≤ upper.val) (hd : δ.val < 1) (ht : totalCheck upper δ X Y) :
    (1+Real.sqrt ((upper.val-3)*δ.val/(1-δ.val)))*(X.val+Y.val) ≤ 127/128 := by
  simp only [totalCheck,Fr.frac,Bool.and_eq_true,Fr.vle,Fr.vmul,Fr.vdiv,Fr.vpow,Fr.vadd,
    Fr.vsub,Fr.vnat,Nat.cast_one,Nat.cast_ofNat,max_eq_right (sub_nonneg.mpr hu),
    max_eq_right (sub_nonneg.mpr hd.le)] at ht
  obtain ⟨ha,hb⟩ := ht
  rw [max_eq_right (sub_nonneg.mpr ha)] at hb
  rw [add_mul,one_mul,add_comm,← le_sub_iff_add_le]
  apply le_of_sq_le_sq _ (sub_nonneg.mpr ha)
  rw [mul_pow,Real.sq_sqrt (div_nonneg (mul_nonneg (sub_nonneg.mpr hu) δ.nn)
    (sub_nonneg.mpr hd.le))]
  exact hb

variable {n : ℕ}
def accept (upper δ X Y : Fr) (a : Fin (n+1) → Entry) : Bool :=
  totalCheck upper δ X Y &&
  (List.finRange (n+1)).all (fun j => (a j).accept upper X Y) &&
  (List.finRange n).all (fun j => (a j.succ).suffix.le (a j.castSucc).suffix)

theorem accepted {r : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {E : ℝ} {a : Fin (n+1) → Entry}
    (hr : 5 ≤ r) (hu : (r:ℝ) ≤ upper.val)
    (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hd : δ.val < 1) (cap : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ δ.val)
    (stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0)
    (i : ℝ → Fin (n+1)) (inc : MonotoneOn i (Ioo 0 E))
    (cover : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (a (i v)).row.Covers C R dh m v)
    (cut : ∀ v ∈ Ioo (0:ℝ) 1, v < E → ∀ k, 2 ≤ k → k ≤ r-1 →
      z k v ≤ (1-C.h v)*(1+1/(↑(r-1-2:ℕ):ℝ)))
    (ok : accept upper δ X Y a) : ManyTest C R z dh m δ.val X.val Y.val := by
  have hu' : 3 ≤ upper.val := le_trans (by exact_mod_cast (show 3 ≤ r by omega)) hu
  simp only [accept,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    Fr.vle] at ok
  exact scan hr hu h s ⟨δ.nn,hd⟩ cap stop X.nn Y.nn (fun j => (a j).row) i
    (fun j => (a j).suffix.val) inc ok.2 (fun j => Entry.sound (by linarith) (ok.1.2 j))
    cover cut (total_ok hu' hd ok.1.1)

end TwoColours.Cells
