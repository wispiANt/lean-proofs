module

public import CurveCell
public import Exact

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

/-- s = x − y. Keep the signed coordinate until forming the power base. -/
def baseQ (h : ℕ) (x y : Fr) := ((nat 1).add (x.div (nat h))).sub (y.div (nat h))

def chordQ (h : ℕ) (x y u t : Fr) : Bool :=
  let W := (baseQ h y x).pow h
  let T := baseQ h (x.mul u) (y.mul u)
  (y.mul u).le ((nat h).add (x.mul u)) &&
  (T.pow h).le (t.mul (((nat 1).sub u).add (u.div W)))

def rootQ (x : Fr) :=
  ((nat 1).add ((x.pow 2).div (nat 2))).add (((nat 6).mul x).div (x.add (nat 6)))

def priceQ (N t z R : Fr) : Bool :=
  t.le (nat 1) && (z.pow 2).le (((nat 2).mul N).mul ((nat 1).sub t)) &&
  (t.mul N).le (R.mul (rootQ z))

variable {h r : ℕ} {x y u t N z R : Fr}

lemma baseQ_val (h : ℕ) (x y : Fr) :
    (baseQ h x y).val = max 0 (1+(x.val-y.val)/h) := by
  simp [baseQ,sub_div,← add_sub_assoc]

lemma chordQ_ok (hh : 0 < (h:ℝ)) (hs : x.val-y.val < h)
    (hu : u.val ≤ 1) (ok : chordQ h x y u t) :
    0 ≤ 1+(x.val-y.val)*u.val/h ∧
    scaled h ((x.val-y.val)*u.val) ≤ t.val*(1-u.val+u.val/scaled h (-(x.val-y.val))) := by
  simp only [chordQ,Bool.and_eq_true,vle,vadd,vmul,vnat,vdiv,vsub,vpow,baseQ_val,
    Nat.cast_one,max_eq_right (sub_nonneg.mpr hu)] at ok
  have ha : 0 ≤ 1+(x.val-y.val)*u.val/h := by
    field_simp
    linarith [ok.1]
  have hb := base_pos hh (by linarith : -(h:ℝ) < y.val-x.val)
  rw [sub_mul] at ha ⊢
  rw [neg_sub]
  simpa only [scaled,max_eq_right ha,max_eq_right hb.le] using And.intro ha ok.2

lemma priceQ_ok {C : Clock r} {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hn : Entropy.scale (r-1) p ≤ N.val) (hN : 0 < N.val)
    (ht : C.τ p ≤ t.val) (ok : priceQ N t z R) : Large.price C p ≤ R.val := by
  simp only [priceQ,rootQ,Bool.and_eq_true,vle,vadd,vmul,vnat,vdiv,vsub,vpow,
    Nat.cast_one,Nat.cast_ofNat] at ok
  rw [max_eq_right (sub_nonneg.mpr ok.1.1)] at ok
  exact (price_bound hp hn hN ht z.nn ok.1.2).trans
    ((div_le_iff₀ (zero_lt_one.trans_le (floor_ge z.nn))).mpr ok.2)

end AllColours.Bounded
