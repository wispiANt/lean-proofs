module

public import Exact

@[expose] public section

namespace TwoColours.Reduced.Fr

def square (u v c : Fr) : Bool :=
  ((u.sub (v.add c)).pow 2).le (((nat 4).mul v).mul c)

lemma square_ok (u v c : Fr) (h : square u v c) :
    squareTest u.val v.val c.val := by
  refine ⟨v.nn,c.nn,?_⟩
  simp only [square,vle,vpow,vsub,vadd,vmul,vnat] at h
  rcases le_total u.val (v.val+c.val) with hl|hl
  · exact Or.inl hl
  rw [max_eq_right (sub_nonneg.mpr hl),← sub_sub] at h
  norm_num at h
  exact Or.inr h

structure Bounds where
  sl : Fr
  sr : Fr
  tl : Fr
  tr : Fr

namespace Bounds
noncomputable def box (B : Bounds) : Box := ⟨B.sl.val,B.sr.val,B.tl.val,B.tr.val⟩

/-- Zero-slack ordinary leaf. -/
def test (B : Bounds) (m : ℕ) (l r K h : Fr) : Bool :=
  let b := B.tl.lo r.inv
  let W := B.sl.add (b.mul (ratio (m+1) r B.sl b))
  let Q := (ratio (m+1) r B.sr B.tr).add (l.mul B.sl)
  let A := ((nat 1).sub B.sl).inv.hi (nat 1)
  let C := ((nat 1).add B.tl).inv.lo (nat 1)
  let H := h.mul C
  B.sl.le (nat 1) && H.le A &&
    square ((nat 1).sub (l.mul B.tl)) (Q.mul h) ((K.mul W).mul (A.sub H))

lemma test_ok (B : Bounds) (m : ℕ) (l r K h : Fr) (p : B.test m l r K h) :
    B.box.poly m l.val r.val 0 K.val h.val 0 := by
  simp only [test,Bool.and_eq_true] at p
  have ha := (vle _ _).mp p.1.1
  have hb := (vle _ _).mp p.1.2
  have hc := square_ok _ _ _ p.2
  simp only [vsub,vmul,vnat,Nat.cast_one,vhi,vlo,vinv,vadd,vratio] at ha hb hc
  rw [max_eq_right (sub_nonneg.mpr ha)] at hb hc
  rw [max_eq_right (sub_nonneg.mpr hb)] at hc
  simp only [Box.poly,box,zero_div,one_div,mul_zero,add_zero,sub_zero]
  rcases hc with ⟨hv,hw,hs⟩
  refine ⟨hv,hw,?_⟩
  rcases le_total 0 (1-l.val*B.tl.val) with h'|h'
  · rwa [max_eq_right h'] at hs
  · exact Or.inl (h'.trans (add_nonneg hv hw))

def ordinary (B : Bounds) (m : ℕ) (l r K : Fr) : Bool :=
  B.test m l r K (ratio m (nat 1) B.tr B.sr) &&
  B.test m l r K (ratio m (nat 1) B.tl B.sl)

theorem ordinary_ok (B : Bounds) (m : ℕ) (l r K : Fr) (p : B.ordinary m l r K) :
    Partition.accept m l.val r.val 0 K.val B.box (.ordinary 0) := by
  simp only [ordinary,Bool.and_eq_true] at p
  refine ⟨B.sl.nn,B.tl.nn,by norm_num,?_,?_⟩
  · simpa only [vratio,vnat,Nat.cast_one,box] using test_ok _ _ _ _ _ _ p.1
  · simpa only [vratio,vnat,Nat.cast_one,box] using test_ok _ _ _ _ _ _ p.2

end Bounds
end TwoColours.Reduced.Fr
