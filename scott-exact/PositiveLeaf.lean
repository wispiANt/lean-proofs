module

public import Grid

@[expose] public section

namespace TwoColours.Reduced.Fr.Bounds

/-- Shift C by f/tr + 2d so that both candidates for its minimum are
nonnegative. This lets the checker stay in natural fractions. -/
def shifted (B : Bounds) (m : ℕ) (l r f K h d : Fr) : Bool :=
  let b := B.tl.lo r.inv
  let W := B.sl.add (b.mul (ratio (m+1) r B.sl b))
  let Q := (ratio (m+1) r B.sr B.tr).add (l.mul B.sl)
  let u := (nat 2).mul d
  let v := f.div B.tr
  let A := (((nat 1).sub B.sl).inv.add (f.div B.sr)).hi (((nat 1).add u).add f)
  let C := (((nat 1).add B.tl).inv.add u).lo (((nat 1).add f).add v)
  let H := h.mul C
  let Z := A.add (h.mul (v.add u))
  B.sl.le (nat 1) && H.le Z &&
    square ((nat 1).sub (l.mul B.tl)) (Q.mul h) ((K.mul W).mul (Z.sub H))

private lemma shift (a b h u v f : ℝ) :
    a+h*(v+2*u)-h*min (b+2*u) (1+f+v) =
      a-h*min (b-v) (1-2*u+f) := by
  have he : min (b+2*u) (1+f+v) = min (b-v) (1-2*u+f)+(v+2*u) := by
    rw [← min_add_add_right]
    congr 1 <;> ring
  rw [he]; ring

lemma shifted_ok (B : Bounds) (m : ℕ) (l r f K h d : Fr) (p : B.shifted m l r f K h d) :
    B.box.poly m l.val r.val f.val K.val h.val d.val := by
  simp only [shifted,Bool.and_eq_true] at p
  have ha := (vle _ _).mp p.1.1
  have hb := (vle _ _).mp p.1.2
  have hc := square_ok _ _ _ p.2
  simp only [vsub,vmul,vnat,Nat.cast_one,Nat.cast_ofNat,vhi,vlo,vinv,vadd,vdiv,vratio] at ha hb hc
  rw [max_eq_right (sub_nonneg.mpr ha)] at hb hc
  rw [max_eq_right (sub_nonneg.mpr hb),shift] at hc
  simp only [Box.poly,box,one_div]
  rcases hc with ⟨hv,hw,hs⟩
  refine ⟨hv,hw,?_⟩
  rcases le_total 0 (1-l.val*B.tl.val) with h'|h'
  · rwa [max_eq_right h'] at hs
  · exact Or.inl (h'.trans (add_nonneg hv hw))

def corner (B : Bounds) (m : ℕ) (r f K : Fr) : Bool :=
  let v := (ratio (m+1) r B.sr B.tr).mul (ratio m (nat 1) B.tr B.sr)
  v.le (nat 1) && square (nat 1) v (K.mul f)

lemma corner_ok (B : Bounds) (m : ℕ) (l r f K : Fr) (hf : 0 < f.val) (p : B.corner m r f K) :
    Partition.accept m l.val r.val f.val K.val B.box .positive := by
  simp only [corner,Bool.and_eq_true] at p
  have hp := (vle _ _).mp p.1
  have hs := square_ok _ _ _ p.2
  simp only [vmul,vratio,vnat,Nat.cast_one] at hp hs
  exact ⟨hf,hp,hs⟩

end TwoColours.Reduced.Fr.Bounds
