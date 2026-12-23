module
public import FourHoles.Sharp.Mirror
public import FourHoles.Sharp.Join
@[expose] public section
namespace FourHoles.CornerGeometry.Mirror
open scoped Classical
variable {A : Finset Point} {n : Nat} (d : Drawing n)

noncomputable def span (x : Span A) : Span (A.image flip) where
  lo := flip x.hi
  hi := flip x.lo
  left := fc.mpr x.right
  right := fc.mpr x.left
  width := by simpa using x.width
  bounds := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    simpa using And.symm (x.bounds _ hp)

noncomputable def rev : Drawing n where
  p i := flip (d.p (n-1-i))
  R := d.R.image flip
  B := d.B.image flip
  disj := reflection.mapDisjoint inj.injOn d.disj
  gp := by rw [←Finset.image_union]; exact position d.gp
  avoids := reflection.mapAvoid (domain _) inj.injOn d.avoids
  sorted := by
    intro i j a b
    simp only [x,neg_lt_neg_iff]
    exact d.sorted (by omega) (by omega)
  cover := by
    intro q
    rw [←Finset.image_union,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,hi,rfl⟩ := (d.cover _).mp hp
      exact ⟨n-1-i,by omega,by rw [show n-1-(n-1-i) = i by omega]⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,d.mem (by omega : n-1-i < n),rfl⟩

theorem revRed (i) : (rev d).red i ↔ d.red (n-1-i) := fc

theorem revUp (i j k) : (rev d).up i j k ↔ d.up (n-1-k) (n-1-j) (n-1-i) := by
  simp only [Drawing.up,Turn,rev,det]

theorem revHidden {i j} (a : i < j) (b : j < n)
    (h : hidden d (n-1-j) (n-1-i)) : hidden (rev d) i j := by
  obtain ⟨k,f,g,t⟩ := h
  refine ⟨n-1-k,by omega,by omega,?_⟩
  rw [revUp,show n-1-(n-1-k) = k by omega]
  exact t

theorem bottom (lo : Bottom d) : Bottom (rev d) := by
  constructor
  · intro i j a b p q
    exact revHidden d a b (lo.pair _ _ (by omega) (by omega) ((revRed d j).mp q) ((revRed d i).mp p))
  · intro i j k a b c p q r f
    have t := lo.cap (n-1-k) (n-1-j) (n-1-i) (by omega) (by omega) (by omega)
      (mt (revRed d k).mpr r) (mt (revRed d j).mpr q) (mt (revRed d i).mpr p)
      (mt (revUp d i j k).mpr f)
    exact t.symm.imp (revHidden d a (b.trans c)) (revHidden d b c)
end FourHoles.CornerGeometry.Mirror
