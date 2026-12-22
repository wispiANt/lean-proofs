module

public import EH26.ProductVertices

/-! Replace strict slope tests by linear inequalities at the three
vertices of the exterior triangle. The order test is retained to
justify clearing the slope denominator. -/

@[expose] public section
namespace EH26.Geo.Words.Game
open Erdos838.Geometry RealPlane

private theorem scale_pos {f g x : Nat → Rat} (c : Cauchy x) (px : Pos x)
    (e : Eventually fun n => g n = x n * f n) : Pos f ↔ Pos g := by
  constructor
  · rintro ⟨d,p,h⟩
    obtain ⟨u,q,l⟩ := px
    refine ⟨u*d,Rat.mul_pos q p,((e.and h).and l).mono ?_⟩
    rintro n ⟨⟨eq,t⟩,r⟩
    rw [eq]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt q))
      (Rat.mul_le_mul_of_nonneg_right r (by grind))
  · rintro ⟨d,p,h⟩
    obtain ⟨M,q,u⟩ := c.bound
    let v := d/M
    have pv : 0 < v := EH25.Geo.div_p p q
    have eq : v*M = d := Rat.div_mul_cancel (Rat.ne_of_gt q)
    refine ⟨v,pv,((e.and h).and (u.and px.strict)).mono ?_⟩
    rintro n ⟨⟨s,t⟩,⟨_,r⟩,l⟩
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt r) (Rat.le_of_lt pv)
    apply Rat.le_of_mul_le_mul_left _ l
    grind

def low (I : Interval) (n : Nat) (a b : Point) :=
  (b.y-a.y) - (I.atN n).lo*(b.x-a.x)

def high (I : Interval) (n : Nat) (a b : Point) :=
  (I.atN n).hi*(b.x-a.x) - (b.y-a.y)

variable {I : Interval} {U V : Triangle} {a b : Pt}

theorem inside_iff (h : Left a b) :
    I.inside a b ↔ (Pos fun n => low I n (sample n a) (sample n b)) ∧
      (Pos fun n => high I n (sample n a) (sample n b)) := by
  have c := b.cx.sub a.cx
  have e : Eventually fun n => slope (sample n a) (sample n b) *
      ((sample n b).x-(sample n a).x) = (sample n b).y-(sample n a).y :=
    h.strict.mono fun _ p => Rat.div_mul_cancel (Rat.ne_of_gt p)
  apply and_congr
  · apply scale_pos c h
    exact e.mono fun n t => by unfold low; simp only [sample] at *; grind
  · apply scale_pos c h
    exact e.mono fun n t => by unfold high; simp only [sample] at *; grind

theorem exterior_left :
    (∀ p, U.contains p → Left p b ∧ I.inside p b) ↔
    (∀ p ∈ U.vertices, Left p b ∧ I.inside p b) := by
  constructor
  · exact fun h _ hp => h _ (Triangle.vertex hp)
  · intro t p hp
    have e := fun x hx => (inside_iff (t x hx).1).mp (t x hx).2
    have l : Left p b := extend (f:=fun n x => (sample n b).x-x.x) (Cauchy.const (-1))
      (Cauchy.const 0) (by intros; grind) (fun x hx => (t x hx).1) hp
    refine ⟨l,(inside_iff l).mpr ⟨?_,?_⟩⟩
    · exact extend (f:=fun n x => low I n x (sample n b)) I.left (Cauchy.const (-1))
        (by intros; unfold low; grind) (fun x hx => (e x hx).1) hp
    · exact extend (f:=fun n x => high I n x (sample n b)) I.right.neg (Cauchy.const 1)
        (by intros; unfold high; grind) (fun x hx => (e x hx).2) hp

theorem exterior_right :
    (∀ p, V.contains p → Left a p ∧ I.inside a p) ↔
    (∀ p ∈ V.vertices, Left a p ∧ I.inside a p) := by
  constructor
  · exact fun h _ hp => h _ (Triangle.vertex hp)
  · intro t p hp
    have e := fun x hx => (inside_iff (t x hx).1).mp (t x hx).2
    have l : Left a p := extend (f:=fun n x => x.x-(sample n a).x) (Cauchy.const 1)
      (Cauchy.const 0) (by intros; grind) (fun x hx => (t x hx).1) hp
    refine ⟨l,(inside_iff l).mpr ⟨?_,?_⟩⟩
    · exact extend (f:=fun n x => low I n (sample n a) x) I.left.neg (Cauchy.const 1)
        (by intros; unfold low; grind) (fun x hx => (e x hx).1) hp
    · exact extend (f:=fun n x => high I n (sample n a) x) I.right (Cauchy.const (-1))
        (by intros; unfold high; grind) (fun x hx => (e x hx).2) hp

end EH26.Geo.Words.Game
