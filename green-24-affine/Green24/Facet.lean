module

public import Green24.Polar

@[expose] public section

namespace Green24.Cone
open Column

theorem Linear.multiple {f : Ray → Int} (a : Linear f) (k : Int) :
    Linear fun p => k*f p := by
  constructor
  · intro p q; rw [a.sum,Int.mul_add]
  · intro t p h; rw [a.hom _ _ h,Int.mul_left_comm]

theorem Linear.u : Linear Ray.u := by constructor <;> intros <;> rfl

def facet (x b : Ray → Int) (n : Int) (p q : Ray) :=
  let l := 16-n
  let s (r : Ray) := x r+r.u
  let d (r : Ray) := x r-r.u
  let B (r : Ray) := 2*b r
  let base := 32*(2*(B p*s q+B q*s p)-2*B p*B q)+4*n*(x p*q.u+x q*p.u)
  let t₀ := -64*l*d p*d q + 32*(32-n)*
    (clipped (fun r => d r-B r) p q + clipped (fun r => r.u-x r-B r) p q)
  let t₁ := l*((2*n*s p*s q-128*(x p*x q+p.u*q.u)) +
    32*(clipped (fun r => 2*x r-B r) p q + clipped (fun r => 2*r.u-B r) p q))
  let v₀ := 64*clipped (fun r => B r-s r) p q
  let v₁ := (32*B p*B q-2*n*s p*s q) + 32*clipped (fun r => B r-2*s r) p q
  l*base + max t₀ t₁ + l*max v₀ v₁

theorem facet_upper {x b : Ray → Int} (a : Linear x) (h : Linear b) {n : Int} (hn : n ≤ 16) :
    Upper (facet x b n) := by
  let B := h.multiple 2
  let s := a.plus Linear.u
  have hl : 0 ≤ 16-n := by omega
  unfold facet
  dsimp only
  apply Upper.plus
  · apply Upper.plus
    · apply Upper.times _ hl
      constructor <;> intro r <;> apply Linear.regular <;> constructor
      all_goals first
        | intro p q; rw [a.sum,h.sum]; simp only [add]; grind
        | intro k p t; rw [a.hom _ _ t,h.hom _ _ t]; simp only [scale]; grind
    apply Upper.maxima
    · apply Upper.plus _ (Upper.times ((Upper.clipped ((a.diff Linear.u).diff B)).plus
        (Upper.clipped ((Linear.u.diff a).diff B))) (by omega))
      constructor <;> intro r <;> apply Linear.regular <;> constructor
      all_goals first
        | intro p q; rw [a.sum]; simp only [add]; grind
        | intro k p t; rw [a.hom _ _ t]; simp only [scale]; grind
    apply Upper.times _ hl
    apply Upper.plus _ (Upper.times ((Upper.clipped ((a.multiple 2).diff B)).plus
      (Upper.clipped ((Linear.u.multiple 2).diff B))) (by decide))
    constructor <;> intro r <;> apply Linear.regular <;> constructor
    all_goals first
      | intro p q; rw [a.sum]; simp only [add]; grind
      | intro k p t; rw [a.hom _ _ t]; simp only [scale]; grind
  apply Upper.times _ hl
  apply Upper.maxima (Upper.times (Upper.clipped (B.diff s)) (by decide))
  apply Upper.plus _ (Upper.times (Upper.clipped (B.diff (s.multiple 2))) (by decide))
  constructor <;> intro r <;> apply Linear.regular <;> constructor
  all_goals first
    | intro p q; rw [a.sum,h.sum]; simp only [add]; grind
    | intro k p t; rw [a.hom _ _ t,h.hom _ _ t]; simp only [scale]; grind

private theorem huber_pos {b x : Int} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    huber b (2*x) = 4*x*x-hinge (2*x-b) := by
  unfold huber
  rw [show hinge (-(2*x)-b)=0 by unfold hinge; rw [if_pos (by omega)]]
  grind

private theorem angle_end {x u b : Int} (hx : 0 ≤ x) (hu : 0 ≤ u) (hb : 0 ≤ b) (n : Int) :
    angular b (absZ (x-u)) n (x+u) =
      2*n*(x+u)*(x+u)-128*(x*x+u*u)+32*(hinge (2*x-b)+hinge (2*u-b)) := by
  have eq := angular_abs b (x-u) n (x+u)
  rw [show absZ (x+u)=x+u by unfold absZ; omega] at eq
  rw [← eq]
  unfold angular
  rw [show x-u+(x+u)=2*x by omega,show x-u-(x+u)= -(2*u) by omega,
    huber_even,huber_pos hb hx,huber_pos hb hu]
  grind

private theorem abs_hinge {b : Int} (hb : 0 ≤ b) (x u : Int) :
    hinge (absZ (x-u)-b)=hinge (x-u-b)+hinge (u-x-b) := by
  by_cases h : x ≤ u
  · rw [show absZ (x-u)=u-x by unfold absZ; omega,
      show hinge (x-u-b)=0 by unfold hinge; rw [if_pos (by omega)]]
    omega
  rw [show absZ (x-u)=x-u by unfold absZ; omega,
    show hinge (u-x-b)=0 by unfold hinge; rw [if_pos (by omega)]]
  omega

theorem facet_diag (x b : Ray → Int) (p : Ray) (hx : 0 ≤ x p) (hu : 0 ≤ p.u) (hb : 0 ≤ b p)
    (n : Int) : facet x b n p p = Column.weighted (x p) (2*b p) p.u n := by
  have sqe : absZ (x p-p.u)*absZ (x p-p.u) = (x p-p.u)*(x p-p.u) := by
    unfold absZ
    rcases (show max (x p-p.u) (-(x p-p.u))=x p-p.u ∨
        max (x p-p.u) (-(x p-p.u))= -(x p-p.u) by omega) with h|h <;> rw [h] <;> grind
  simp only [facet,Column.weighted,clip_diag,angle_end hx hu (show 0 ≤ 2*b p by omega),
    abs_hinge (show 0 ≤ 2*b p by omega)]
  rw [Int.mul_assoc (-64*(16-n)) (absZ _) (absZ _),sqe]
  grind

end Green24.Cone
