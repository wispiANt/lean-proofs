module

public import Myers.SamplingCompact

@[expose] public section

open Finset
namespace Myers.Sampling.Grouped
variable {V : Type*} (x r : Rel V) (b : Bool) (hr : ∀ i j, r i j = r j i)
include hr

theorem pair_eq (a d : V) : r (sort2 x a d).1 (sort2 x a d).2 = r a d := by
  unfold sort2; split
  · rfl
  · exact hr _ _

def tripleBit (r : Rel V) (b : Bool) (a d e : V) :=
  tri b (r a d) (r a e) (r d e)
def quadBit (r : Rel V) (b : Bool) (a d e f : V) :=
  quad b (r a d) (r a e) (r a f) (r d e) (r d f) (r e f)

theorem triple_eq (a d e : V) :
    let t := sort3 x a d e
    tripleBit r b t.1 t.2.1 t.2.2 = tripleBit r b a d e := by
  have h1 (i j k : V) :
      tripleBit r b (sort2 x i j).1 (sort2 x i j).2 k = tripleBit r b i j k := by
    unfold sort2
    split
    · rfl
    · simp [tripleBit,tri,hr j i,and_comm]
  have h2 (i j k : V) :
      tripleBit r b i (sort2 x j k).1 (sort2 x j k).2 = tripleBit r b i j k := by
    unfold sort2
    split
    · rfl
    · simp [tripleBit,tri,hr k j,and_left_comm]
  simp only [sort3,h1,h2]

theorem quad_eq (a d e f : V) :
    let t := sort4 x a d e f
    quadBit r b t.1 t.2.1 t.2.2.1 t.2.2.2 = quadBit r b a d e f := by
  have h1 (i j k l : V) :
      quadBit r b (sort2 x i j).1 (sort2 x i j).2 k l = quadBit r b i j k l := by
    unfold sort2
    split
    · rfl
    · simp [quadBit,quad,hr j i,and_left_comm]
  have h2 (i j k l : V) :
      quadBit r b i (sort2 x j k).1 (sort2 x j k).2 l = quadBit r b i j k l := by
    unfold sort2
    split
    · rfl
    · simp [quadBit,quad,hr k j,and_comm,and_left_comm]
  have h3 (i j k l : V) :
      quadBit r b i j (sort2 x k l).1 (sort2 x k l).2 = quadBit r b i j k l := by
    unfold sort2
    split
    · rfl
    · simp [quadBit,quad,hr l k,and_left_comm]
  simp only [sort4,sort3,h1,h2,h3]

omit hr

def blocksT (v : Draw V) : Draw V :=
  let t := sort3 x (v 0) (v 1) (v 2)
  let p := sort2 x (v 3) (v 4)
  ![t.1,t.2.1,t.2.2,p.1,p.2,v 5]

variable (c : Row)

def pairPart (v : Draw V) : ℤ :=
  let p := edge (r (v 0) (v 1))
  let pp := p * edge (r (v 2) (v 3))
  c.scalar.P * p + c.scalar.PP * pp + c.scalar.PPP * (pp * edge (r (v 4) (v 5)))

def triPart (v : Draw V) : ℤ :=
  let t := fun k => tripleBit r k (v 0) (v 1) (v 2)
  let e := edge (r (v 3) (v 4))
  c.scalar.R*t true + c.scalar.T*t false + c.scalar.PR*(t true * e) + c.scalar.PT*(t false * e)

def quadPart (v : Draw V) : ℤ :=
  let t := fun k => quadBit r k (v 0) (v 1) (v 2) (v 3)
  c.scalar.M * (t true + t false) + c.scalar.B * t false

include hr in
theorem scalar_split (v : Draw V) :
    scalarAt c r v = c.scalar.k0 + pairPart r c (blocks₂ x v) +
      triPart r c (blocksT x v) + quadPart r c (blocks₄ x v) := by
  have hp : pairPart r c (blocks₂ x v) = pairPart r c v := by
    simp [pairPart,blocks₂,pair_eq x r hr]
  have ht : triPart r c (blocksT x v) = triPart r c v := by
    simp [triPart,blocksT,triple_eq x r _ hr,pair_eq x r hr]
  have hq : quadPart r c (blocks₄ x v) = quadPart r c v := by
    simp [quadPart,blocks₄,quad_eq x r _ hr]
  rw [hp,ht,hq]
  unfold scalarAt Moments.eval pairPart triPart quadPart tripleBit quadBit
  dsimp
  ring

end Myers.Sampling.Grouped
