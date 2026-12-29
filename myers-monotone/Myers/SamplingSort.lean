module

public import Myers.SamplingScore

@[expose] public section

open Finset
namespace Myers.Sampling

/-! Sorting networks for the four role layouts. In a conditional expectation
we may reorder roots, or each of the two independent groups separately.
The networks only need to respect pullback. Their actual multiplicities
on the assignments are checked independently. -/
variable {V W : Type*} (x y : Rel V)

def sort2 (a b : V) : Pair V := if x a b then (a,b) else (b,a)

def sort3 (a b c : V) : Triple V :=
  let u := sort2 x a b
  let v := sort2 x u.2 c
  let w := sort2 x u.1 v.1
  (w.1,w.2,v.2)

def sort4 (a b c d : V) : Quad V :=
  let u := sort3 x a b c
  let v := sort2 x u.2.2 d
  let w := sort2 x u.2.1 v.1
  let z := sort2 x u.1 w.1
  (z.1,z.2,w.2,v.2)

def blocks₀ (v : Draw V) : Draw V :=
  noRoots V ((), sort3 x (v 0) (v 1) (v 2), sort3 x (v 3) (v 4) (v 5))
def blocks₂ (v : Draw V) : Draw V :=
  let a := sort2 x (v 0) (v 1)
  let b := sort2 x (v 2) (v 3)
  let c := sort2 x (v 4) (v 5)
  ![a.1,a.2,b.1,b.2,c.1,c.2]
def blocks₄ (v : Draw V) : Draw V :=
  let a := sort4 x (v 0) (v 1) (v 2) (v 3)
  ![a.1,a.2.1,a.2.2.1,a.2.2.2,v 4,v 5]
def blocksE (v : Draw V) : Draw V :=
  let a := sort4 x (v 2) (v 3) (v 4) (v 5)
  ![v 0,v 1,a.1,a.2.1,a.2.2.1,a.2.2.2]

variable (f : W → V)

theorem sort2_fst (a b : W) :
    f (sort2 (fun i j => x (f i) (f j)) a b).1 = (sort2 x (f a) (f b)).1 := by
  unfold sort2; split <;> rfl

theorem sort2_snd (a b : W) :
    f (sort2 (fun i j => x (f i) (f j)) a b).2 = (sort2 x (f a) (f b)).2 := by
  unfold sort2; split <;> rfl

theorem pull₀ (v : Draw W) :
    f ∘ blocks₀ (fun i j => x (f i) (f j)) v = blocks₀ x (f ∘ v) := by
  funext i
  fin_cases i <;> simp [blocks₀,noRoots,sort3,sort2_fst,sort2_snd]

theorem pull₂ (v : Draw W) :
    f ∘ blocks₂ (fun i j => x (f i) (f j)) v = blocks₂ x (f ∘ v) := by
  funext i
  fin_cases i <;> simp [blocks₂,sort2_fst,sort2_snd]

theorem pull₄ (v : Draw W) :
    f ∘ blocks₄ (fun i j => x (f i) (f j)) v = blocks₄ x (f ∘ v) := by
  funext i
  fin_cases i <;> simp [blocks₄,sort4,sort3,sort2_fst,sort2_snd]

theorem pullE (v : Draw W) :
    f ∘ blocksE (fun i j => x (f i) (f j)) v = blocksE x (f ∘ v) := by
  funext i
  fin_cases i <;> simp [blocksE,sort4,sort3,sort2_fst,sort2_snd]

end Myers.Sampling
