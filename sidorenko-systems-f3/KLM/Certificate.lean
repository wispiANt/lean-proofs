module

public import KLM.Restriction

@[expose] public section

/-! The three-point test. The centered six-fold count is an eigenfunction
for addition of any scaled random difference. All tables are over nine points. -/
noncomputable section
namespace KLM.Test
open Finset

abbrev D := Space 2
def point (r : F) : D := ![if r = 1 then 1 else 0, if r = -1 then 1 else 0]

lemma point_inj : Function.Injective point := by
  have test : ∀ i j, point i 0 = point j 0 → point i 1 = point j 1 → i = j := by decide +kernel
  exact fun i j e => test i j (congrFun e 0) (congrFun e 1)

lemma avgF (f : F → ℚ) : avg f = (f 0 + (f 1 + f (-1))) / 3 := by
  have eq : ∀ f : Fin 3 → ℚ, (∑ i, f i) = f 0 + (f 1 + f 2) := by
    intro g; simp [Fin.sum_univ_succ]
  unfold avg
  rw [← Equiv.sum_comp (ZMod.finEquiv 3).toEquiv f,eq,ZMod.card]
  norm_num
  rfl

def K (t : D) : ℤ := if t 0 = t 1 then if t 0 = 0 then 2 else -1 else 0
def bump (t : D) : ℤ := if t 0 = 0 ∧ t 1 = 0 then 1 else 0
def cob (f : D → ℤ) (t : D) :=
  f (t + point 0) + (f (t + point 1) + f (t + point (-1)))
def walk : ℕ → D → ℤ
  | 0 => bump
  | n+1 => cob (walk n)

lemma coords (t : D) : ![t 0,t 1] = t := by funext i; fin_cases i <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma walk_six (t : D) : walk 6 t = 81 - 9 * K t := by
  have h : ∀ a b : F, walk 6 ![a,b] = 81 - 9*K ![a,b] := by decide +kernel
  simpa only [coords] using h (t 0) (t 1)

lemma walk_step (n : ℕ) (t : D) :
    avg (fun r => (walk n (t + point r) : ℚ) / 3^n) =
      (walk (n+1) t : ℚ) / 3^(n+1) := by
  rw [avgF,walk,cob]
  push_cast
  rw [pow_succ]
  ring

abbrev Six := F × F × F × F × F × F
def sixSum (p : Six) (t : D) :=
  t + point p.1 + point p.2.1 + point p.2.2.1 + point p.2.2.2.1 +
    point p.2.2.2.2.1 + point p.2.2.2.2.2

lemma six (t : D) :
    avg (fun p : Six => (bump (sixSum p t) : ℚ)) = (81 - 9*(K t : ℚ)) / 729 := by
  have base (z : D) : (bump z : ℚ) = (walk 0 z : ℚ) / 3^0 := by simp [walk]
  simp only [avg_prod,sixSum,base]
  simp_rw [walk_step]
  norm_num [walk_six]

def step (c : F) (z : F × F) : D := c • (point z.1 - point z.2)
def lambda (c : F) : ℤ := if c = 0 then 9 else 3

def three (f : F → ℤ) := f 0 + (f 1 + f (-1))
set_option maxRecDepth 4096 in
lemma pair (c : F) (t : D) :
    avg (fun z => (K (t + step c z) : ℚ)) = ((lambda c : ℚ)/9) * K t := by
  have table : ∀ c a b : F, three (fun i => three (fun j => K (![a,b] + step c (i,j)))) =
      lambda c * K ![a,b] := by decide +kernel
  have h := congrArg (Int.cast : ℤ → ℚ) (table c (t 0) (t 1))
  simp only [coords,three,Int.cast_add,Int.cast_mul] at h
  rw [avg_prod]
  simp only [avgF]
  linarith

variable {I : Type} [Fintype I] [DecidableEq I]
def offset (s : Finset I) (c : I → F) (z : I → F × F) : D := ∑ i ∈ s, step (c i) (z i)

lemma positive (s : Finset I) (c : I → F) :
    0 < avg (fun z => (K (offset s c z) : ℚ)) := by
  induction s using Finset.induction_on with
  | empty => simp [offset,K]
  | @insert i s hi ih =>
    let f (z : I → F × F) := (K (offset (insert i s) c z) : ℚ)
    let d (v : F × F) (j : I) := if j = i then v else 0
    have h (z : I → F × F) (v : F × F) :
        f (d v + z) = K (offset s c z + step (c i) (v + z i)) := by
      have eq : offset s c (d v + z) = offset s c z := by
        apply sum_congr rfl; intro j hj
        simp [d,show j ≠ i from fun h => hi (h ▸ hj)]
      unfold f
      rw [offset,sum_insert hi,add_comm]
      change (K (offset s c (d v + z) + _) : ℚ) = _
      rw [eq]; simp [d]
    have eq (z : I → F × F) :
        avg (fun v => f (d v + z)) = (lambda (c i) : ℚ)/9 * K (offset s c z) := by
      simp_rw [h]
      exact (avg_equiv (Equiv.addRight (z i))
        (fun v => (K (offset s c z + step (c i) v) : ℚ))).trans (pair _ _)
    have id := avg_comm (fun v z => f (d v + z))
    simp_rw [shift f,avg_const,eq,avg_left] at id
    change 0 < avg f
    rw [id]
    exact mul_pos (by unfold lambda; split <;> norm_num) ih

lemma fails (c : I → F) :
    avg (fun z => avg (fun p : Six => (bump (sixSum p (offset univ c z)) : ℚ))) < 1/9 := by
  simp_rw [six, div_eq_mul_inv,avg_right,avg_sub,avg_const,avg_left]
  linarith [positive univ c]

end KLM.Test
