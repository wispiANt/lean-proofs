module

public import Four.Symmetry

@[expose] public section

open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small.Cert.Fast
variable {n r : ℕ} [NeZero n] [NeZero r] {m : Type*} [Fintype m] [DecidableEq m]
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false

namespace Diff

/-- Differences of marked-point sums are antisymmetric under a reflection
exchanging the two marks. The pairs give stabilizer actions and their inverses. -/
def reflection (n r : ℕ) := if n == 4 then 1 else 8*(r-1)+1
abbrev Moves := List (ℕ × ℕ)

def moves (n : ℕ) (x : Poly) : Moves :=
  if x.any (fun t => t.2.any fun a => 8 ≤ a) then
    match n with
    | 4 => [(0,0),(24,32),(32,24)]
    | 5 => [(0,0),(8,16),(16,8),(24,24)]
    | 7 => [(0,0),(8,24),(16,32),(24,8),(32,16),(40,40)]
    | _ => []
  else []

def mark (n : ℕ) (x : Poly) : Poly :=
  let b := !(moves n x).isEmpty
  adj (x.filter (fun t =>
    let z := t.2.map (·/4)
    if b then z == [0,2] || z == [2,0]
    else z.contains 0 && (!(z.contains 1) || z.head? == some 0)))

def shiftP (A : Autos n r) (k : ℕ) (x : Poly) := rename (act A k) x

def spread (A : Autos n r) (f : ℕ × ℕ → ℕ) (x : Poly) : Moves → Poly
  | [] => []
  | g::gs => shiftP A (f g) x ++ spread A f x gs

def leftP (A : Autos n r) (gs : Moves) (x : Poly) :=
  if gs.isEmpty then x else spread A Prod.fst x gs

def rightP (A : Autos n r) (gs : Moves) (x : Poly) :=
  if gs.isEmpty then x else sort (spread A Prod.snd x gs)

def leftWord (x : Poly) := mul (mul one (adj x)) one
def inv (A : Autos n r) (x : Poly) (g : ℕ × ℕ) :=
  sort (shiftP A g.2 (shiftP A g.1 x)) == sort x

def check (A : Autos n r) (x : Poly) :=
  let u := mark n x
  let v := leftP A (moves n x) u
  let τ := reflection n r
  (moves n x).all (inv A u) &&
    sort (leftWord x) == sort (sub v (shiftP A τ v)) &&
    sort (shiftP A τ x) == sort (scale (-1) x)

def rows (A : Autos n r) : LDL.Table → List Poly → List Poly
  | (p::t)::g, x::xs =>
    let f := rightP A (moves n x)
    mul (scale 2 (mark n x)) (scale p (f x) ++ scale 2 (mix t (xs.map f))) :: rows A g xs
  | _, _ => []

noncomputable section
variable (A : Autos n r) (s : Fin n → Slot m ℂ 1)

def pair (x y : Poly) := A.avg s (mul x y)

lemma pair_left (x y : Poly) :
    pair A s x y = value (fun u => value (fun v => A.weight s (u ++ v)) y) x := by
  rw [pair,A.avg_value,val_mul]

lemma pair_right (x y : Poly) :
    pair A s x y = value (fun v => value (fun u => A.weight s (v ++ u)) x) y := by
  rw [← pair_left]
  simp only [pair,Autos.avg,eval_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => cyc _ _

lemma perm (h : A.Valid) (k : ℕ) (x y : Poly) :
    pair A s (shiftP A k x) (shiftP A k y) = pair A s x y := by
  have e (u v : Word) : A.weight s (act A k u ++ act A k v) = A.weight s (u ++ v) := by
    rw [act,act,← List.map_append,A.map_weight s h]
  simp [pair_left,shiftP,rename,value,Function.comp_def,e]

lemma equal {x y : Poly} (g : (sort x == sort y) = true) (F : Word → ℝ) :
    value F x = value F y := by
  have b := congrArg (value F) (beq_iff_eq.mp g)
  simpa only [sort,val_sort_aux] using b

lemma spread_eq (h : A.Valid) {x : Poly} (y : Poly) {gs : Moves}
    (g : gs.all (inv A x) = true) :
    pair A s (spread A Prod.fst x gs) y = pair A s x (spread A Prod.snd y gs) := by
  induction gs with
  | nil => rw [spread,spread,pair_left,pair_right A s x]; rfl
  | cons a gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at g
    have e : pair A s (shiftP A a.1 x) y = pair A s x (shiftP A a.2 y) := by
      rw [← perm A s h a.2,pair_left,equal g.1,pair_left]
    rw [spread,spread,pair_left,val_append,← pair_left,← pair_left,
      pair_right A s x,val_append,← pair_right,← pair_right,e,ih g.2]

lemma corrected (h : A.Valid) {x : Poly} (y : Poly) {gs : Moves}
    (g : gs.all (inv A x) = true) :
    pair A s (leftP A gs x) y = pair A s x (rightP A gs y) := by
  unfold leftP rightP
  split
  · rfl
  · rw [spread_eq A s h y g,pair_right,pair_right,sort,val_sort_aux]

lemma shrink (h : A.Valid) {x y : Poly} (a : check A x = true) (b : check A y = true) :
    pair A s (leftWord x) y = pair A s (scale 2 (mark n x)) (rightP A (moves n x) y) := by
  simp only [check,Bool.and_eq_true] at a b
  let v := leftP A (moves n x) (mark n x)
  let τ := reflection n r
  have p : pair A s v y = -pair A s (shiftP A τ v) y := by
    rw [← perm A s h τ,pair_right,equal b.2,value_scale,pair_right]
    norm_num
  rw [pair_left,equal a.1.2,sub,val_append,value_scale,
    ← pair_left,← pair_left,pair_left A s (scale 2 _),value_scale,← pair_left,
    ← corrected A s h _ a.1.1]
  change pair A s v y + ((-1:ℤ):ℝ) * pair A s (shiftP A τ v) y = ((2:ℤ):ℝ) * pair A s v y
  rw [p]
  ring

lemma pair_sum (x y z : Poly) :
    pair A s x (y++z) = pair A s x y + pair A s x z := by
  simp only [pair_right,val_append]

lemma pair_scale (x y : Poly) (c : ℤ) :
    pair A s x (scale c y) = c * pair A s x y := by
  simp only [pair_right,value_scale]

lemma mixed (h : A.Valid) {x : Poly} (a : check A x = true) (t : LDL.Row) (xs : List Poly)
    (ok : xs.all (check A) = true) :
    pair A s (leftWord x) (mix t xs) =
    pair A s (scale 2 (mark n x)) (mix t (xs.map (rightP A (moves n x)))) := by
  induction t generalizing xs with
  | nil => simp [mix,pair_right,value]
  | cons c t ih =>
    cases xs with
    | nil => simp [mix,pair_right,value]
    | cons y ys =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      rw [mix,List.map_cons,mix,pair_sum,pair_scale,pair_sum,pair_scale,
        shrink A s h a ok.1,ih ys ok.2]

lemma decompose (h : A.Valid) (g : LDL.Table) (xs : List Poly) (ok : xs.all (check A) = true) :
    A.avg s (contribution one one g xs) = A.avg s (rows A g xs).flatten := by
  induction g generalizing xs with
  | nil => simp [contribution,rows]
  | cons t g ih =>
    cases t with
    | nil => simp [contribution,rows]
    | cons p t =>
      cases xs with
      | nil => simp [contribution,rows]
      | cons x xs =>
        rw [List.all_cons,Bool.and_eq_true] at ok
        rw [contribution,rows,List.flatten_cons,A.avg_add,A.avg_add,ih _ ok.2]
        apply congrArg (· + _)
        change pair A s (leftWord x) _ = pair A s _ _
        rw [pair_sum,pair_sum,pair_scale,pair_scale,pair_scale,pair_scale,
          shrink A s h ok.1 ok.1,mixed A s h ok.1 _ _ ok.2]

end
end Diff

def good2 (A : Autos n r) (g : Block) : Bool :=
  g.left == .id && g.right == .id && g.basis.all (Diff.check A)
def rows2 (A : Autos n r) (g : Block) := Diff.rows A g.g g.basis
def reduced2 (A : Autos n r) (g : Block) := (rows2 A g).flatten
lemma rows2_flatten (A : Autos n r) (g : Block) : (rows2 A g).flatten = reduced2 A g := rfl

lemma avg_reduced2 {A : Autos n r} (s : Fin n → Slot m ℂ 1) (h : A.Valid)
    (g : Block) (ok : good2 A g = true) : A.avg s g.expansion = A.avg s (reduced2 A g) := by
  simp only [good2,Bool.and_eq_true,beq_iff_eq] at ok
  rw [Block.expansion,ok.1.1,ok.1.2]
  exact Diff.decompose A s h _ _ ok.2

end UI4.Small.Cert.Fast
