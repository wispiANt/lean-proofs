module

public import Four.CertLDL

@[expose] public section

open Matrix Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder

namespace UI4.Small.Cert
abbrev Word := List ℕ
abbrev Poly := List (ℤ × Word)

def one : Poly := [(1,[])]
def letter (a : ℕ) : Poly := [(1,[a])]
def scale (c : ℤ) (x : Poly) := x.map (fun (t,w) => (c*t,w))
def sub (x y : Poly) := x ++ scale (-1) y
def mul (x y : Poly) := x.flatMap fun (t,w) => y.map fun (u,v) => (t*u,w++v)
def adj (x : Poly) := x.map fun (t,w) => (t,w.reverse)

inductive Local where
  | id
  | b (i : ℕ)
  | h (i : ℕ)
  | u (i : ℕ)
  | v (i : ℕ)
  | w (i : ℕ)
  | k (i : ℕ)
deriving DecidableEq, Repr

def X (i : ℕ) := letter (4*i) ++ letter (4*i+1)
def D (i : ℕ) := letter (4*i+2) ++ letter (4*i+3)

def localPoly : Local → Poly
  | .id => one
  | .b i => letter (4*i)
  | .h i => letter (4*i+1)
  | .u i => letter (4*i+2)
  | .v i => letter (4*i+3)
  | .w i => sub (X i) (D i)
  | .k i => sub one (letter (4*i))

structure Block where
  left : Local
  right : Local
  basis : List Poly
  g : LDL.Table

def Block.ok (g : Block) : Bool := LDL.positive g.basis.length 1 g.g

def mix : LDL.Row → List Poly → Poly
  | t::ts, x::xs => scale t x ++ mix ts xs
  | _, _ => []

def contribution (l r : Poly) : LDL.Table → List Poly → Poly
  | (p::t)::g, x::xs =>
    mul (mul (mul l (adj x)) r) (scale p x ++ scale 2 (mix t xs)) ++ contribution l r g xs
  | _, _ => []

def Block.expansion (g : Block) : Poly :=
  contribution (localPoly g.left) (localPoly g.right) g.g g.basis

noncomputable section
variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Mat m ℂ
variable (s : ℕ → Slot m ℂ 1)

def atom (a : ℕ) : M := match a%4 with
  | 0 => (s (a/4)).B
  | 1 => (s (a/4)).h
  | 2 => (s (a/4)).u
  | _ => (s (a/4)).v

def word (w : Word) : M := (w.map (atom s)).prod

def eval (f : Poly) : M := (f.map fun (c,w) => (c:ℝ) • word s w).sum

lemma eval_add (x y : Poly) : eval s (x++y) = eval s x + eval s y := by
  simp [eval]

lemma eval_scale (c : ℤ) (x : Poly) : eval s (scale c x) = (c:ℝ) • eval s x := by
  induction x with
  | nil => simp [eval,scale]
  | cons a x ih =>
    obtain ⟨u,w⟩ := a
    simp only [scale,eval,List.map_cons,List.sum_cons,Int.cast_mul,smul_add,smul_smul] at *
    rw [ih]

lemma eval_sub (x y : Poly) : eval s (sub x y) = eval s x - eval s y := by
  simp [sub,eval_add,eval_scale,sub_eq_add_neg]

lemma eval_mul (x y : Poly) : eval s (mul x y) = eval s x * eval s y := by
  have f (t : ℤ) (w : Word) : eval s (y.map fun (u,v) => (t*u,w++v)) =
      ((t:ℝ) • word s w) * eval s y := by
    induction y with
    | nil => simp [eval]
    | cons a y ih =>
      obtain ⟨u,v⟩ := a
      have e : word s (w++v) = word s w * word s v := by simp [word]
      simp only [eval,List.map_cons,List.sum_cons,Int.cast_mul,e,Matrix.mul_add] at *
      rw [ih]; simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_comm]
  induction x with
  | nil => simp [eval,mul]
  | cons a x ih =>
    obtain ⟨t,w⟩ := a
    rw [mul,List.flatMap_cons,eval_add,f]
    change _ + eval s (mul x y) = ((t:ℝ) • word s w + eval s x) * _
    rw [ih,Matrix.add_mul]

lemma bpos (i : ℕ) : 0 ≤ (s i).B := (s i).bp

lemma atom_pos (i : ℕ) : 0 ≤ atom s i := by
  unfold atom
  split
  · exact bpos s _
  · exact (s _).hp
  · exact (s _).up
  · exact (s _).vp

lemma adj_word (w : Word) : word s w.reverse = (word s w)ᴴ := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    simp [word,herm (atom_pos s a)] at ih ⊢
    rw [ih]

lemma eval_adj (x : Poly) : eval s (adj x) = (eval s x)ᴴ := by
  induction x with
  | nil => simp [eval,adj]
  | cons a x ih =>
    obtain ⟨t,w⟩ := a
    simp only [adj,eval,List.map_cons,List.sum_cons,conjTranspose_add,conjTranspose_smul,
      star_trivial,adj_word] at *
    rw [ih]

lemma eval_one : eval s one = 1 := by simp [eval,one,word]
lemma eval_b (i : ℕ) : eval s (letter (4*i)) = (s i).B := by
  simp [eval,letter,word,atom]
lemma eval_h (i : ℕ) : eval s (letter (4*i+1)) = (s i).h := by
  simp [eval,letter,word,atom, Nat.mul_add_div (by decide : 0 < 4)]
lemma eval_u (i : ℕ) : eval s (letter (4*i+2)) = (s i).u := by
  simp [eval,letter,word,atom, Nat.mul_add_div (by decide : 0 < 4)]
lemma eval_v (i : ℕ) : eval s (letter (4*i+3)) = (s i).v := by
  simp [eval,letter,word,atom, Nat.mul_add_div (by decide : 0 < 4)]

lemma eval_X (i : ℕ) : eval s (X i) = (s i).X := by rw [X,eval_add,eval_b,eval_h]; rfl
lemma eval_D (i : ℕ) : eval s (D i) = (s i).D := by rw [D,eval_add,eval_u,eval_v]; rfl

lemma local_pos (l : Local) : 0 ≤ eval s (localPoly l) := by
  cases l with
  | id => rw [localPoly,eval_one]; exact PosSemidef.one.nonneg
  | b i => rw [localPoly,eval_b]; exact (s i).bp
  | h i => rw [localPoly,eval_h]; exact (s i).hp
  | u i => rw [localPoly,eval_u]; exact (s i).up
  | v i => rw [localPoly,eval_v]; exact (s i).vp
  | w i => rw [localPoly,eval_sub,eval_X,eval_D]; exact (s i).wp
  | k i => rw [localPoly,eval_sub,eval_one,eval_b,Slot.B,one_smul,sub_sub_cancel]; exact (s i).kp

def image (l r x : Poly) : M :=
  CFC.sqrt (eval s r) * eval s x * CFC.sqrt (eval s l)

lemma image_pair (l r x y : Poly) (hl : 0 ≤ eval s l) (hr : 0 ≤ eval s r) :
    LDL.pair (image s l r x) (image s l r y) =
    tr (eval s l * (eval s x)ᴴ * eval s r * eval s y) := by
  simp only [LDL.pair,image,conjTranspose_mul,herm (CFC.sqrt_nonneg (eval s l)),herm (CFC.sqrt_nonneg (eval s r)),Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt (eval s r)) (CFC.sqrt (eval s r)),
    CFC.sqrt_mul_sqrt_self _ hr]
  simp only [← Matrix.mul_assoc]
  rw [cyc]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt (eval s l)) (CFC.sqrt (eval s l)),
    CFC.sqrt_mul_sqrt_self _ hl]

lemma image_add (l r x y : Poly) :
    image s l r (x++y) = image s l r x + image s l r y := by
  simp only [image,eval_add,Matrix.mul_add,Matrix.add_mul]

lemma image_scale (l r : Poly) (c : ℤ) (x : Poly) :
    image s l r (scale c x) = (c:ℝ) • image s l r x := by
  simp only [image,eval_scale,Matrix.mul_smul,Matrix.smul_mul]

lemma image_mix (l r : Poly) (t : LDL.Row) (xs : List Poly) :
    image s l r (mix t xs) = LDL.mix t (xs.map (image s l r)) := by
  induction t generalizing xs with
  | nil => simp [mix,LDL.mix,image,eval]
  | cons a t ih =>
    cases xs with
    | nil => simp [mix,LDL.mix,image,eval]
    | cons x xs =>
      rw [mix,List.map_cons,LDL.mix,image_add,image_scale,ih]

lemma expansion_eq (l r : Poly) (hl : 0 ≤ eval s l) (hr : 0 ≤ eval s r)
    (g : LDL.Table) (xs : List Poly) :
    tr (eval s (contribution l r g xs)) = LDL.energy g (xs.map (image s l r)) := by
  induction g generalizing xs with
  | nil => simp [contribution,eval,LDL.energy,tr]
  | cons row g ih =>
    cases row with
    | nil => simp [contribution,eval,LDL.energy,tr]
    | cons p t =>
      cases xs with
      | nil => simp [contribution,eval,LDL.energy,tr]
      | cons x xs =>
        rw [contribution,eval_add,tr_add,ih,List.map_cons,LDL.energy,eval_mul,eval_mul,
          eval_mul,eval_adj,← image_pair s _ _ _ _ hl hr,image_add,image_scale,image_scale,
          image_mix,LDL.pair_comm,LDL.pair_add,LDL.pair_smul,LDL.pair_smul,Int.cast_ofNat]

theorem nonneg (g : Block) (hg : g.ok = true) :
    0 ≤ tr (eval s g.expansion) ∧
      (tr (eval s g.expansion) = 0 → ∀ x ∈ g.basis,
        eval s (localPoly g.right) * eval s x * eval s (localPoly g.left) = 0) := by
  rw [Block.expansion,expansion_eq s _ _ (local_pos s _) (local_pos s _)]
  have k := LDL.strict (xs := g.basis.map (image s (localPoly g.left) (localPoly g.right)))
    (g := g.g) (by decide : (0:ℤ)<1) (by rw [List.length_map]; exact hg)
  refine ⟨k.1,fun h x hx => ?_⟩
  have z := k.2 h _ (List.mem_map_of_mem hx)
  unfold image at z
  let L := eval s (localPoly g.left)
  let R := eval s (localPoly g.right)
  have e := congrArg (fun y => CFC.sqrt R * y * CFC.sqrt L) z
  change CFC.sqrt R * (CFC.sqrt R * eval s x * CFC.sqrt L) * CFC.sqrt L =
      CFC.sqrt R * 0 * CFC.sqrt L at e
  simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc] at e
  rw [← Matrix.mul_assoc (CFC.sqrt R) (CFC.sqrt R),
    CFC.sqrt_mul_sqrt_self _ (show 0 ≤ R from local_pos s _),
    CFC.sqrt_mul_sqrt_self _ (show 0 ≤ L from local_pos s _)] at e
  rw [Matrix.mul_assoc]; exact e

end
end UI4.Small.Cert
