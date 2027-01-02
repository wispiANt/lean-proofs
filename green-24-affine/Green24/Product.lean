module

public import Green24.Tree

@[expose] public section

namespace Green24.Cone.Pair

/-- For any one kernel we may drop any one coordinate and take the
product of the other two. Which product works well depends on the cone. -/
inductive Mode where
  | kernel | xy | xu | yu

def bound (m : Mode) (x y : Ray → Int) (p q : Ray) :=
  match m with
  | .kernel => polarized x y Ray.u p q
  | .xy => 2*sym x y p q
  | .xu => 2*sym x Ray.u p q
  | .yu => 2*sym y Ray.u p q

theorem bound_diag {x y : Ray → Int} {p : Ray} {a b u : Nat}
    (m : Mode) (hx : x p = a) (hy : y p = b) (hu : p.u = u) :
    polarized x y Ray.u p p ≤ bound m x y p p := by
  have := (kernel_floor a b u).1
  have l := kernel_product a b u
  have z := kernel_slope a b u
  have r := Nat.le_trans z (Nat.mul_le_mul_right u (Nat.min_le_left _ _))
  have s := Nat.le_trans z (Nat.mul_le_mul_right u (Nat.min_le_right _ _))
  cases m
  · exact Int.le_refl _
  all_goals
    rw [polarized_diag x y Ray.u p hx hy hu]
    simp only [bound,sym,hx,hy,hu,← Int.natCast_mul]
    omega

theorem bound_upper {x y : Ray → Int} (hx : Linear x) (hy : Linear y) (m : Mode) :
    Upper (bound m x y) := by
  cases m
  · exact polarized_upper hx hy Linear.u
  · exact (Bi.symm hx hy).upper.times (by decide : (0:Int) ≤ 2)
  · exact (Bi.symm hx Linear.u).upper.times (by decide : (0:Int) ≤ 2)
  · exact (Bi.symm hy Linear.u).upper.times (by decide : (0:Int) ≤ 2)

theorem sym_bound (m : Mode) (x y : Ray → Int) : Symmetric (bound m x y) := by
  intro p q
  cases m <;> simp only [bound,sym,sym_pol _ _ _ p q,Int.add_comm]

def rowSum (i j k : Mode) (b f g : Ray → Int) (p q : Ray) :=
  bound i Ray.x b p q + bound j Ray.y f p q + bound k Ray.a g p q

theorem row_upper {b f g : Ray → Int} (hb : Linear b) (hf : Linear f) (hg : Linear g)
    (i j k : Mode) : Upper (rowSum i j k b f g) :=
  ((bound_upper Linear.x hb i).plus (bound_upper Linear.y hf j)).plus (bound_upper Linear.a hg k)

def allRows (i j k : Mode) := rowSum i j k (fun r => r.a+r.b)
  (fun r => r.x+r.f) (fun r => r.y+r.g)

def outsideRows (i j k : Mode) := rowSum i j k Ray.b Ray.f Ray.g

theorem all_upper (i j k : Mode) : Upper (allRows i j k) :=
  row_upper (Linear.a.plus Linear.b) (Linear.x.plus Linear.f) (Linear.y.plus Linear.g) i j k

theorem out_upper (i j k : Mode) : Upper (outsideRows i j k) :=
  row_upper Linear.b Linear.f Linear.g i j k

def Valid (p : Ray) := ∃ a x y u, p = rowRay a x y u

theorem all_le {p : Ray} (valid : Valid p) (i j k : Mode) :
    sumG p p ≤ allRows i j k p p := by
  obtain ⟨a,x,y,u,rfl⟩ := valid
  exact Int.add_le_add (Int.add_le_add
    (bound_diag (a:=x.c) (b:=a.mass) (u:=u) i rfl (by simp [rowRay,Cell.mass]) rfl)
    (bound_diag (a:=y.c) (b:=x.mass) (u:=u) j rfl (by simp [rowRay,Cell.mass]) rfl))
    (bound_diag (a:=a.c) (b:=y.mass) (u:=u) k rfl (by simp [rowRay,Cell.mass]) rfl)

theorem out_le {p : Ray} (valid : Valid p) (i j k : Mode) :
    sumW 0 .separate .separate .separate p p ≤ 2048*outsideRows i j k p p := by
  obtain ⟨a,x,y,u,rfl⟩ := valid
  have l := bound_diag (p:=rowRay a x y u) (x:=Ray.x) (y:=Ray.b)
    (a:=x.c) (b:=a.d) (u:=u) i rfl rfl rfl
  have m := bound_diag (p:=rowRay a x y u) (x:=Ray.y) (y:=Ray.f)
    (a:=y.c) (b:=x.d) (u:=u) j rfl rfl rfl
  have r := bound_diag (p:=rowRay a x y u) (x:=Ray.a) (y:=Ray.g)
    (a:=a.c) (b:=y.d) (u:=u) k rfl rfl rfl
  simp only [sumW,quoteSlot,outsideRows,rowSum]
  omega
end Green24.Cone.Pair

namespace Green24.Cone.Pair

inductive Rule where
  | old (s : Strategy)
  | exclude (i j k : Mode)
  | together (i j k : Mode)
  | out (i j k : Mode)

def test (s : Rule) (p q : Ray) : Int :=
  match s with
  | .old w => value true w p q
  | .exclude i j k => 225*allRows i j k p q + (sym Ray.c Ray.d p q - 300*base Ray.m p q)
  | .together i j k => 600*allRows i j k p q + (-1)*cost true p q
  | .out i j k => 600*outsideRows i j k p q + (800*base Ray.c p q-cost true p q)

theorem test_upper (s : Rule) : Upper (test s) := by
  cases s with
  | old w => exact upper_value _ _
  | exclude i j k =>
    exact ((all_upper i j k).times (by decide : (0:Int) ≤ 225)).plus
      (((Bi.symm Linear.c Linear.d).diff ((Bi.base Linear.m).multiple 300)).upper)
  | together i j k =>
    exact ((all_upper i j k).times (by decide : (0:Int) ≤ 600)).plus
      (((Bi.cost true).multiple (-1)).upper)
  | out i j k =>
    exact ((out_upper i j k).times (by decide : (0:Int) ≤ 600)).plus
      ((((Bi.base Linear.c).multiple 800).diff (Bi.cost true)).upper)

theorem test_sym (s : Rule) : Symmetric (test s) := by
  intro p q
  cases s <;> simp only [test,sym_val _ _ p q,allRows,outsideRows,rowSum,
    sym_bound _ _ _ p q,cost,base,sym,Int.add_comm,Int.mul_comm]

theorem test_pos {p : Ray} (v : Valid p) (h : ¬Covered true p) (s : Rule) :
    0 < test s p p := by
  have pos (w : Strategy) : 0 < value true w p p :=
    Int.lt_of_not_ge fun e => h ⟨w,e⟩
  cases s with
  | old w => exact pos w
  | exclude i j k =>
    have a := pos .excluded
    have b := all_le v i j k
    simp only [value,test] at a ⊢
    omega
  | together i j k =>
    have a := pos .joint
    have b := all_le v i j k
    simp only [value,test] at a ⊢
    omega
  | out i j k =>
    have a := pos (.weighted 0 .separate .separate .separate)
    have b := out_le v i j k
    simp only [value,test,Fin.val_zero,Int.natCast_zero] at a ⊢
    omega

end Green24.Cone.Pair
