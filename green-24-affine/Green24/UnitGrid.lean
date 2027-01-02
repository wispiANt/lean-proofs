module

public import Green24.UnitTest

@[expose] public section

namespace Green24.Unit
def Grids := ∀ p c, 14 ≤ c → c ≤ (if p=true then 164 else 30) → grid p c = true

theorem limit {p : Bool} {c x y u D : Nat}
    (big : 14 ≤ c) (pos : 0 < u) (slope : 2*(c+1) ≤ 3*(x+min x y+y)+u)
    (t : band p c x y u D) (l : line p c x y u D) :
    c ≤ (if p then 164 else 30) ∧ u ≤ (if p then (4*c+16)/7 else 5) ∧
    u-(if p then 1 else 5) ≤ x ∧ x-(u-(if p then 1 else 5)) ≤ (if p then 3 else 7) ∧
    D ≤ (if p then 1 else 5) ∧ y ≤ top p c x u D ∧
    top p c x u D-y ≤ (if p then 2 else 4) := by
  cases p <;> simp only [band,line,top,if_true,if_false,Bool.false_eq_true] at * <;> omega

variable {p : Bool} {c x y u D M i j l v N k : Nat}

theorem reject_pair (ok : reject c x y u M v = true)
    (first : Reach c x y u i j l M)
    (q : Feasible c y x v N) (second : Reach c y x v j i k N)
    (xi : i ≤ x) (yj : j ≤ y) (lu : l ≤ u) (kv : k ≤ v) :
    M+N+H (c+1-u)+H (c+1-v)+(H c+2+(c-x-y)) ≤ (c+1)*(c+1) := by
  by_cases h : M+N+H (c+1-u)+H (c+1-v)+(H c+2+(c-x-y)) ≤ (c+1)*(c+1)
  · exact h
  let t := (c+1)*(c+1)+1-(M+H (c+1-u)+H (c+1-v)+(H c+2+(c-x-y)))
  have tn : t ≤ N := by unfold t; omega
  obtain ⟨a,_,b,d,e,f⟩ := q
  have smallerMix : mixOK c y x v (gross c y v-t) := by
    intro z
    have := f z
    have := Nat.mul_le_mul_left (4*max y v) (Nat.sub_le_sub_left tn (gross c y v))
    omega
  unfold reject at ok
  dsimp only at ok
  rw [if_pos (show 0 < v ∧ 2*(c+1) ≤ 3*(y+min y x+x)+v ∧
    t ≤ gross c y v ∧ t ≤ cap c y x v ∧ mixOK c y x v (gross c y v-t)
    from ⟨a,b,by omega,by omega,smallerMix⟩)] at ok
  have passed := every_ok (every_ok ok xi) yj
  rcases Bool.or_eq_true_iff.mp passed with r|r
  · exact False.elim (blocked r lu first)
  exact False.elim (blocked r kv ⟨Nat.le_trans tn second.1,Nat.le_trans tn second.2⟩)

theorem test_ok (checks : Grids)
    (big : 14 ≤ c) (pos : 0 < u) (slope : 2*(c+1) ≤ 3*(x+min x y+y)+u)
    (t : band p c x y u D) (lineOK : line p c x y u D) :
    test p c x y u D = true := by
  obtain ⟨hi,uw,xl,xh,dh,yl,yh⟩ := limit big pos slope t lineOK
  have atU := every_ok (checks p c big hi) uw
  have atX := every_ok atU xh
  rw [Nat.add_sub_of_le xl] at atX
  have atD := every_ok atX dh
  have ly : line p c x (top p c x u D) u D := by
    cases p <;> simp only [line,if_true,Bool.false_eq_true,if_false] at lineOK ⊢ <;> omega
  rw [if_pos ly] at atD
  have atY := every_ok atD yh
  rw [Nat.sub_sub_self yl] at atY
  exact atY

theorem surcharge (checks : Grids) (big : 14 ≤ c) (sum : x+y ≤ c) (f : Feasible c x y u M)
    (bad : ¬ charge p c (c-x-y) x y u M) :
    p=true ∧ every c (reject c x y u M) = true := by
  obtain ⟨pos,width,slope,d,e,g⟩ := f
  let D := gross c x u-M
  have defD : M+D=min x u+allowance c u := by unfold D gross at *; omega
  have b := floor_band (by omega : c-x-y+x+y=c) width defD bad
  have ⟨z,w⟩ := shape big pos slope b
  have ker : kernel y x u ≤ kernel x y u := by
    unfold kernel
    rw [show depth y x u=depth x y u by unfold depth smaller; omega]
    dsimp only
    rw [Nat.mul_comm (y-depth x y u)]
    exact Nat.le_refl _
  have l := straight (D:=D) p pos width ker w (g z)
  have ok := test_ok checks big pos slope b l
  unfold test at ok
  dsimp only at ok
  rw [show gross c x u-D=M by unfold D; omega,if_pos ⟨pos,sum,slope,b,l,bad,d,g⟩] at ok
  exact Bool.and_eq_true_iff.mp ok

end Green24.Unit
