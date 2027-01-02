module

public import Green24.Unit

@[expose] public section

namespace Green24.Unit

def mixOK (c x y u D : Nat) :=
  2 ≤ max x u → 8*allowance c u ≤ 4*max x u*D+(x+u)*(x+u)+8*(kernel y x u+y*u)

def cap (c x y u : Nat) := kernel x (c-x-y+1) u + kernel y x u + kernel (c-x-y) y u

def gross (c x u : Nat) := allowance c u+min x u

/-- The unique minority point couples the two digits of row x
to the opposite digits of the targets. -/
def opp (x i u l : Nat) := smaller i (u-l)+smaller (x-i) l

def refined (c x y u i j l : Nat) :=
  let a := c-x-y
  smaller (kernel x (a+1) u) (kernel i a l+kernel (x-i) a (u-l)+opp x i u l) +
    smaller (kernel y x u) (kernel j x l+kernel (y-j) x (u-l)) + kernel a y u

def Reach (c x y u i j l M : Nat) :=
  M ≤ allowance c u+opp x i u l ∧ M ≤ refined c x y u i j l

def Feasible (c x y u M : Nat) :=
  0 < u ∧ u ≤ c ∧ 2*(c+1) ≤ 3*(x+min x y+y)+u ∧ M ≤ cap c x y u ∧
  M ≤ gross c x u ∧ mixOK c x y u (gross c x u-M)

def blocks (c x y u i j M : Nat) :=
  let t := M-allowance c u
  let l := t-i
  let r := smaller u (u+(x-i)-t)
  every (r-l) fun p =>
    !(decide (M ≤ allowance c u+opp x i u (l+p)) &&
      decide (M ≤ refined c x y u i j (l+p)))

theorem blocked {c x y u i j M l : Nat} (ok : blocks c x y u i j M = true)
    (hl : l ≤ u) (reach : Reach c x y u i j l M) : False := by
  let t := M-allowance c u
  obtain ⟨a,b⟩ := reach
  have lo : t-i ≤ l := by unfold t; unfold opp at a; simp only [smaller_eq] at a; omega
  have hi : l ≤ smaller u (u+(x-i)-t) := by
    unfold t; rw [smaller_eq]; unfold opp at a; simp only [smaller_eq] at a; omega
  have bad := every_ok ok (Nat.sub_le_sub_right hi (t-i))
  rw [show M-allowance c u-i+(l-(t-i))=l by unfold t at *; omega] at bad
  simp [a,b] at bad

instance (c x y u D : Nat) : Decidable (mixOK c x y u D) := by unfold mixOK; infer_instance
instance (p : Bool) (c a x y u M : Nat) : Decidable (charge p c a x y u M) := by
  unfold charge; dsimp only; split <;> infer_instance
instance (p : Bool) (c x y u D : Nat) : Decidable (band p c x y u D) := by
  unfold band; split <;> infer_instance
instance (p : Bool) (c x y u D : Nat) : Decidable (line p c x y u D) := by
  unfold line; infer_instance

def reject (c x y u M v : Nat) :=
  let m := c+1
  let N := m*m+1-(M+H (m-u)+H (m-v)+(H c+2+(c-x-y)))
  if 0 < v ∧ 2*m ≤ 3*(y+min y x+x)+v ∧ N ≤ gross c y v ∧ N ≤ cap c y x v ∧
      mixOK c y x v (gross c y v-N) then
    every x fun i => every y fun j =>
      blocks c x y u i j M || blocks c y x v j i N
  else true

def test (p : Bool) (c x y u D : Nat) :=
  let M := gross c x u-D
  if 0 < u ∧ x+y ≤ c ∧ 2*(c+1) ≤ 3*(x+min x y+y)+u ∧
    band p c x y u D ∧ line p c x y u D ∧
    ¬charge p c (c-x-y) x y u M ∧ M ≤ cap c x y u ∧ mixOK c x y u D then
    p && every c (reject c x y u M)
  else true

def top (p : Bool) (c x u D : Nat) :=
  if p then (4*c+16-(7*u+15*(x-u)+9*(u-x)+24*D))/9
  else (c+3-(2*u+3*(x-u)+3*D))/3

def row (p : Bool) (c u : Nat) :=
  let lo := u-(if p then 1 else 5)
  every (if p then 3 else 7) fun off =>
    let x := lo+off
    every (if p then 1 else 5) fun D =>
      let y := top p c x u D
      if line p c x y u D then
        every (if p then 2 else 4) fun s => test p c x (y-s) u D
      else true

def grid (p : Bool) (c : Nat) :=
  every (if p then (4*c+16)/7 else 5) (row p c)

end Green24.Unit
