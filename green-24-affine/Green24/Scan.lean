module

public import Green24.Box
public import Green24.Dual
public import Green24.RunChain

@[expose] public section

namespace Green24.Run

def Heavy (p : Bool) (c d u x y a b f g : Nat) := ∀ n ∈ weights,
  bill p c d ≤ base p c d u+rent p x y a b f g +
    8*((integerPrice x a b u n+integerPrice y x f u n+integerPrice a y g u n+
      (32-n)*allowance c u)/32)

theorem locate {p : Bool} {c d u x y a b f g : Nat}
    (h : Box p c d u x y a) (k : Candidate p c d u x y a b f g)
    (low : 2*d ≤ c+u) (high : 2*u+d ≤ 2*c)
    (cut : u+d ≤ c ∨ (d ≤ 3 ∧ u+d ≤ c+1))
    (v : Verified d c) (heavy : Heavy p c d u x y a b f g) :
    exception p c d x y u b f = true := by
  obtain ⟨t,ok⟩ := v p
  have l : max 1 (2*d-c) ≤ u := by have := h.up; omega
  have r : u ≤ min (c-(d+1)/2) (c+(if d ≤ 3 then 1 else 0)-d) := by split <;> omega
  unfold scan at ok
  have w := every_ok ok (Nat.sub_le_sub_right r (max 1 (2*d-c)))
  rw [Nat.add_sub_of_le l] at w
  obtain ⟨z,lx,rx⟩ := h.xrange
  unfold widthTest at w
  dsimp only at w
  rw [if_pos ⟨h.enough,z,Nat.le_trans lx rx⟩] at w
  have line := every_ok w (Nat.sub_le_sub_right rx (firstX p c d u))
  rw [Nat.add_sub_of_le lx] at line
  obtain ⟨ly,ry⟩ := h.yrange
  unfold lineTest at line
  dsimp only at line
  rw [if_pos (Nat.le_trans ly ry)] at line
  have cell := every_ok line (Nat.sub_le_sub_right ry (firstY p c d u x))
  have ca := k.ca
  have db := k.db
  have pos := k.pos
  have eq : c-x-y=a := by omega
  rw [Nat.add_sub_of_le ly] at cell
  unfold cellTest at cell
  dsimp only at cell
  rw [eq,if_pos h.mix] at cell
  split at cell
  case isFalse => exact (price_false k cell).elim
  have row := every_ok cell (show b-1 ≤ d-1 by omega)
  rw [show b-1+1=b by omega] at row
  have test := every_ok row (show f ≤ d-b by omega)
  simp only [exactTest,eq,show d-b-f=g by omega,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true] at test
  have i := k.inside
  have o := k.outside
  have s := k.floor
  unfold rent triples at i
  unfold triples at s
  unfold rent externalSum at o
  rcases test with (((t|t)|t)|t)|⟨n,hn,t⟩
  · omega
  · omega
  · omega
  · exact t
  specialize heavy n hn
  unfold rent at heavy
  omega

end Green24.Run
