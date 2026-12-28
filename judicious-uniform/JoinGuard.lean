module

public import JoinRow
public import TerminalProduct

@[expose] public section

open Set TwoColours
namespace AllColours.Bounded.Grid

def guard (G : Grid) (f : ℕ) : Bool :=
  decide (2 < G.n) && decide (0 < G.mass) && decide (0 < f) &&
  decide (G.q = f^2) && decide (G.x 0 = 0) &&
  decide (G.x (G.n-1) = 0) && decide (G.q ≤ 5*G.o (G.n-1)) &&
  decide (G.o (G.n-1)+G.suffix 0 ≤ G.cap)

structure Guard (G : Grid) (f : ℕ) : Prop where
  size : 2 < G.n
  mass : 0 < (G.mass:ℝ)
  fp : 0 < (f:ℝ)
  scale : (G.q:ℝ) = (f:ℝ)^2
  left : G.x 0 = 0
  right : G.x (G.n-1) = 0
  tail : G.q ≤ 5*G.o (G.n-1)
  cap : G.o (G.n-1)+G.suffix 0 ≤ G.cap

variable {G : Grid} {f : ℕ}

lemma of_guard (ok : G.guard f) : G.Guard f := by
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at ok
  obtain ⟨h,m,p,q,x,y,t,c⟩ := ok
  exact ⟨h,by exact_mod_cast m,by exact_mod_cast p,by exact_mod_cast q,x,y,t,c⟩

lemma Guard.qp (g : G.Guard f) : 0 < (G.q:ℝ) := g.scale.symm ▸ sq_pos_of_pos g.fp

lemma Guard.tail_cost (g : G.Guard f) (j : ℕ) : 1/5 ≤ G.table.early (G.n-1) j := by
  simp only [table,cost,g.right,zero_mul,add_zero]
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 5) g.qp,one_mul,mul_comm]
  exact_mod_cast g.tail

lemma Guard.inside (g : G.Guard f) (ok : G.check) {j t s : ℕ} (hj : j < G.n)
    (ht : t < G.n) (hs : s ≤ j) (hz : 0 < G.table.residual G.limit j t s) :
    0 < s ∧ s < G.n-1 := by
  have he := gap ok g.qp ht (Nat.zero_le t) j s
  have hx : G.room 0 < G.cost s j := by
    have h := sub_pos.mp ((div_pos_iff_of_pos_right g.qp).mp (hz.trans_le he))
    exact_mod_cast h
  have h1 : s ≠ 0 := by
    intro e
    subst s
    have h := (spec ok (by omega : 0 < G.n)).2.2.2.1
    simp only [room,cost,g.left,zero_mul,add_zero] at hx h
    omega
  have h2 : s ≠ G.n-1 := by
    intro e
    subst s
    simp only [room,cost,g.right,zero_mul,add_zero] at hx
    have := g.cap
    omega
  omega

end AllColours.Bounded.Grid
