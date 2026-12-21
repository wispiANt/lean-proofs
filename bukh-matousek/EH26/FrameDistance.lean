module

public import EH26.FrameInterval

@[expose] public section

/-! Touching increments on a homogeneous sequence are separated
by every positive integer factor. No Archimedean assumption is used. -/
namespace EH26.Frame
open Lean.Grind Std NatModule OrderedAdd

variable {G I : Type} [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
    [OrderedAdd G] [LE I] [LT I] [LawfulOrderLT I] [IsLinearOrder I]

/-- The arguments represent positive magnitudes. -/
def Tiny (a b : G) : Prop := ∀ n : Nat, n • a < b
def Bounded (a b : G) : Prop := ∃ n : Nat, a ≤ n • b
def Comparable (a b : G) : Prop := Bounded a b ∧ Bounded b a

theorem tiny_iff (a b : G) : Tiny a b ↔ ¬Bounded b a := by
  constructor
  · rintro h ⟨n,hn⟩
    exact Preorder.not_ge_of_lt (h n) hn
  intro h n
  have e : ¬ b ≤ n • a := fun e => h ⟨n,e⟩
  grind

omit [LE G] [LawfulOrderLT G] [IsLinearOrder G] [OrderedAdd G] in
theorem tiny_lt {a b : G} (h : Tiny a b) : a < b := by
  simpa only [NatModule.one_nsmul] using h 1

/-- The function D is the magnitude of a fixed nonzero row increment.
Only the touching triple comparisons by integer factors are needed. -/
structure Distance (D : I → I → G) : Prop where
  dense : Dense I
  pos : ∀ i j, i < j → 0 < D i j
  add : ∀ i j k, i < j → j < k → D i k = D i j + D j k
  forward : ∀ i j k, i < j → j < k → ∀ n : Nat, D i j ≤ n • D j k →
    ∀ x y z, x < y → y < z → D x y ≤ n • D y z
  backward : ∀ i j k, i < j → j < k → ∀ n : Nat, D j k ≤ n • D i j →
    ∀ x y z, x < y → y < z → D y z ≤ n • D x y

namespace Distance
variable {D : I → I → G}

theorem repeat_bound (h : Distance D) {x y z : I} (xy : x < y) (yz : y < z)
    (n : Nat) (bound : D y z ≤ n • D x y) (l : Nat) :
    l • D y z ≤ n • D x y := by
  induction l generalizing x with
  | zero =>
    rw [NatModule.zero_nsmul]
    exact le_trans (Preorder.le_of_lt (h.pos _ _ yz)) bound
  | succ l ih =>
    obtain ⟨a,xa,ay⟩ := h.dense _ _ xy
    have first : D y z ≤ n • D x a := by
      have large := h.backward _ _ _ xy yz n bound x a z xa (Preorder.lt_trans ay yz)
      have eq := h.add _ _ _ ay yz
      have pos := h.pos _ _ ay
      grind
    have rest := ih ay (h.backward _ _ _ xy yz n bound a y z ay yz)
    rw [h.add _ _ _ xa ay,NatModule.nsmul_add,Nat.add_comm,NatModule.add_nsmul,
      NatModule.one_nsmul]
    exact OrderedAdd.add_le_add first rest

theorem separated (h : Distance D) {x y z : I} (xy : x < y) (yz : y < z) :
    ¬Comparable (D x y) (D y z) := by
  rintro ⟨⟨m,up⟩,⟨n,low⟩⟩
  have final := le_trans (h.repeat_bound xy yz n low (n*m+1))
    (OrderedAdd.nsmul_le_nsmul (k:=n) up)
  rw [NatModule.add_nsmul,NatModule.one_nsmul,NatModule.mul_nsmul] at final
  have := h.pos _ _ yz
  grind

def Rising (D : I → I → G) : Prop := ∀ x y z, x < y → y < z → Tiny (D x y) (D y z)
def Falling (D : I → I → G) : Prop := ∀ x y z, x < y → y < z → Tiny (D y z) (D x y)

theorem direction (h : Distance D) : Rising D ∨ Falling D := by
  by_cases rise : Rising D
  · exact Or.inl rise
  right
  unfold Rising at rise
  simp only [Classical.not_forall] at rise
  obtain ⟨x,y,z,xy,yz,no⟩ := rise
  obtain ⟨n,hn⟩ := Classical.byContradiction
    (fun ha => no ((tiny_iff _ _).mpr ha))
  intro i j k ij jk
  exact (tiny_iff _ _).mpr fun le =>
    h.separated ij jk ⟨le,n,h.backward _ _ _ xy yz n hn i j k ij jk⟩

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem left_anchor (h : Distance D) (inc : Rising D)
    {a x y : I} (ax : a < x) (xy : x < y) : Tiny (D a x) (D a y) := by
  have e := h.add _ _ _ ax xy
  have p := h.pos _ _ ax
  intro n
  have := inc _ _ _ ax xy n
  grind

omit [LE I] [LawfulOrderLT I] [IsLinearOrder I] in
theorem right_anchor (h : Distance D) (dec : Falling D)
    {x y b : I} (xy : x < y) (yb : y < b) : Tiny (D y b) (D x b) := by
  have e := h.add _ _ _ xy yb
  have p := h.pos _ _ yb
  intro n
  have := dec _ _ _ xy yb n
  grind

end Distance
end EH26.Frame
