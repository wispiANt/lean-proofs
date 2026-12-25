module
public import Shen.Structure.Circulation.Split

@[expose] public section
namespace BrualdiShen.Circulation
open Finset

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- One directed edge, recorded on both ordered pairs. -/
def edge (a b i j : V) : ℤ :=
  (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)

theorem edge_anti (a b : V) : Anti (edge a b) := by
  intro i j
  simp [edge,and_comm]

theorem edge_self (a b : V) (h : a ≠ b) : edge a b a b = 1 := by
  simp [edge,h]

theorem edge_reverse (a b : V) (h : a ≠ b) : edge a b b a = -1 := by
  simp [edge,h]

theorem edge_row (a b i j : V) (ha : i ≠ a) (hb : i ≠ b) : edge a b i j = 0 := by
  simp [edge,ha,hb]

theorem div_edge [Fintype V] (a b i : V) :
    div (edge a b) i = pulse a i - pulse b i := by
  rw [div]
  unfold edge
  rw [sum_sub_distrib]
  by_cases ha : i = a <;> by_cases hb : i = b <;> simp_all [pulse]

/-- The oriented square (a,x) → (a,y) → (b,y) → (b,x) → (a,x).
The two coordinates are layer and projected vertex, respectively. -/
structure Square (I V : Type*) where
  a : I
  b : I
  x : V
  y : V
  ab : a ≠ b
  xy : x ≠ y

namespace Square
variable (s : Square I V)

def hor (t : I) (i j : V) := (pulse s.a t - pulse s.b t) * edge s.x s.y i j
def vert (i : V) (t u : I) := (pulse s.y i - pulse s.x i) * edge s.a s.b t u

theorem anti_hor (t : I) : Anti (s.hor t) := by
  intro i j
  rw [hor,hor,edge_anti _ _ i j,mul_neg]

theorem anti_vert (i : V) : Anti (s.vert i) := by
  intro t u
  rw [vert,vert,edge_anti _ _ t u,mul_neg]

theorem hor_a (i j : V) : s.hor s.a i j = edge s.x s.y i j := by
  simp [hor,pulse,s.ab]

theorem hor_b (i j : V) : s.hor s.b i j = -edge s.x s.y i j := by
  simp [hor,pulse,s.ab.symm]

theorem zero [Fintype I] [Fintype V] (t : I) (i : V) :
    div (s.hor t) i + div (s.vert i) t = 0 := by
  simp only [div,hor,vert,← mul_sum]
  rw [show ∑ j, edge s.x s.y i j = _ from div_edge s.x s.y i,
    show ∑ u, edge s.a s.b t u = _ from div_edge s.a s.b t,
    ← neg_sub (pulse s.x i),neg_mul,mul_comm (pulse s.x i - pulse s.y i),add_neg_cancel]

theorem project [Fintype I] (i j : V) : ∑ t, s.hor t i j = 0 := by
  simp [hor,← sum_mul,sum_sub_distrib,pulse]

theorem vert_bound [Fintype V] (i : V) (t u : I) :
    |s.vert i t u| ≤ ∑ j, |s.hor t i j| := by
  have h (j : V) : |s.hor t i j| ≤ ∑ k, |s.hor t i k| :=
    single_le_sum (f := fun k => |s.hor t i k|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have main : |edge s.a s.b t u| ≤ |pulse s.a t - pulse s.b t| := by
    by_cases a : t = s.a
    · subst t
      simp [pulse,edge,s.ab]
      split <;> simp
    by_cases b : t = s.b
    · subst t
      simp [pulse,edge,s.ab.symm]
      split <;> simp
    simp [pulse,edge,a,b]
  by_cases x : i = s.x
  · subst i
    refine le_trans ?_ (h s.y)
    simpa [vert,hor,pulse,s.xy,edge_self _ _ s.xy] using main
  by_cases y : i = s.y
  · subst i
    refine le_trans ?_ (h s.x)
    rw [abs_sub_comm] at main
    simpa [vert,hor,pulse,s.xy.symm,edge_reverse _ _ s.xy] using main
  simp only [vert,pulse,x,y,↓reduceIte,sub_self,zero_mul,abs_zero]
  exact sum_nonneg fun _ _ => abs_nonneg _

end Square

/-- The list records occurrences, so repeated squares count repeatedly
in both the chain and its unsigned load. -/
def total {α : Type*} (L : List α) (f : α → ℤ) : ℤ := (L.map f).sum

@[simp] theorem total_nil {α : Type*} (f : α → ℤ) : total [] f = 0 := rfl
@[simp] theorem total_cons {α : Type*} (s : α) (L : List α) (f : α → ℤ) :
    total (s :: L) f = f s + total L f := by simp [total]

variable [Fintype V] [Fintype I]

def mass (D : I → V → V → ℤ) := ∑ t, ∑ i, ∑ j, (D t i j).natAbs

omit [DecidableEq V] [DecidableEq I] [Fintype V] in
theorem find_square {D : I → V → V → ℤ}
    (ha : ∀ t, Anti (D t)) (hp : ∀ i j, ∑ t, D t i j = 0)
    (hn : ¬∀ t i j, D t i j = 0) :
    ∃ s : Square I V, 0 < D s.a s.x s.y ∧ D s.b s.x s.y < 0 := by
  push Not at hn
  obtain ⟨t,i,j,h⟩ := hn
  have pos : ∃ x y, 0 < D t x y := by
    rcases lt_or_gt_of_ne h with h|h
    · exact ⟨j,i,by rw [ha t i j]; omega⟩
    · exact ⟨i,j,h⟩
  obtain ⟨x,y,hxy⟩ := pos
  have ne : x ≠ y := by rintro rfl; have := ha t x x; omega
  have neg : ∃ u, D u x y < 0 := by
    by_contra! hneg
    have e := single_le_sum (f := fun u => D u x y) (fun u _ => hneg u) (mem_univ t)
    rw [hp] at e
    omega
  obtain ⟨u,hu⟩ := neg
  exact ⟨⟨t,u,x,y,by rintro rfl; omega,ne⟩,hxy,hu⟩

omit [Fintype V] [Fintype I] in
theorem square_exact {D : I → V → V → ℤ} (ha : ∀ t, Anti (D t))
    (s : Square I V) (h : 0 < D s.a s.x s.y) (h' : D s.b s.x s.y < 0)
    (t : I) (i j : V) :
    (D t i j - s.hor t i j).natAbs + (s.hor t i j).natAbs = (D t i j).natAbs := by
  have base (x y : V) (hx : 0 < D s.a x y) (hy : D s.b x y < 0)
      (he : edge s.x s.y x y = 1) :
      (D t x y - s.hor t x y).natAbs + (s.hor t x y).natAbs = (D t x y).natAbs := by
    by_cases a : t = s.a
    · subst t; rw [s.hor_a,he]; omega
    by_cases b : t = s.b
    · subst t; rw [s.hor_b,he]; omega
    simp [Square.hor,pulse,a,b]
  by_cases u : i = s.x ∧ j = s.y
  · obtain ⟨rfl,rfl⟩ := u
    exact base _ _ h h' (edge_self _ _ s.xy)
  by_cases v : i = s.y ∧ j = s.x
  · obtain ⟨rfl,rfl⟩ := v
    have he := base _ _ h h' (edge_self _ _ s.xy)
    rw [ha t s.x s.y,s.anti_hor t s.x s.y]
    omega
  simp [Square.hor,edge,u,v]

/-- Pair excess and deficit copies along each projected edge. Each
horizontal load is exactly the absolute discrepancy, without cancellation. -/
theorem redistribute (E : V → V → Prop) (D : I → V → V → ℤ)
    (ha : ∀ t, Anti (D t)) (hp : ∀ i j, ∑ t, D t i j = 0)
    (hs : ∀ t i j, ¬E i j → D t i j = 0) :
    ∃ L : List (Square I V), (∀ s ∈ L, E s.x s.y ∧ E s.y s.x) ∧
      ∀ t i j, total L (fun s => s.hor t i j) = D t i j ∧
        total L (fun s => |s.hor t i j|) = |D t i j| := by
  by_cases hz : ∀ t i j, D t i j = 0
  · exact ⟨[],by simp,by simp [hz]⟩
  obtain ⟨s,h,h'⟩ := find_square ha hp hz
  let R := fun t i j => D t i j - s.hor t i j
  have a : ∀ t, Anti (R t) := by
    intro t i j
    unfold R
    rw [ha t i j,s.anti_hor t i j]
    omega
  have b (i j) : ∑ t, R t i j = 0 := by
    simp only [R,sum_sub_distrib,hp,s.project,sub_zero]
  have eq (t i j) : (R t i j).natAbs + (s.hor t i j).natAbs = (D t i j).natAbs :=
    square_exact ha s h h' t i j
  have c (t i j) (hne : ¬E i j) : R t i j = 0 := by
    have he := eq t i j
    rw [hs t i j hne] at he
    omega
  have smaller : mass R < mass D := by
    have he : mass R + mass s.hor = mass D := by
      simp only [mass,← sum_add_distrib,eq]
    have pos : 0 < mass s.hor := by
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨s.a,mem_univ _,?_⟩
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      refine ⟨s.x,mem_univ _,?_⟩
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨s.y,mem_univ _,by rw [s.hor_a,edge_self _ _ s.xy]; decide⟩
    omega
  obtain ⟨L,hl,hL⟩ := redistribute E R a b c
  refine ⟨s::L,?_,?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · constructor
      · by_contra he; have := hs q.a _ _ he; omega
      · by_contra he; have hh := hs q.a _ _ he; rw [ha q.a q.x q.y] at hh; omega
    · exact hl q hq
  intro t i j
  rw [total_cons,total_cons,(hL t i j).1,(hL t i j).2]
  refine ⟨by unfold R; omega,?_⟩
  have he := eq t i j
  simp only [← Int.natCast_natAbs]
  omega
termination_by mass D

end BrualdiShen.Circulation
