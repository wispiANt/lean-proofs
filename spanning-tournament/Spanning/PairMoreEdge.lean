module

public import Spanning.PairTwoCaps
public import Spanning.FiveSideArithmetic

@[expose] public section
namespace Spanning.PairMore
open PairTwo
open Classical
variable {n k : Nat} {D T : Digraph n} {X Y : List (Fin n)}

def Limit {n : Nat} (M : Fin n → Nat) (m : Nat) : Prop :=
  ∀ L : List (Fin n), L.Nodup → (L.map M).sum ≤ m

def Base (n k m : Nat) :=
  (n = 35 ∧ k = 14 ∧ m ≤ 4) ∨ (n = 40 ∧ k = 16 ∧ m ≤ 7)

private theorem arithmetic {a b g h i j m : Nat} (base : Base n k m)
    (size : a+b+k = n+1) (small : a ≤ b) (large : 9 ≤ a)
    (reg : a = 9 → g = 9) (marks : i+j ≤ m) (tails : a*a + 2*(b*a) ≤ 2*(k*a + i + (n-2*k-4)*g) + a)
    (heads : (0 < g → b ≤ h ∨ k+g ≤ h+a))
    (tie : k = 16 → a = 10 → j = 0 → h ≤ 12)
    (loss : h*h + 2*(a*h) ≤ 2*(k*h + j) + h) : False := by
  have tight := tangent h 13
  have big := tangent h 16
  have tg := tangent h (k-a+6)
  rcases base with ⟨rfl,rfl,ms⟩|⟨rfl,rfl,ms⟩
  · have cases : (a = 9 ∧ b = 13) ∨ (a = 10 ∧ b = 12) ∨ (a = 11 ∧ b = 11) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at tails tg <;> omega
  · have cases : (a = 9 ∧ b = 16) ∨ (a = 10 ∧ b = 15) ∨ (a = 11 ∧ b = 14) ∨ (a = 12 ∧ b = 13) := by omega
    rcases cases with ⟨rfl,rfl⟩| ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] at tails tg <;> omega

private theorem budget {a c : Nat} (L : List (Fin n)) (M : Fin n → Nat) (f : Fin n → Nat)
    (cap : ∀ i ∈ L, a + f i ≤ k + M i + c) :
    (L.map f).sum + a*L.length ≤ k*L.length + (L.map M).sum +
      c*(L.filter (fun i => decide (k + M i < a + f i))).length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have := cap i (by simp)
    have prev := ih (fun j hj => cap j (List.mem_cons_of_mem _ hj))
    by_cases e : k + M i < a + f i <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,
        decide_eq_true_eq,e,ite_true,ite_false,Nat.mul_succ] <;>
      omega

theorem edge {M : Fin n → Nat} {m : Nat} (base : Base n k m)
    (bound : ∀ i, M i ≤ n-2*k-5) (total : Limit M m)
    (t : Tournament T) (h : Strong D (2*k-1)) (b : Bad k T X Y)
    (f : Floor k X.length T) (large : 9 ≤ X.length)
    (cap : Cap T k ((n+1-k)/2) 5) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ k + M x < Y.length + entries (rev T) X x ∧
      k + M y < X.length + entries T Y y := by
  have side := (f _ _ b).2
  have rm : 2*k+4 ≤ n ∧ k < n := by unfold Base at base; omega
  have size := full_size b f (by omega)
  let P := X.filter fun i => decide (k + M i < Y.length + entries (rev T) X i)
  have np : P.Nodup := b.nx.filter _
  have sub : P ⊆ X := fun _ e => (List.mem_filter.mp e).1
  have cost := budget (k := k) (a := Y.length) (c := n-2*k-4) X M (entries (rev T) X)
    (fun i hi => by have := cap _ _ b (by omega) i hi; omega)
  have cnt := internal_count (rev_tournament t) b.nx
  have tails : X.length*X.length + 2*(Y.length*X.length) ≤
      2*(k*X.length + (X.map M).sum + (n-2*k-4)*P.length) + X.length := by
    unfold P
    omega
  have count (H : List (Fin n)) (nh : H.Nodup) (sub : H ⊆ Y) :
      (X.map M).sum + (H.map M).sum ≤ m := by
    have nd : (X ++ H).Nodup := List.nodup_append.mpr
      ⟨b.nx,nh,fun i hi j hj e => b.disjoint t i hi (e.symm ▸ sub hj)⟩
    have le := total _ nd
    rwa [List.map_append,List.sum_append] at le
  have reg (eq : X.length = 9) : P.length = 9 := by
    have score := (score_limit (g := 4) (rev_tournament t) b.nx
      (fun i hi => by have := cap _ _ b (by omega) i hi; omega)).2 eq
    have le := b.nx.length_le_of_subset (l₂ := P) (by
      intro i hi
      refine List.mem_filter.mpr ⟨hi,decide_eq_true ?_⟩
      have := score i hi
      unfold Base at base
      have := bound i
      omega)
    have := np.length_le_of_subset sub
    omega
  have pos : 0 < P.length := by
    apply Classical.byContradiction
    intro miss
    exact arithmetic base size side large reg (count [] (by simp) (by simp)) tails (h := 0)
      (fun e => False.elim (miss e)) (by simp) (by simp)
  obtain ⟨H,nh,reach,all⟩ := available t h b np sub pos
  apply Classical.byContradiction
  intro none
  have hy : H ⊆ Y := fun i hi => (all i hi).1
  have fail (y) (yh : y ∈ H) : X.length + entries T Y y ≤ k + M y := by
    obtain ⟨yy,x,xp,e⟩ := all y yh
    exact Nat.le_of_not_lt fun high => none ⟨x,sub xp,y,yy,e,of_decide_eq_true (List.mem_filter.mp xp).2,high⟩
  have bound := budget (k := k) (a := X.length) (c := 0) H M (entries T H) (by
    intro y yh
    obtain ⟨yy,x,xp,e⟩ := all y yh
    have le := entries_le T nh hy y
    simp only [Nat.add_zero]
    apply Nat.le_of_not_lt
    intro high
    exact none ⟨x,sub xp,y,yy,e,of_decide_eq_true (List.mem_filter.mp xp).2,by omega⟩)
  rw [Nat.zero_mul,Nat.add_zero] at bound
  have := internal_count t nh
  apply arithmetic base size side large reg (count H nh hy) tails (h := H.length) (fun _ => reach) _ (by omega)
  intro eq la zero
  unfold Base at base
  obtain ⟨R,nr,lr,rr⟩ := good_tails_at (g := 6) (rev_tournament t) b.dual f.dual (by omega) (by omega)
  have low (L : List (Fin n)) (z : (L.map M).sum = 0) (i) (hi : i ∈ L) : M i = 0 := by
    induction L with
    | nil => simp at hi
    | cons a L ih =>
      simp only [List.map_cons,List.sum_cons] at z
      rcases List.mem_cons.mp hi with rfl|e
      · omega
      exact ih (by omega) e
  have nd : (H ++ R).Nodup := by
    refine List.nodup_append.mpr ⟨nh,nr,?_⟩
    intro i hi j hj e
    subst j
    have := low H zero i hi
    have := fail i hi
    have le : 6 < entries T Y i := (rr i hj).2
    omega
  have le := nd.length_le_of_subset (l₂ := Y) (fun i hi =>
    (List.mem_append.mp hi).elim (fun e => hy e) (fun e => (rr i e).1))
  rw [List.length_append] at le
  omega

end Spanning.PairMore
