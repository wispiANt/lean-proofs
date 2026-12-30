module

public import Spanning.PairMoreEdge

@[expose] public section
namespace Spanning.Short
open PairTwo PairMore Classical
variable {n k d : Nat} {D T : Digraph n} {X Y : List (Fin n)}

def allowance (d : Nat) := if d = 10 then 10 else 8
def limit (d : Nat) := (d-1)/2+2

private theorem arithmetic {a b g h i j : Nat} (hd : 9 ≤ d ∧ d ≤ 12)
    (hk : k = 2*d) (size : a+b = 3*d+1) (small : a ≤ b) (large : d+1 ≤ a)
    (fifty : d = 10 → 12 ≤ a) (marks : i+j ≤ allowance d)
    (few : i+3*g ≤ 3*a) (triple : d = 10 → g+3 = a → i ≤ 8)
    (tails : a*a + 2*(b*a) ≤ 2*(k*a + i + (d+1-limit d)*g) + a)
    (heads : 0 < g → b ≤ h ∨ k+g ≤ h+a)
    (loss : h*h + 2*(a*h) ≤ 2*(k*h + j) + h) : False := by
  have tg := tangent h (2*(k-a)+1)
  subst k
  have cases : d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · have cases : (a = 10 ∧ b = 18) ∨ (a = 11 ∧ b = 17) ∨ (a = 12 ∧ b = 16) ∨ (a = 13 ∧ b = 15) ∨ (a = 14 ∧ b = 14) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [allowance,limit] at marks tails tg heads loss <;> omega
  · have cases : (a = 12 ∧ b = 19) ∨ (a = 13 ∧ b = 18) ∨ (a = 14 ∧ b = 17) ∨ (a = 15 ∧ b = 16) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [allowance,limit] at marks tails tg heads loss <;> omega
  · have cases : (a = 12 ∧ b = 22) ∨ (a = 13 ∧ b = 21) ∨ (a = 14 ∧ b = 20) ∨ (a = 15 ∧ b = 19) ∨ (a = 16 ∧ b = 18) ∨ (a = 17 ∧ b = 17) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [allowance,limit] at marks tails tg heads loss <;> omega
  · have cases : (a = 13 ∧ b = 24) ∨ (a = 14 ∧ b = 23) ∨ (a = 15 ∧ b = 22) ∨ (a = 16 ∧ b = 21) ∨ (a = 17 ∧ b = 20) ∨ (a = 18 ∧ b = 19) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [allowance,limit] at marks tails tg heads loss <;> omega

private theorem budget {a c : Nat} (L : List (Fin n)) (M : Fin n → Nat) (f : Fin n → Nat)
    (cap : ∀ i ∈ L, a + f i ≤ k + c) :
    let good := fun i => decide (k + M i < a + f i)
    (L.map f).sum + a*L.length ≤ k*L.length +
      ((L.filter fun i => !good i).map M).sum + c*(L.filter good).length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have := cap i (by simp)
    have prev := ih (fun j hj => cap j (List.mem_cons_of_mem _ hj))
    by_cases e : k + M i < a + f i <;>
      simp [e,Nat.mul_succ] at prev ⊢ <;> omega

theorem edge {M : Fin n → Nat} (hd : 9 ≤ d ∧ d ≤ 12) (hk : k = 2*d) (hn : n = 5*d)
    (bound : ∀ i, M i ≤ 3) (total : Limit M (allowance d))
    (triple : d = 10 → ∀ L : List (Fin n), L.Nodup → L.length = 3 → (L.map M).sum ≤ 8)
    (t : Tournament T) (h : Strong D (2*k-1)) (b : Bad k T X Y)
    (f : Floor k X.length T) (large : d+1 ≤ X.length) (fifty : d = 10 → 12 ≤ X.length)
    (cap : Cap T k ((n+1-k)/2) (limit d)) :
    ∃ x ∈ X, ∃ y ∈ Y, D y x ∧ k + M x < Y.length + entries (rev T) X x ∧
      k + M y < X.length + entries T Y y := by
  have side := (f _ _ b).2
  have size := full_size b f (by omega)
  let p := fun i => decide (k + M i < Y.length + entries (rev T) X i)
  let P := X.filter p
  let F := X.filter fun i => !p i
  have np : P.Nodup := b.nx.filter _
  have nf : F.Nodup := b.nx.filter _
  have sub : P ⊆ X := fun _ e => (List.mem_filter.mp e).1
  have len : P.length + F.length = X.length := by
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  have cost := budget (k := k) (a := Y.length) (c := d+1-limit d) X M (entries (rev T) X)
    (fun i hi => by have := cap _ _ b (by omega) i hi; omega)
  have cnt := internal_count (rev_tournament t) b.nx
  have tails : X.length*X.length + 2*(Y.length*X.length) ≤
      2*(k*X.length + (F.map M).sum + (d+1-limit d)*P.length) + X.length := by
    change (X.map (entries (rev T) X)).sum + Y.length*X.length ≤
      k*X.length + (F.map M).sum + (d+1-limit d)*P.length at cost
    omega
  have count (H : List (Fin n)) (nh : H.Nodup) (sub : H ⊆ Y) :
      (F.map M).sum + (H.map M).sum ≤ allowance d := by
    have nd : (F ++ H).Nodup := List.nodup_append.mpr
      ⟨nf,nh,fun i hi j hj e => b.disjoint t i (List.mem_filter.mp hi).1 (e.symm ▸ sub hj)⟩
    have le := total _ nd
    rwa [List.map_append,List.sum_append] at le
  have credit (L : List (Fin n)) : (L.map M).sum ≤ 3*L.length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      have := bound i
      omega
  have few := credit F
  have check {j l : Nat} := arithmetic (j := j) (h := l) (g := P.length) (i := (F.map M).sum) (a := X.length)
    (b := Y.length) hd hk (by omega) side large fifty
  have special (eq : d = 10) (g : P.length+3 = X.length) := triple eq F nf (by omega)
  have pos : 0 < P.length := by
    apply Classical.byContradiction
    intro miss
    exact check (l := 0) (count [] (by simp) (by simp)) (by omega) special tails
      (fun e => False.elim (miss e)) (by simp)
  obtain ⟨H,nh,reach,all⟩ := available t h b np sub pos
  apply Classical.byContradiction
  intro none
  have hy : H ⊆ Y := fun i hi => (all i hi).1
  have fail (y) (yh : y ∈ H) : X.length + entries T H y ≤ k + M y := by
    obtain ⟨yy,x,xp,e⟩ := all y yh
    have := entries_le T nh hy y
    apply Nat.le_of_not_lt
    intro high
    exact none ⟨x,sub xp,y,yy,e,of_decide_eq_true (List.mem_filter.mp xp).2,by omega⟩
  have loss (L : List (Fin n)) (incl : L ⊆ H) :
      (L.map (entries T H)).sum + X.length*L.length ≤ k*L.length + (L.map M).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have := fail i (incl (by simp))
      have := ih (fun _ h => incl (.tail _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := loss H (fun _ h => h)
  have := internal_count t nh
  exact check (l := H.length) (count H nh hy) (by omega) special tails (fun _ => reach) (by omega)

end Spanning.Short
