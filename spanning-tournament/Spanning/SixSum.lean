module

public import Spanning.FiveTight

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {s F A : List (Fin n)} {X : Fin n → Prop}

/-- Inside a source side, the sum of the win counts dominates the
number of pairs in every subset. -/
private theorem internal_wins (t : Tournament T) (nd : A.Nodup)
    (side : ∀ x ∈ A, x ∉ s ∧ X x) :
    A.length * A.length ≤ 2 * (A.map fun x => (winsIn T s X x).length).sum + A.length := by
  have le (x) : entries (rev T) A x ≤ (winsIn T s X x).length := by
    unfold entries
    apply List.Nodup.length_le_of_subset (nd.filter _)
    intro v hv
    obtain ⟨hm,e⟩ := List.mem_filter.mp hv
    exact win_mem.mpr ⟨(side v hm).1,(side v hm).2,of_decide_eq_true e⟩
  have bound (l : List (Fin n)) : (l.map (entries (rev T) A)).sum ≤
      (l.map fun x => (winsIn T s X x).length).sum := by
    induction l with
    | nil => simp
    | cons a l ih => exact Nat.add_le_add (le a) ih
  have := bound A
  have := internal_count (rev_tournament t) nd
  omega

/-- At most three tails can have one win. If there are three, adjoining
any fourth tail adds at least three wins to the internal sum. -/
private theorem one_win (t : Tournament T) (nd : A.Nodup)
    (mem : ∀ x, x ∈ A ↔ x ∉ s ∧ X x ∧ (winsIn T s X x).length ≤ 1) :
    A.length ≤ 3 ∧ ∀ x, x ∉ s → X x → x ∉ A →
      2 ≤ (winsIn T s X x).length ∧ (A.length = 3 → 3 ≤ (winsIn T s X x).length) := by
  have bound (R : List (Fin n)) (sub : R ⊆ A) :
      (R.map fun x => (winsIn T s X x).length).sum ≤ R.length := by
    induction R with
    | nil => simp
    | cons a r ih =>
      have ha := ((mem a).mp (sub (by simp))).2.2
      have := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have le := bound A (fun _ e => e)
  have side (x) (hx : x ∈ A) : x ∉ s ∧ X x :=
    ⟨((mem x).mp hx).1,((mem x).mp hx).2.1⟩
  constructor
  · have := internal_wins t nd side
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul_right A.length (show 4 ≤ A.length from lt)
    omega
  intro x xs xx xa
  refine ⟨Nat.lt_of_not_ge (fun h => xa ((mem x).mpr ⟨xs,xx,h⟩)),?_⟩
  intro three
  have all : ∀ v ∈ x :: A, v ∉ s ∧ X v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|e
    · exact ⟨xs,xx⟩
    · exact side _ e
  have := internal_wins t (List.nodup_cons.mpr ⟨xa,nd⟩) all
  simp only [List.length_cons,three,List.map_cons,List.sum_cons] at this
  omega

/-- A set of six or more heads with at most three losses each has at
most three units of slack in total, since each pair costs one loss. -/
private theorem slack (t : Tournament T) (nf : F.Nodup) (len : 6 ≤ F.length)
    (side : ∀ y ∈ F, y ∉ s ∧ ¬ X y) (P : Fin n → Prop) [DecidablePred P] (δ : Nat)
    (cap : ∀ y ∈ F, (lossesIn T s X y).length + (if P y then δ else 0) ≤ 3) :
    δ * (F.filter fun y => decide (P y)).length ≤ 3 := by
  have le (y) (hy : y ∈ F) : entries T F y + (if P y then δ else 0) ≤ 3 := by
    refine Nat.le_trans (Nat.add_le_add_right ?_ _) (cap y hy)
    unfold entries
    apply List.Nodup.length_le_of_subset (nf.filter _)
    intro z hz
    obtain ⟨zm,e⟩ := List.mem_filter.mp hz
    exact loss_mem.mpr ⟨(side z zm).1,(side z zm).2,of_decide_eq_true e⟩
  have bound (R : List (Fin n)) (sub : R ⊆ F) :
      (R.map (entries T F)).sum + δ * (R.filter fun y => decide (P y)).length ≤
      3 * R.length := by
    induction R with
    | nil => simp
    | cons y r ih =>
      have cost := le y (sub (by simp))
      have rest := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      by_cases e : P y <;> simp [e,Nat.mul_succ] at cost ⊢ <;> omega
  have := bound F (fun _ h => h)
  have := internal_count t nf
  by_cases eq : 6 = F.length
  · have : F.length * F.length = 36 := by rw [← eq]
    omega
  · have := Nat.mul_le_mul_right F.length (show 7 ≤ F.length by omega)
    omega

/-- A nontrivial source side forces a tight flexible pair with at least
one internal loss at its head. Remove tails of win count one and all
heads still reachable by a flexible arc from the remaining tails. -/
theorem six_sum (h : Strong D 11) (t : Tournament T) (hs : s.length < 6)
    (wins : ∀ x, x ∉ s → X x → ∃ a, a ∉ s ∧ X a ∧ T x a)
    (big : ∃ x, x ∉ s ∧ X x ∧ 2 ≤ (winsIn T s X x).length)
    (nf : F.Nodup) (len : 6 ≤ F.length)
    (mem : ∀ y, y ∈ F ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x)
    (cap : ∀ y ∈ F, ∀ x, x ∉ s → X x → D y x →
      (winsIn T s X x).length + (lossesIn T s X y).length ≤ 4 ∨
      (lossesIn T s X y).length = 0) : False := by
  let A := (List.finRange n).filter fun x =>
    decide (x ∉ s ∧ X x ∧ (winsIn T s X x).length ≤ 1)
  have ma (x) : x ∈ A ↔ x ∉ s ∧ X x ∧ (winsIn T s X x).length ≤ 1 := by
    simp [A,List.mem_finRange]
  obtain ⟨la,lower⟩ := one_win (A := A) t ((List.nodup_finRange n).filter _) ma
  let P (y) := ∃ x, x ∉ s ∧ X x ∧ x ∉ A ∧ D y x
  let H := F.filter fun y => decide (P y)
  let δ := if A.length = 3 then 2 else 1
  have side (y) (hy : y ∈ F) : y ∉ s ∧ ¬ X y :=
    ⟨((mem y).mp hy).1,((mem y).mp hy).2.1⟩
  have cost (y) (hy : y ∈ F) :
      (lossesIn T s X y).length + (if P y then δ else 0) ≤ 3 := by
    split
    · next e =>
      obtain ⟨x,hx,ax,xa,arc⟩ := e
      have := cap y hy x hx ax arc
      obtain ⟨two,three⟩ := lower x hx ax xa
      unfold δ
      split <;> omega
    · obtain ⟨_,_,x,hx,ax,arc⟩ := (mem y).mp hy
      obtain ⟨a,ha⟩ := wins x hx ax
      have pos : 0 < (winsIn T s X x).length := List.length_pos_of_mem (a := a) (win_mem.mpr ha)
      have := cap y hy x hx ax arc
      omega
  have small : δ * H.length ≤ 3 := slack t nf len side P δ cost
  have total : A.length + H.length ≤ 5 := by
    unfold δ at small
    split at small <;> omega
  obtain ⟨u,hu,au,high⟩ := big
  have ua : u ∉ A := fun e => Nat.not_le_of_lt high (((ma u).mp e).2.2)
  obtain ⟨v,hv,vh⟩ : ∃ v ∈ F, v ∉ H := by
    apply Classical.byContradiction
    intro no
    have sub : F ⊆ H := fun i e => Classical.byContradiction fun miss => no ⟨i,e,miss⟩
    have := nf.length_le_of_subset sub
    omega
  let R := (List.finRange n).filter fun i => decide (i ∈ s ++ A ++ H)
  have nr : R.Nodup := (List.nodup_finRange n).filter _
  have sub : R ⊆ s ++ A ++ H := fun _ e => of_decide_eq_true (List.mem_filter.mp e).2
  have short := nr.length_le_of_subset sub
  simp only [List.length_append] at short
  have deleted (i) : i ∈ R ↔ i ∈ s ∨ i ∈ A ∨ i ∈ H := by simp [R,List.mem_finRange]
  have ur : u ∉ R := by
    have out : u ∉ H := fun f => (side u (List.mem_filter.mp f).1).2 au
    simp [deleted,hu,ua,out]
  obtain ⟨vs,nv⟩ := side v hv
  have vr : v ∉ R := by
    have va : v ∉ A := fun f => nv (((ma v).mp f).2.1)
    simp [deleted,vs,va,vh]
  obtain ⟨y,x,yr,xr,ny,xx,e⟩ :=
    (strong_iff_cuts.mp h).2 R nr (by omega) (fun w => ¬ X w) v u vr ur nv (fun f => f au)
  rw [deleted,not_or,not_or] at yr xr
  have ax := Classical.byContradiction xx
  have yf := (mem y).mpr ⟨yr.1,ny,x,xr.1,ax,e⟩
  have py : P y := ⟨x,xr.1,ax,xr.2.1,e⟩
  exact yr.2.2 (List.mem_filter.mpr ⟨yf,decide_eq_true py⟩)

end Spanning
