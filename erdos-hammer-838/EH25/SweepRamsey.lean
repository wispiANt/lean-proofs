module

public import Erdos838.Sweep

/-! Finite thinning on singletons and pairs, then an unbounded pigeonhole
argument. The thinning theorem returns an increasing injection. -/

@[expose] public section
namespace EH25.SweepRamsey
variable {X C D : Type}

theorem many [DecidableEq C] (palette : List C) (f : X → C)
    (xs : List X) (ok : ∀ x ∈ xs, f x ∈ palette)
    (k : Nat) (size : palette.length * k < xs.length) :
    ∃ c ∈ palette, k < (xs.filter (fun x => decide (f x = c))).length := by
  induction palette generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at size
    | cons x xs => exact False.elim (by simpa using ok x (by simp))
  | cons c cs ih =>
    let p := fun x => decide (f x = c)
    by_cases e : k < (xs.filter p).length
    · exact ⟨c,by simp,e⟩
    let ys := xs.filter (fun x => !p x)
    have cover : ∀ x ∈ ys, f x ∈ cs := by
      intro x hx
      obtain ⟨m,no⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (ok x m)).resolve_left (by simpa [p] using no)
    have bound : cs.length * k < ys.length := by
      have eq := List.length_eq_countP_add_countP (l := xs) p
      simp only [List.countP_eq_length_filter,decide_not,Bool.decide_eq_true] at eq
      rw [List.length_cons,Nat.add_mul,Nat.one_mul] at size
      unfold ys
      omega
    obtain ⟨d,hd,long⟩ := ih ys cover bound
    exact ⟨d,List.mem_cons_of_mem _ hd,Nat.lt_of_lt_of_le long
      ((List.filter_sublist (p := fun x => !p x)).filter _).length_le⟩

def tower (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => r * tower r k + 1

/-- First stabilize each chosen left endpoint against its whole future. -/
theorem fan [DecidableEq C] (palette : List C) (f : X → X → C)
    (ok : ∀ x y, f x y ∈ palette) (n : Nat) (xs : List X)
    (size : tower palette.length n < xs.length) :
    ∃ ys : List (X × C), ys.length = n ∧ (ys.map Prod.fst).Sublist xs ∧
      ys.Pairwise (fun a b => f a.1 b.1 = a.2) ∧ ∀ a ∈ ys, a.2 ∈ palette := by
  induction n generalizing xs with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      rw [tower,List.length_cons] at size
      obtain ⟨c,hc,long⟩ := many palette (f x) xs (fun y _ => ok x y)
        (tower palette.length n) (by omega)
      obtain ⟨ys,len,sub,stable,good⟩ := ih _ long
      refine ⟨(x,c)::ys,by simp [len],.cons_cons _ (sub.trans List.filter_sublist),?_,?_⟩
      · refine List.pairwise_cons.mpr ⟨fun b hb => ?_,stable⟩
        exact of_decide_eq_true (List.mem_filter.mp
          (sub.subset (List.mem_map.mpr ⟨b,hb,rfl⟩))).2
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | m
        · exact hc
        exact good b m

def pairBound (r k : Nat) := tower r (r * k + 1)

theorem pairs (palette : List C) (f : X → X → C)
    (ok : ∀ x y, f x y ∈ palette) (k : Nat) (xs : List X)
    (size : pairBound palette.length k < xs.length) :
    ∃ c ∈ palette, ∃ ys : List X, k < ys.length ∧ ys.Sublist xs ∧
      ys.Pairwise (fun a b => f a b = c) := by
  classical
  obtain ⟨ys,len,sub,stable,good⟩ := fan palette f ok (palette.length * k + 1) xs size
  obtain ⟨c,hc,long⟩ := many palette Prod.snd ys good k (by omega)
  let p := fun a : X × C => decide (a.2 = c)
  refine ⟨c,hc,(ys.filter p).map Prod.fst,by simpa [p] using long,
    ((List.filter_sublist.map _).trans sub),?_⟩
  apply List.pairwise_map.mpr
  apply List.pairwise_filter.mpr
  exact stable.imp (fun e ha _ => e.trans (of_decide_eq_true ha))

def bound (r s k : Nat) := r * pairBound s k + 1

/-- Map the first k repetitions into a sample on which unary and oriented
pair data have fixed values. The map is unrestricted beyond that prefix. -/
structure Emb (k n : Nat) where
  atPos : Nat → Nat
  inside : ∀ i, i < k → atPos i < n
  inc : ∀ i j, i < j → j < k → atPos i < atPos j

theorem thin (u : List C) (v : List D) (f : Nat → C) (g : Nat → Nat → D)
    (hf : ∀ i, f i ∈ u) (hg : ∀ i j, g i j ∈ v)
    (k n : Nat) (large : bound u.length v.length k ≤ n) :
    ∃ c ∈ u, ∃ d ∈ v, ∃ e : Emb k n,
      (∀ i, i < k → f (e.atPos i) = c) ∧
      (∀ i j, i < j → j < k → g (e.atPos i) (e.atPos j) = d) := by
  classical
  unfold bound at large
  obtain ⟨c,hc,long⟩ := many u f (List.range n) (fun i _ => hf i)
    (pairBound v.length k) (by simpa [Nat.lt_iff_add_one_le] using large)
  obtain ⟨d,hd,ys,len,sub,mono⟩ := pairs v g hg k _ long
  have sub' : ys.Sublist (List.range n) := sub.trans List.filter_sublist
  have inc := List.pairwise_lt_range.sublist sub'
  let a := fun i : Nat => if h : i < ys.length then ys[i] else 0
  have eq (i) (hi : i < k) : a i = ys[i]'(by omega) := by
    simp [a, Nat.lt_trans hi len]
  have mem (i) (hi : i < k) : a i ∈ ys := by
    rw [eq i hi]
    exact List.getElem_mem _
  have inside (i) (hi : i < k) := List.mem_range.mp (sub'.subset (mem i hi))
  have pass {R : Nat → Nat → Prop} (p : ys.Pairwise R) (i j : Nat) (ij : i < j)
      (jk : j < k) : R (a i) (a j) := by
    rw [eq i (by omega),eq j jk]
    exact List.pairwise_iff_getElem.mp p _ _ _ _ ij
  exact ⟨c,hc,d,hd,⟨a,inside,pass inc⟩,fun i hi =>
    of_decide_eq_true (List.mem_filter.mp (sub.subset (mem i hi))).2,pass mono⟩

/-- A single table occurs for arbitrarily large thinned lengths. -/
theorem cofinal (l : List C) (P : C → Nat → Prop)
    (frequent : ∀ k, ∃ j, k ≤ j ∧ ∃ c ∈ l, P c j) :
    ∃ c ∈ l, ∀ k, ∃ j, k ≤ j ∧ P c j := by
  induction l with
  | nil => simpa using frequent 0
  | cons a l ih =>
    by_cases ha : ∀ k, ∃ j, k ≤ j ∧ P a j
    · exact ⟨a,by simp,ha⟩
    have fail : ∃ k, ¬∃ j, k ≤ j ∧ P a j := Classical.not_forall.mp ha
    obtain ⟨k,hk⟩ := fail
    have smaller : ∀ m, ∃ j, m ≤ j ∧ ∃ c ∈ l, P c j := by
      intro m
      obtain ⟨j,hj,c,hc,h⟩ := frequent (max m k)
      rcases List.mem_cons.mp hc with rfl | h'
      · exact False.elim (hk ⟨j,by omega,h⟩)
      exact ⟨j,by omega,c,h',h⟩
    obtain ⟨c,hc,h⟩ := ih smaller
    exact ⟨c,List.mem_cons_of_mem _ hc,h⟩

end EH25.SweepRamsey
