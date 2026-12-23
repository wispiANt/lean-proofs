module

public import RainbowP5.Figure

@[expose] public section
attribute [local instance] RainbowP5.fourNonzero RainbowP5.labelsNonzero
namespace RainbowP5
variable {V : Type}

theorem fourCases : ∀ i : Color, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem partition (l : List V) (t : V → Color) :
    groupSize l t 0 + groupSize l t 1 + groupSize l t 2 + groupSize l t 3 = l.length := by
  unfold groupSize
  rw [← tally_add,← tally_add,← tally_add]
  have h : (fun x => flag (t x = 0) + flag (t x = 1) + flag (t x = 2) +
      flag (t x = 3)) = fun _ => 1 := by
    funext x
    rcases fourCases (t x) with e|e|e|e <;> rw [e] <;> simp [flag] <;> decide
  rw [h,tally_const,Nat.mul_one]

theorem sidePartition (l : List V) (t : V → Color) :
    sideSize l t + groupSize l t 0 = l.length := by
  unfold sideSize groupSize
  rw [← tally_add]
  have h : (fun x => flag (t x ≠ 0) + flag (t x = 0)) = fun _ => 1 := by
    funext x; unfold flag; grind
  rw [h,tally_const,Nat.mul_one]

theorem memberOfPositive (l : List V) (t : V → Color) (i : Color)
    (h : 0 < groupSize l t i) : ∃ x ∈ l, t x = i := by
  unfold groupSize at h
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : t x = i
    · exact ⟨x,by simp,e⟩
    rw [tally_cons,flag_ne e,Nat.zero_add] at h
    obtain ⟨y,hy,ey⟩ := ih h
    exact ⟨y,by simp [hy],ey⟩

theorem tally_mul (l : List V) (f : V → Nat) (k : Nat) :
    tally l (fun x => f x*k) = tally l f*k := by
  induction l <;> simp_all [Nat.add_mul]

noncomputable def changes (l : List V) (t u : V → Color) :=
  tally l fun x => flag (t x ≠ u x)

def total4 (f : Color → Nat) := f 0 + f 1 + f 2 + f 3

private theorem total_strict {f g : Color → Nat} (le : ∀ i, f i ≤ g i)
    (j : Color) (lt : f j < g j) : total4 f < total4 g := by
  have := le 0
  have := le 1
  have := le 2
  have := le 3
  unfold total4
  rcases fourCases j with rfl|rfl|rfl|rfl <;> omega

/-- Move one vertex at a time from a surplus class into a deficient class. -/
theorem balance (l : List V) (hl : l.Nodup) (target : Color → Nat)
    (ht : total4 target = l.length) (t : V → Color) :
    ∃ u, (∀ i, groupSize l u i = target i) ∧
      changes l t u ≤ total4 (fun i => target i - groupSize l t i) := by
  classical
  suffices ∀ n : Nat, ∀ f : V → Color, total4 (fun i => target i - groupSize l f i) ≤ n →
      ∃ u, (∀ i, groupSize l u i = target i) ∧ changes l f u ≤ n from
    this _ t (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hn
    by_cases eq : ∀ i, groupSize l f i = target i
    · exact ⟨f,eq,by simp [changes,flag,tally_const]⟩
    have hsum := partition l f
    unfold total4 at ht
    obtain ⟨k,hk⟩ := Classical.not_forall.mp eq
    have unequal : groupSize l f 0 ≠ target 0 ∨ groupSize l f 1 ≠ target 1 ∨
        groupSize l f 2 ≠ target 2 ∨ groupSize l f 3 ≠ target 3 := by
      rcases fourCases k with rfl|rfl|rfl|rfl <;> omega
    obtain ⟨i,hi⟩ : ∃ i, target i < groupSize l f i := by
      apply Classical.byContradiction
      intro h
      have h' (i : Color) : groupSize l f i ≤ target i := Nat.le_of_not_gt fun lt => h ⟨i,lt⟩
      have := h' 0
      have := h' 1
      have := h' 2
      have := h' 3
      omega
    obtain ⟨j,hj⟩ : ∃ j, groupSize l f j < target j := by
      apply Classical.byContradiction
      intro h
      have h' (j : Color) : target j ≤ groupSize l f j := Nat.le_of_not_gt fun lt => h ⟨j,lt⟩
      have := h' 0
      have := h' 1
      have := h' 2
      have := h' 3
      omega
    have ne : i ≠ j := by intro e; subst i; omega
    obtain ⟨x,hx,fx⟩ := memberOfPositive l f i (by omega)
    let g := fun y => if y = x then j else f y
    have delta (c : Color) :
        groupSize l g c + flag (i = c) = groupSize l f c + flag (j = c) := by
      have law : (fun y => flag (g y = c) + flag (y = x)*flag (i = c)) =
          fun y => flag (f y = c) + flag (y = x)*flag (j = c) := by
        funext y
        by_cases e : y = x
        · subst y; unfold g flag; grind
        · simp [g,e,flag]
      have hh := congrArg (tally l) law
      simpa only [tally_add,tally_mul,singleton l hl,flag_eq hx,Nat.one_mul,groupSize] using hh
    have dec : total4 (fun i => target i - groupSize l g i) <
        total4 (fun i => target i - groupSize l f i) := by
      apply total_strict _ j
      · have := delta j
        rw [flag_ne ne,flag_eq rfl] at this
        omega
      · intro c
        have := delta c
        by_cases e : i = c
        · subst c; rw [flag_eq rfl,flag_ne (Ne.symm ne)] at this; omega
        · rw [flag_ne e] at this; omega
    obtain ⟨u,hu,cu⟩ := ih _ (Nat.lt_of_lt_of_le dec hn) g (Nat.le_refl _)
    refine ⟨u,hu,?_⟩
    have bound : changes l f u ≤ tally l (fun y => flag (y = x) + flag (g y ≠ u y)) := by
      apply tally_le; intro y
      unfold g flag; grind
    rw [tally_add,singleton l hl,flag_eq hx] at bound
    unfold changes at *
    omega

def sizes (n m : Nat) (i : Color) := if i = 0 then n - 3*m else m

theorem sizes_total (n m : Nat) (h : 3*m ≤ n) : total4 (sizes n m) = n := by
  have : ∀ n m, total4 (sizes n m) = n - 3*m + m + m + m := by intro n m; rfl
  rw [this]; omega

end RainbowP5
