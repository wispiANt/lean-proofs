module

public import RainbowP5.Counts

@[expose] public section
attribute [local instance] RainbowP5.fourNonzero RainbowP5.labelsNonzero
namespace RainbowP5
variable {V : Type}

-- Group 0 is B. Groups 1,2,3 are the three A groups.
def linked (c i j : Color) : Prop :=
  if c = 0 then i ≠ 0 ∧ j ≠ 0 else (i = c ∧ j = c) ∨ (i = 0 ∧ j = 0)

def figure (t : V → Color) : Graph V where
  edge c x y := x ≠ y ∧ linked c (t x) (t y)
  symm := by unfold linked; grind -abstractProof
  loopless := fun h => h.1

theorem figureFree (t : V → Color) : (figure t).Free := by
  intro a b c d z y x u v hd e₁ e₂ e₃ e₄ _
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at hd
  have zero : ∀ i j k m : Color, [i,j,k,m].Nodup → i = 0 ∨ j = 0 ∨ k = 0 ∨ m = 0 := by
    decide +kernel
  have h0 := zero a b c d (by simpa only [List.nodup_cons,List.mem_cons,
    List.not_mem_nil,List.nodup_nil] using hd)
  simp only [figure, linked] at e₁ e₂ e₃ e₄
  grind

theorem rectangle (l : List V) (p q : V → Nat) :
    square l (fun x y => p x * q y) = tally l p * tally l q := by
  have right (n : Nat) : tally l (fun y => n * q y) = n * tally l q := by
    induction l <;> simp_all [Nat.mul_add]
  unfold square
  simp only [right]
  generalize tally l q = k
  clear right
  induction l <;> simp_all [Nat.add_mul]

noncomputable def groupSize (l : List V) (t : V → Color) (i : Color) :=
  tally l fun x => flag (t x = i)

noncomputable def sideSize (l : List V) (t : V → Color) :=
  tally l fun x => flag (t x ≠ 0)

theorem figureCounts (l : List V) (hl : l.Nodup) (t : V → Color) (c : Color) :
    (figure t).ordered l c +
      (if c = 0 then sideSize l t else groupSize l t c + groupSize l t 0) =
    if c = 0 then sideSize l t ^ 2 else groupSize l t c ^ 2 + groupSize l t 0 ^ 2 := by
  let p := fun x y => flag (linked c (t x) (t y))
  let diag := fun x y => flag (y = x) * p x x
  have row (x : V) (hx : x ∈ l) : tally l (diag x) = p x x := by
    dsimp only [diag]
    generalize p x x = n
    have aux (r : List V) : tally r (fun y => flag (y = x) * n) =
        tally r (fun y => flag (y = x)) * n := by
      induction r <;> simp_all [Nat.add_mul]
    rw [aux, singleton l hl, flag_eq hx, Nat.one_mul]
  have eq : (figure t).ordered l c + tally l (fun x => p x x) = square l p := by
    have dd : square l diag = tally l (fun x => p x x) := by
      exact congrArg List.sum (List.map_congr_left (fun x hx => row x hx))
    rw [← dd, Graph.ordered, ← square_add]
    congr 1
    funext x y
    dsimp only [figure,diag,p]
    by_cases h : x = y
    · subst y; simp [flag]
    · simp [flag,h,Ne.symm h]; grind
  by_cases hc : c = 0
  · have hp : p = fun x y => flag (t x ≠ 0) * flag (t y ≠ 0) := by
      funext x y
      simp only [p,linked,hc,flag]; grind
    have hd : (fun x => p x x) = fun x => flag (t x ≠ 0) := by
      funext x; simp [p,linked,hc]
    rw [hd,hp,rectangle] at eq
    simpa only [if_pos hc,sideSize,Nat.pow_two] using eq
  · have hp : p = fun x y => flag (t x = c) * flag (t y = c) +
        flag (t x = 0) * flag (t y = 0) := by
      funext x y
      simp only [p,linked,hc,flag]; grind
    have hd : (fun x => p x x) = fun x => flag (t x = c) + flag (t x = 0) := by
      funext x; simp only [p,linked,hc,flag]; grind
    rw [hd,tally_add,hp,square_add,rectangle,rectangle] at eq
    simpa only [if_neg hc,groupSize,Nat.pow_two] using eq

end RainbowP5
