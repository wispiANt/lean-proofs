module

public import Spanning.EulerPair
public import Spanning.EulerProduct

@[expose] public section
namespace Spanning.Euler
variable {α β : Type}

/-- Number of groups that receive at least one selected endpoint. -/
def hits (belongs : β → α → Bool) (groups : List β) (s : List α) : Nat :=
  (groups.filter (fun i => s.any (belongs i))).length

/-- Group sizes count endpoint positions, so repeated tokens keep their multiplicity. -/
def hitSizes (belongs : β → α → Bool) (groups : List β) (E : List (α × α)) : List Nat :=
  groups.map fun i => ((ends E).filter (belongs i)).length

namespace Hit

private theorem scale (E : List (α × α)) (f : List α → Nat) (k : Nat) :
    pairSum E (fun s => k * f s) = k * pairSum E f := by
  induction E generalizing f with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum,pairSum,Nat.mul_add,← ih,← ih]

private theorem mono (E : List (α × α)) {f g : List α → Nat} (le : ∀ s, f s ≤ g s) :
    pairSum E f ≤ pairSum E g := by
  induction E generalizing f g with
  | nil => exact le []
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    rw [pairSum,pairSum]
    exact Nat.add_le_add (ih (fun s => le (x :: s))) (ih (fun s => le (y :: s)))

private def avoid (p : α → Bool) (s : List α) : Nat := if s.any p then 0 else 1

/-- A prescribed miss forbids one bit per affected pair. A pair with
two forbidden ends instead makes the entire event empty. -/
private theorem misses (E : List (α × α)) (p : α → Bool) :
    pairSum E (avoid p) * 2^((ends E).filter p).length ≤ 2^E.length := by
  induction E with
  | nil => simp [pairSum,avoid,ends]
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    have step (i : α) : (fun s => avoid p (i :: s)) = if p i then (fun _ => 0) else avoid p := by
      funext s
      cases eq : p i <;> simp [eq,avoid]
    rw [pairSum,step x,step y,List.length_cons,Nat.pow_succ]
    cases a : p x <;> cases b : p y <;>
      simp [a,b,ends,pairSum_const,Nat.pow_succ,Nat.add_mul,← Nat.mul_assoc] <;> omega

private theorem union_size (L : List α) (p q : α → Bool)
    (apart : ∀ i, p i = true → q i = true → False) :
    (L.filter (fun i => p i || q i)).length = (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have := apart i
    cases a : p i <;> cases b : q i <;> simp [a,b] at this ⊢ <;> omega

private def weight (belongs : β → α → Bool) (a : Nat) (groups : List β)
    (p : α → Bool) (s : List α) :=
  avoid p s * (2^a)^(groups.length - hits belongs groups s)

private theorem split_weight (belongs : β → α → Bool) (a : Nat) (i : β)
    (groups : List β) (p : α → Bool) :
    weight belongs a (i :: groups) p = fun s =>
      weight belongs a groups p s +
      (2^a-1) * weight belongs a groups (fun x => p x || belongs i x) s := by
  funext s
  have union : s.any (fun x => p x || belongs i x) = (s.any p || s.any (belongs i)) := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      simp only [List.any_cons,ih]
      cases p x <;> cases belongs i x <;> cases s.any p <;> simp
  have cap : hits belongs groups s ≤ groups.length := List.length_filter_le _ _
  cases hit : s.any (belongs i)
  · have step : (i :: groups).length - hits belongs (i :: groups) s =
        groups.length - hits belongs groups s + 1 := by
      simp [hits,hit] at *
      omega
    have pos : 0 < 2^a := Nat.pow_pos (by decide)
    unfold weight avoid
    rw [step,Nat.pow_succ,union,hit]
    cases s.any p
    · simp only [Bool.false_or,Bool.false_eq_true,ite_false,Nat.one_mul]
      rw [Nat.mul_comm _ (2^a),Nat.sub_mul,Nat.one_mul]
      have := Nat.mul_le_mul_right ((2^a)^(groups.length-hits belongs groups s)) pos
      omega
    simp
  have step : (i :: groups).length - hits belongs (i :: groups) s =
      groups.length - hits belongs groups s := by simp [hits,hit]
  unfold weight avoid
  rw [step,union,hit]
  simp

/-- Expand the miss factors one at a time, adjoining the new group
to the forbidden set in the second summand. This requires no
independence assumption between groups. -/
private theorem expectation (E : List (α × α)) (belongs : β → α → Bool)
    (groups : List β) (a : Nat) (nd : groups.Nodup)
    (apart : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → ∀ x,
      belongs i x = true → belongs j x = true → False)
    (p : α → Bool) (dis : ∀ i ∈ groups, ∀ x, p x = true → belongs i x = true → False) :
    pairSum E (weight belongs a groups p) *
      2^(((ends E).filter p).length + (hitSizes belongs groups E).sum) ≤
      2^E.length * ((hitSizes belongs groups E).map fun m => 2^m+(2^a-1)).prod := by
  induction groups generalizing p with
  | nil =>
    have z : weight belongs a [] p = avoid p := by funext s; simp [weight,hits]
    simpa [z,hitSizes] using misses E p
  | cons i L ih =>
    obtain ⟨fresh,nl⟩ := List.nodup_cons.mp nd
    specialize ih nl (fun j hj l hl => apart j (List.mem_cons_of_mem _ hj) l (List.mem_cons_of_mem _ hl))
    have first := ih p (fun j hj => dis j (List.mem_cons_of_mem _ hj))
    have second := ih (fun x => p x || belongs i x) (by
      intro j hj x both jx
      rcases Bool.or_eq_true_iff.mp both with px|ix
      · exact dis j (List.mem_cons_of_mem _ hj) x px jx
      exact apart i (by simp) j (List.mem_cons_of_mem _ hj) (fun e => fresh (e.symm ▸ hj)) x ix jx)
    let m := ((ends E).filter (belongs i)).length
    let b := ((ends E).filter p).length
    let A := hitSizes belongs L E
    let q := fun x => p x || belongs i x
    have sz : ((ends E).filter q).length = b + m :=
      union_size _ _ _ (dis i (by simp))
    rw [sz,Nat.add_assoc] at second
    have split : hitSizes belongs (i :: L) E = m :: A := rfl
    rw [split,List.map_cons,List.prod_cons,List.sum_cons,split_weight,pairSum_add,scale,
      Nat.add_mul,Nat.add_mul,Nat.mul_add]
    apply Nat.add_le_add
    · rw [show b+(m+A.sum) = m+(b+A.sum) by omega,Nat.pow_add]
      simpa only [A,b,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left (2^m) first
    simpa only [A,b,q,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_left (2^a-1) second

theorem estimate (E : List (α × α)) (belongs : β → α → Bool)
    (groups : List β) (a r : Nat) (nd : groups.Nodup)
    (apart : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → ∀ x,
      belongs i x = true → belongs j x = true → False)
    {f : List α → Nat} (small : ∀ s, f s ≤ 1)
    (few : ∀ s, 0 < f s → hits belongs groups s ≤ r) :
    (2^a)^groups.length * pairSum E f * 2^(hitSizes belongs groups E).sum ≤
      2^(a*r) * (2^E.length * ((hitSizes belongs groups E).map fun m => 2^m+(2^a-1)).prod) := by
  let p : α → Bool := fun _ => false
  have bound := expectation E belongs groups a nd apart p (by simp [p])
  have zero : ((ends E).filter p).length = 0 := by simp [p]
  rw [zero,Nat.zero_add] at bound
  have le : (2^a)^groups.length * pairSum E f ≤ 2^(a*r) * pairSum E (weight belongs a groups p) := by
    rw [← scale,← scale]
    apply mono
    intro s
    by_cases pos : 0 < f s
    · have one := small s
      have n := few s pos
      have ok : avoid p s = 1 := by simp [avoid,p]
      rw [show f s = 1 by omega,Nat.mul_one,weight,ok,Nat.one_mul,Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by omega)
    simp [show f s = 0 by omega]
  exact Nat.le_trans (Nat.mul_le_mul_right _ le)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ bound)

end Hit

/-- A selection hitting at most r disjoint groups. Each complete block
of a endpoint positions contributes the factor 2 / 2^a. A nonempty
remainder d contributes the factor 2 / 2^d. -/
theorem hit_bound {a g d r : Nat} (E : List (α × α)) (belongs : β → α → Bool)
    (groups : List β) (nd : groups.Nodup)
    (apart : ∀ i ∈ groups, ∀ j ∈ groups, i ≠ j → ∀ x,
      belongs i x = true → belongs j x = true → False)
    (size : ∀ i ∈ groups, ((ends E).filter (belongs i)).length ≤ a)
    (total : a*g+d ≤ (hitSizes belongs groups E).sum) (lt : d < a)
    {f : List α → Nat} (small : ∀ s, f s ≤ 1)
    (few : ∀ s, 0 < f s → hits belongs groups s ≤ r) :
    pairSum E f * (2^a)^g * 2^d ≤ 2^E.length * 2^g * 2^(a*r) * (if d = 0 then 1 else 2) := by
  let S := hitSizes belongs groups E
  have len : S.length = groups.length := by simp [S,hitSizes]
  have prod := hits_arithmetic S (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact size j hj) total lt
  rw [len] at prod
  have est := Hit.estimate E belongs groups a r nd apart small few
  have pos : 0 < 2^S.sum * (2^a)^groups.length :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  apply Nat.le_of_mul_le_mul_left _ pos
  have one := Nat.mul_le_mul_right ((2^a)^g * 2^d) est
  have two := Nat.mul_le_mul_left (2^(a*r)*2^E.length) prod
  simp only [S,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at one two ⊢
  exact Nat.le_trans one two

end Spanning.Euler
