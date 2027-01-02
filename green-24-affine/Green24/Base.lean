module

public import Green24.Outside

@[expose] public section

namespace Green24

theorem lengthBound {α : Type} [DecidableEq α] {P Q : List α} (nd : P.Nodup)
    (sub : ∀ p ∈ P, p ∈ Q) : P.length ≤ Q.length := by
  induction P generalizing Q with
  | nil => exact Nat.zero_le _
  | cons a P ih =>
    obtain ⟨ha,hp⟩ := List.nodup_cons.mp nd
    have aq := sub a (by simp)
    have h := ih (Q := Q.erase a) hp fun p mem =>
      (List.mem_erase_of_ne (show p ≠ a from fun e => ha (e ▸ mem))).mpr
        (sub p (by simp [mem]))
    have pos : Q.length > 0 := List.length_pos_of_mem aq
    rw [List.length_erase_of_mem aq] at h
    simp only [List.length_cons]
    omega

def square (B : List Int) : List Copy := B.flatMap fun x => B.map fun y => (x,y)

@[simp] theorem mem_square (B : List Int) (p : Copy) :
    p ∈ square B ↔ p.1 ∈ B ∧ p.2 ∈ B := by
  rcases p with ⟨a,b⟩
  simp [square]

@[simp] theorem len_square (B : List Int) : (square B).length = B.length*B.length := by
  suffices aux : ∀ L : List Int,
      (L.flatMap fun x => B.map fun y => (x,y)).length = L.length*B.length from aux B
  intro L
  induction L with
  | nil => simp
  | cons x L ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem base : StrengthenedBelow 3 := by
  intro B W₁ W₂ nb _ _ r₁ r₂ lt pos w P nd valid
  have sub : ∀ p ∈ P, p ∈ square B := fun p h =>
    (mem_square B p).mpr ⟨(valid p h).1,(valid p h).2.1⟩
  have cap := lengthBound nd sub
  rw [len_square] at cap
  by_cases easy : B.length-W₁.length ≤ 1 ∧ B.length-W₂.length ≤ 1
  · have hz : ∀ n, n ≤ 1 → H n = 0 := by
      intro n h
      rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> decide
    rw [hz _ easy.1, hz _ easy.2]
    omega
  have two : B.length = 2 := by omega
  have miss : ∃ p ∈ square B, p ∉ P := by
    cases B with
    | nil => simp at two
    | cons a B =>
      cases B with
      | nil => simp at two
      | cons b B =>
        have e : B = [] := by simpa using two
        subst B
        have ne : a ≠ b := by simpa using nb
        have lost : (a,b) ∉ P ∨ (b,a) ∉ P := by
          apply Classical.byContradiction
          intro no
          have h := (valid (a,b) (by grind)).2.2
          have g := (valid (b,a) (by grind)).2.2
          simp at h g
          have u : W₁ = [] ∨ W₂ = [] := by
            simp at easy
            simp only [List.length_cons,List.length_nil] at two
            by_cases hh : W₁.length = 0
            · exact .inl (List.eq_nil_of_length_eq_zero hh)
            · exact .inr (List.eq_nil_of_length_eq_zero (by omega))
          rcases u with rfl|rfl <;> simp at h g <;> grind
        rcases lost with l|l
        · exact ⟨(a,b),by simp,l⟩
        · exact ⟨(b,a),by simp,l⟩
  obtain ⟨p,hp,hm⟩ := miss
  have strict := lengthBound (Q := (square B).erase p) nd fun q h =>
    (List.mem_erase_of_ne (show q ≠ p from fun e => hm (e ▸ h))).mpr (sub _ h)
  rw [List.length_erase_of_mem hp,len_square,two] at strict
  rw [two]
  have val : ∀ n, H (2-n) = if n = 0 then 1 else 0 := by
    intro n
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl|rfl|h
    · decide
    · decide
    · rw [show 2-n = 0 by omega,if_neg (by omega)]
      rfl
  rw [val,val]
  split <;> split <;> omega

theorem maximum_small (n : Nat) (hn : 1 ≤ n) (h : n ≤ 3) : Maximum n (target n) := by
  apply maximum_of_strengthened n _ hn
  intro B W₁ W₂ nb n₁ n₂ r₁ r₂ lt
  exact base B W₁ W₂ nb n₁ n₂ r₁ r₂ (by omega)


theorem square_nd (A : List Int) (nd : A.Nodup) : (square A).Nodup := by
  suffices aux : ∀ L : List Int, L.Nodup →
      (L.flatMap fun x => A.map fun y => (x,y)).Nodup from aux A nd
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro nl
    obtain ⟨hx,nt⟩ := List.nodup_cons.mp nl
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih nt,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact nd.imp fun ne eq => ne (congrArg Prod.snd eq)
    · intro a ha b hb
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hb
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      intro e
      cases e
      contradiction

def copies (A : List Int) : List Copy :=
  ((square A).map fun p => (p.1,p.2-p.1)).filter fun p =>
    decide (p.2 ≠ 0 ∧ p.1 + 3*p.2 ∈ A)

theorem counts_iff (A : List Int) (nd : A.Nodup) (m : Nat) :
    Counts A m ↔ (copies A).length = m := by
  have nc : (copies A).Nodup := by
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (square_nd A nd).imp fun {a b} ne eq => by
      simp at eq
      exact ne (Prod.ext eq.1 (by omega))
  have mem : ∀ p, p ∈ copies A ↔ Valid A p := by
    rintro ⟨s,d⟩
    simp only [copies,List.mem_filter,List.mem_map,mem_square,Prod.mk.injEq,
      decide_eq_true_eq,Valid]
    constructor
    · rintro ⟨⟨⟨x,y⟩,⟨a,b⟩,e,f⟩,g,h⟩
      dsimp at *
      exact ⟨g,e ▸ a,by rw [show s+d = y by omega]; exact b,h⟩
    · rintro ⟨g,a,b,h⟩
      exact ⟨⟨(s,s+d),⟨a,b⟩,rfl,by dsimp; omega⟩,g,h⟩
  constructor
  · rintro ⟨P,np,rfl,v⟩
    exact Nat.le_antisymm
      (lengthBound nc fun p h => (v p).mpr ((mem p).mp h))
      (lengthBound np fun p h => (mem p).mpr ((v p).mp h))
  · exact fun h => ⟨_,nc,h,mem⟩

end Green24
