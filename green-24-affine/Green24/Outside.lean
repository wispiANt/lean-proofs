module

public import Green24.Core

@[expose] public section

namespace Green24

/-- EXACT (2). A list of pairs can include the diagonal.
The target for x + 2 y is either 3B or one of the two outside sets. -/
def StrengthenedBelow (n : Nat) : Prop :=
  ∀ B W₁ W₂ : List Int, B.Nodup → W₁.Nodup → W₂.Nodup →
    (∀ x ∈ W₁, x%3 = 1) → (∀ x ∈ W₂, x%3 = 2) →
    B.length < n → 0 < B.length → 0 < W₁.length + W₂.length →
    ∀ P : List (Int × Int), P.Nodup →
    (∀ p ∈ P, p.1 ∈ B ∧ p.2 ∈ B ∧
      ((∃ z ∈ B, p.1 + 2*p.2 = 3*z) ∨
        p.1 + 2*p.2 ∈ W₁ ∨ p.1 + 2*p.2 ∈ W₂)) →
    P.length + H (B.length-W₁.length) + H (B.length-W₂.length) ≤
      B.length*B.length + bonus B.length W₁.length W₂.length

private def norm (i x : Int) := (x-i)/3
private def ends (i : Int) (p : Copy) :=
  (norm i (p.1+3*p.2), norm i p.1)

private theorem shiftND (A : List Int) (nd : A.Nodup) (i j : Int) :
    ((row id j A).map (· - i)).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact (nd.filter _).imp fun {a b} ne eq => by omega

private theorem rowMem {A : List Int} {i x : Int} :
    x ∈ row id i A ↔ x ∈ A ∧ x%3 = i := by simp [row]

theorem outside_of_strengthened {n : Nat} (st : StrengthenedBelow n) : OutsideBound n := by
  intro A len nd i j k cyc smaller L nl vl
  have indices : 0 ≤ i ∧ i < 3 ∧ j = (i+1)%3 ∧ k = (i+2)%3 := by
    simp only [Prod.mk.injEq] at cyc
    omega
  let B := (row id i A).map (norm i)
  let W₁ := (row id j A).map (· - i)
  let W₂ := (row id k A).map (· - i)
  have inB : ∀ x ∈ A, x%3 = i → norm i x ∈ B :=
    fun x h e => List.mem_map.mpr ⟨x,rowMem.mpr ⟨h,e⟩,rfl⟩
  have nb : B.Nodup := by
    unfold B List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (nd.filter _)
    intro x y hx hy ne e
    have := (rowMem.mp hx).2
    have := (rowMem.mp hy).2
    unfold norm at e
    omega
  have n₁ : ∀ x ∈ W₁, x%3 = 1 := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have := (rowMem.mp hy).2
    omega
  have n₂ : ∀ x ∈ W₂, x%3 = 2 := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have := (rowMem.mp hy).2
    omega
  have pos : 0 < W₁.length + W₂.length := by
    simp only [W₁,W₂,List.length_map]
    have r := rows id A
    unfold size at smaller
    rcases cyc with e|e|e <;> cases e <;> omega
  by_cases empty : B.length = 0
  · have z : L = [] := by
      apply List.eq_nil_of_length_eq_zero
      apply Classical.byContradiction
      intro h
      obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h)
      obtain ⟨v,e⟩ := vl p hp
      have := inB _ v.2.1 e
      rw [List.eq_nil_of_length_eq_zero empty] at this
      contradiction
    have e : size A i = 0 := by simpa [size,B] using empty
    simp [z,e,RowBound,H]
  let P := L.map (ends i) ++ B.map (fun x => (x,x))
  have np : P.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ nl
      intro a b ha hb ne e
      have := (vl a ha).2
      have := (vl b hb).2
      simp [ends,norm] at e
      exact ne (Prod.ext (by omega) (by omega))
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact nb.imp fun ne eq => ne (congrArg Prod.fst eq)
    · intro a ha b hb e
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
      have := (vl p hp).1.1
      simp [ends,norm] at e
      omega
  have bound := st B W₁ W₂ nb (shiftND A nd i j) (shiftND A nd i k) n₁ n₂
    (by simpa [B,← len] using smaller) (Nat.pos_of_ne_zero empty) pos P np
  suffices ok : ∀ p ∈ P, p.1 ∈ B ∧ p.2 ∈ B ∧
      ((∃ z ∈ B, p.1 + 2*p.2 = 3*z) ∨
        p.1 + 2*p.2 ∈ W₁ ∨ p.1 + 2*p.2 ∈ W₂) by
    simpa only [P,B,W₁,W₂,List.length_append,List.length_map,size,RowBound] using bound ok
  intro p hp
  rcases List.mem_append.mp hp with h|h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨_,a,b,c⟩,e⟩ := vl q hq
    refine ⟨inB _ c (by omega), inB _ a e, ?_⟩
    have cases3 : (q.1+q.2)%3 = i ∨ (q.1+q.2)%3 = j ∨ (q.1+q.2)%3 = k := by omega
    rcases cases3 with u|u|u
    · exact .inl ⟨_,inB _ b u,by simp [ends,norm]; omega⟩
    · exact .inr (.inl (List.mem_map.mpr ⟨_,rowMem.mpr ⟨b,u⟩,by simp [ends,norm]; omega⟩))
    · exact .inr (.inr (List.mem_map.mpr ⟨_,rowMem.mpr ⟨b,u⟩,by simp [ends,norm]; omega⟩))
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨hx,hx,.inl ⟨x,hx,by dsimp; omega⟩⟩

theorem maximum_of_strengthened (n : Nat) (st : StrengthenedBelow n) (hn : 1 ≤ n) :
    Maximum n (target n) :=
  maximum_of_outside n (outside_of_strengthened st) hn

end Green24
