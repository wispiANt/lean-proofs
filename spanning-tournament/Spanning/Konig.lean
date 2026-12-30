module

public import Init

@[expose] public section
namespace Spanning

/-- König's theorem at a finite threshold. If a cover of size k uses
both shores, match each part of it outside the other. Otherwise the two
endpoints of any edge can be reserved for the last step of the matching. -/
theorem konig {α β : Type} {E : α → β → Prop} {k : Nat}
    (avoid : ∀ L : List α, ∀ R : List β, L.length + R.length < k →
      ∃ x y, x ∉ L ∧ y ∉ R ∧ E x y) :
    ∃ M : List (α × β), M.length = k ∧ (M.map Prod.fst).Nodup ∧
      (M.map Prod.snd).Nodup ∧ ∀ e ∈ M, E e.1 e.2 := by
  induction k using Nat.strongRecOn generalizing E with
  | ind k ih =>
    by_cases zero : k = 0
    · exact ⟨[],by simp [zero]⟩
    by_cases mixed : ∃ (L : List α) (R : List β),
        0 < L.length ∧ 0 < R.length ∧ L.length + R.length = k ∧
        ¬ ∃ x y, x ∉ L ∧ y ∉ R ∧ E x y
    · obtain ⟨L,R,lp,rp,eq,cover⟩ := mixed
      let left := fun x y => x ∈ L ∧ y ∉ R ∧ E x y
      let right := fun x y => x ∉ L ∧ y ∈ R ∧ E x y
      have avL (P : List α) (Q : List β) (lt : P.length + Q.length < L.length) :
          ∃ x y, x ∉ P ∧ y ∉ Q ∧ left x y := by
        obtain ⟨x,y,xp,yqr,e⟩ := avoid P (Q ++ R) (by rw [List.length_append]; omega)
        rw [List.mem_append,not_or] at yqr
        exact ⟨x,y,xp,yqr.1,Classical.byContradiction fun xl => cover ⟨x,y,xl,yqr.2,e⟩,yqr.2,e⟩
      have avR (P : List α) (Q : List β) (lt : P.length + Q.length < R.length) :
          ∃ x y, x ∉ P ∧ y ∉ Q ∧ right x y := by
        obtain ⟨x,y,xpl,yq,e⟩ := avoid (P ++ L) Q (by rw [List.length_append]; omega)
        rw [List.mem_append,not_or] at xpl
        exact ⟨x,y,xpl.1,yq,xpl.2,Classical.byContradiction fun yr => cover ⟨x,y,xpl.2,yr,e⟩,e⟩
      obtain ⟨M,lm,mx,my,em⟩ := ih L.length (by omega) avL
      obtain ⟨N,ln,nx,ny,en⟩ := ih R.length (by omega) avR
      refine ⟨M ++ N,by rw [List.length_append,lm,ln,eq],?_,?_,?_⟩
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨mx,nx,?_⟩
        intro x hx z hz eq'
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
        exact (en b hb).1 (eq' ▸ (em a ha).1)
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨my,ny,?_⟩
        intro y hy z hz eq'
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
        exact (em a ha).2.1 (eq'.symm ▸ (en b hb).2.1)
      · intro e he
        rcases List.mem_append.mp he with h|h
        · exact (em e h).2.2
        · exact (en e h).2.2
    · obtain ⟨a,b,_,_,edge⟩ := avoid [] [] (by simp; omega)
      let rest := fun x y => x ≠ a ∧ y ≠ b ∧ E x y
      have av (L : List α) (R : List β) (lt : L.length + R.length < k - 1) :
          ∃ x y, x ∉ L ∧ y ∉ R ∧ rest x y := by
        have escape : ∃ x y, x ∉ a :: L ∧ y ∉ b :: R ∧ E x y := by
          by_cases small : (a :: L).length + (b :: R).length < k
          · exact avoid _ _ small
          apply Classical.byContradiction
          intro fail
          refine mixed ⟨a :: L,b :: R,by simp,by simp,?_,fail⟩
          simp only [List.length_cons] at small ⊢
          omega
        obtain ⟨x,y,xl,yr,e⟩ := escape
        rw [List.mem_cons,not_or] at xl yr
        exact ⟨x,y,xl.2,yr.2,xl.1,yr.1,e⟩
      obtain ⟨M,lm,mx,my,em⟩ := ih (k - 1) (by omega) av
      refine ⟨(a,b) :: M,by rw [List.length_cons]; omega,?_,?_,?_⟩
      · refine List.nodup_cons.mpr ⟨?_,mx⟩
        intro ha
        obtain ⟨e,he,eq⟩ := List.mem_map.mp ha
        exact (em e he).1 eq
      · refine List.nodup_cons.mpr ⟨?_,my⟩
        intro hb
        obtain ⟨e,he,eq⟩ := List.mem_map.mp hb
        exact (em e he).2.1 eq
      · intro e he
        rcases List.mem_cons.mp he with rfl|h
        · exact edge
        · exact (em e h).2.2

end Spanning
