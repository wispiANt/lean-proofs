module
public import Multipartite.Words
/-!
An assumed cover number above six forces every cross pair to agree
exactly once. Erasing a label from the union of two opposite words
forces a new vertex disjoint from one endpoint and carrying that label.

The key obstruction `noTriple` bounds the number of distinct letters in
one coordinate among opposite words sharing a fixed letter in another.
We use it to cover all but one block by five labels. Two further letters
outside those five lead to a contradiction by the erasing argument.
-/
@[expose] public section
namespace Gap.Four.Bound
open Finset
open scoped Classical
variable {k : ℕ} {G : Graph k 4} (bad : 6 < G.cost)
include bad

theorem unique {x y : G.V} (h : G.part x ≠ G.part y) (c : Fin 4)
    (e : G.rep c x = G.rep c y) : G.color x y = c := by
  have hh : (G.word x ∩ G.word y).card ≤ 1 := by have := G.endpoints h; omega
  have mem : ∀ i, G.rep i x = G.rep i y → (i,G.rep i x) ∈ G.word x ∩ G.word y :=
    fun i a => mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,
      mem_image.mpr ⟨i,mem_univ _,Prod.ext rfl a.symm⟩⟩
  exact congrArg Prod.fst (card_le_one.mp hh _
    (mem _ (G.rep_eq (.single ⟨h,rfl⟩))) _ (mem c e))

theorem escape {x y : G.V} (h : G.part x ≠ G.part y) (d : Fin 4)
    (hd : G.rep d x ≠ G.rep d y) :
    ∃ z, G.part z = G.part x ∧ G.rep d z = G.rep d y ∧ ∀ i, G.rep i z ≠ G.rep i x := by
  let p := (d,G.rep d y)
  let S := (G.word x ∪ G.word y).erase p
  have hp : p ∈ G.word y := mem_image.mpr ⟨d,mem_univ _,rfl⟩
  have hs : S.card ≤ 6 := by
    unfold S
    rw [card_erase_of_mem (mem_union_right _ hp)]
    have := card_union_add_card_inter (G.word x) (G.word y)
    rw [G.size,G.size] at this
    have := card_pos.mpr (G.meet h)
    omega
  have he : ∃ z, ¬(S ∩ G.word z).Nonempty := by
    by_contra! H
    exact bad.not_ge ((G.hit H).trans hs)
  obtain ⟨z,hz⟩ := he
  have dis : ∀ i, G.rep i z ≠ G.rep i x := by
    intro i e
    have ne : (i,G.rep i x) ≠ p := by
      intro eq
      obtain rfl : i = d := congrArg Prod.fst eq
      exact hd (congrArg Prod.snd eq)
    exact hz ⟨_,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,mem_union_left _
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩,mem_image.mpr ⟨i,mem_univ _,Prod.ext rfl e⟩⟩⟩
  have same : G.part z = G.part x := by
    by_contra nn
    exact dis _ (G.rep_eq (.single ⟨nn,rfl⟩))
  obtain ⟨q,hq⟩ := G.meet (x := y) (y := z) (by grind)
  have eq : q = p := by
    by_contra ne
    exact hz ⟨q,mem_inter.mpr ⟨mem_erase.mpr ⟨ne,mem_union_right _ (mem_inter.mp hq).1⟩,
      (mem_inter.mp hq).2⟩⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp (mem_inter.mp hq).2
  have a := hi.trans eq
  obtain rfl : i = d := congrArg Prod.fst a
  exact ⟨z,same,congrArg Prod.snd a,dis⟩

theorem large (d : Fin 4) (S : Finset G.V) (hs : S.card ≤ 6) :
    ∃ x, G.rep d x ∉ S := by
  by_contra! H
  let T := S.image (fun x => (d,x))
  have hc : G.cost ≤ T.card := by
    apply G.hit
    intro y
    exact ⟨(d,G.rep d y),mem_inter.mpr ⟨mem_image.mpr ⟨_,H y,rfl⟩,
      mem_image.mpr ⟨d,mem_univ _,rfl⟩⟩⟩
  exact bad.not_ge (hc.trans (card_image_le.trans hs))

theorem span (hk : 2 ≤ k) (x : G.V) (d : Fin 4) :
    ∃ y, G.part y ≠ G.part x ∧ G.rep d y = G.rep d x := by
  let : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨i,hi⟩ := exists_ne (G.part x)
  obtain ⟨y,hy⟩ := G.onto i
  have h : G.part y ≠ G.part x := hy ▸ hi
  by_cases hd : G.rep d y = G.rep d x
  · exact ⟨y,h,hd⟩
  obtain ⟨z,hz,e,_⟩ := escape bad h d hd
  exact ⟨z,hz ▸ h,e⟩


theorem fresh (hk : 2 ≤ k) (y : G.V) (d : Fin 4) (S : Finset G.V) (hs : S.card ≤ 6) :
    ∃ x, G.part x ≠ G.part y ∧ G.rep d x ∉ S := by
  obtain ⟨x,hx⟩ := large bad d S hs
  by_cases e : G.part x = G.part y
  · obtain ⟨z,hz,h⟩ := span bad hk x d
    exact ⟨z,by grind,by rwa [h]⟩
  exact ⟨x,e,hx⟩

theorem avoid (hk : 2 ≤ k) (y : G.V) (x : Fin 3 → G.V) (d : Fin 4) :
    ∃ z, G.part z = G.part y ∧ (∀ i, G.rep i z ≠ G.rep i y) ∧
      ∀ j, G.rep d z ≠ G.rep d (x j) := by
  let S := insert (G.rep d y) (univ.image (fun j => G.rep d (x j)))
  have hs : S.card ≤ 6 := by
    apply (card_insert_le _ _).trans
    have h : (univ.image (fun j => G.rep d (x j))).card ≤ 3 :=
      card_image_le.trans (by simp)
    omega
  obtain ⟨u,hu,h⟩ := fresh bad hk y d S hs
  obtain ⟨z,hz,e,t⟩ := escape bad hu.symm d (fun a => h (mem_insert.mpr (.inl a.symm)))
  exact ⟨z,hz,t,fun j b => h (mem_insert.mpr (.inr (mem_image.mpr
    ⟨j,mem_univ _,b.symm.trans e⟩)))⟩

omit bad in
theorem pair {P : Fin 3 → Prop} (h : ∀ i j, i ≠ j → P i ∨ P j) :
    ∃ i j, i ≠ j ∧ P i ∧ P j := by
  by_cases h₀ : P 0
  · rcases h 1 2 (by decide) with h₁ | h₂
    · exact ⟨0,1,by decide,h₀,h₁⟩
    · exact ⟨0,2,by decide,h₀,h₂⟩
  exact ⟨1,2,by decide,(h 0 1 (by decide)).resolve_left h₀,
    (h 0 2 (by decide)).resolve_left h₀⟩

theorem noTriple (hk : 2 ≤ k) (y : G.V) (x : Fin 3 → G.V)
    (opp : ∀ i, G.part (x i) ≠ G.part y) (c d : Fin 4)
    (common : ∀ i, G.rep c (x i) = G.rep c y)
    (inj : Function.Injective (fun i => G.rep d (x i))) : False := by
  have hd : c ≠ d := by
    rintro rfl
    exact (show (0 : Fin 3) ≠ 1 by decide) (inj ((common 0).trans (common 1).symm))
  obtain ⟨a,b,hab,ha,hb,all⟩ : ∃ a b : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by
    revert hd
    clear common inj
    -- exhaustive choice of the remaining two colors
    exact (by decide : ∀ c d : Fin 4, c ≠ d → ∃ a b : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) c d
  have typ : ∀ z, G.part z = G.part y → (∀ i, G.rep i z ≠ G.rep i y) →
      ∀ j, G.rep a z = G.rep a (x j) ∨ G.rep b z = G.rep b (x j) ∨
        G.rep d z = G.rep d (x j) := by
    intro z hz h j
    have e := G.rep_eq (.single (show G.Adj (G.color z (x j)) z (x j) from
      ⟨by rw [hz]; exact (opp j).symm,rfl⟩))
    rcases all (G.color z (x j)) with t | t | t | t <;> rw [t] at e
    · exact .inl e
    · exact .inr (.inl e)
    · exact False.elim (h c (e.trans (common j)))
    · exact .inr (.inr e)
  have twice : ∀ u v, (u = a ∧ v = b) ∨ (u = b ∧ v = a) →
      ∃ i j, i ≠ j ∧ G.rep u (x i) = G.rep u (x j) := by
    intro u v h
    obtain ⟨z,hz,e,t⟩ := avoid bad hk y x v
    have w : ∀ j, G.rep u z = G.rep u (x j) ∨ G.rep d z = G.rep d (x j) := by
      intro j
      have := typ z hz e j
      specialize t j
      grind
    obtain ⟨i,j,ne,f,g⟩ := pair (P := fun i => G.rep u z = G.rep u (x i)) (by
      intro i j ne
      by_contra! H
      exact ne (inj (((w i).resolve_left H.1).symm.trans ((w j).resolve_left H.2))))
    exact ⟨i,j,ne,f.symm.trans g⟩
  obtain ⟨i,j,ij,e⟩ := twice a b (.inl ⟨rfl,rfl⟩)
  obtain ⟨p,q,pq,f⟩ := twice b a (.inr ⟨rfl,rfl⟩)
  obtain ⟨z,hz,t,m⟩ := avoid bad hk y x d
  have w : ∀ j, G.rep a z = G.rep a (x j) ∨ G.rep b z = G.rep b (x j) :=
    fun j => (typ z hz t j).imp_right (fun h => h.resolve_right (m j))
  have same : ∃ i j, i ≠ j ∧ G.rep a (x i) = G.rep a (x j) ∧
      G.rep b (x i) = G.rep b (x j) := by
    by_cases h : G.rep a z = G.rep a (x i)
    · refine ⟨p,q,pq,?_,f⟩
      have H : ∀ l, l = i ∨ l = j → G.rep b z ≠ G.rep b (x l) := by
        intro l hl he
        have ho : G.part z ≠ G.part (x l) := by rw [hz]; exact (opp l).symm
        exact hab ((unique bad ho a (by grind)).symm.trans (unique bad ho b he))
      have : p = i ∨ p = j ∨ q = i ∨ q = j := by omega
      grind
    · refine ⟨i,j,ij,e,?_⟩
      grind
  obtain ⟨u,v,uv,ea,eb⟩ := same
  have hy : G.rep d y ≠ G.rep d (x u) := fun t =>
    hd ((unique bad (opp u) c (common u)).symm.trans (unique bad (opp u) d t.symm))
  obtain ⟨r,hr,er,tr⟩ := escape bad (opp u).symm d hy
  have hn : G.rep d r ≠ G.rep d (x v) := fun t => uv (inj (er.symm.trans t))
  have ho : G.part r ≠ G.part (x u) := by rw [hr]; exact (opp u).symm
  have hdo := unique bad ho d er
  have hne : ∀ t, t = a ∨ t = b → t ≠ d := by
    intro l hl eq
    subst l
    exact (by
      revert hl
      -- each of the four colors occurs
      exact (by decide : ∀ a b c d : Fin 4, (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) →
        d = a ∨ d = b → False) a b c d all)
  rcases (typ r hr tr v).imp_right (fun h => h.resolve_right hn) with e | e
  · exact hne a (.inl rfl) ((unique bad ho a (e.trans ea.symm)).symm.trans hdo)
  · exact hne b (.inr rfl) ((unique bad ho b (e.trans eb.symm)).symm.trans hdo)


theorem impossible (hk : 2 ≤ k) : False := by
  let _ := Fintype.ofFinite G.V
  obtain ⟨y,_⟩ := G.onto ⟨0,by omega⟩
  let S (i : Fin 4) := (univ.filter fun x => G.part x ≠ G.part y ∧
    G.rep i x = G.rep i y).image (G.rep 0)
  have mem (i : Fin 4) (u : G.V) : u ∈ S i ↔
      ∃ x, (G.part x ≠ G.part y ∧ G.rep i x = G.rep i y) ∧ G.rep 0 x = u := by
    simp only [S,mem_image,mem_filter,mem_univ,true_and]
  have small (i : Fin 4) : (S i).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
    obtain ⟨x,⟨hx,ex⟩,rfl⟩ := (mem i a).mp ha
    obtain ⟨w,⟨hw,ew⟩,rfl⟩ := (mem i b).mp hb
    obtain ⟨z,⟨hz,ez⟩,rfl⟩ := (mem i c).mp hc
    apply noTriple bad hk y ![x,w,z] _ i 0
    · intro j; fin_cases j <;> simp [ex,ew,ez]
    · intro l j; fin_cases l <;> fin_cases j <;> simp [ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
    · intro j; fin_cases j <;> simp [hx,hw,hz]
  let T := insert (G.rep 0 y) (S 2 ∪ S 3)
  have ht : T.card ≤ 5 := by
    apply (card_insert_le _ _).trans
    have := card_union_le (S 2) (S 3)
    have := small 2
    have := small 3
    omega
  have cover : ∀ x, G.part x ≠ G.part y → G.rep 0 x ∉ T → G.rep 1 x = G.rep 1 y := by
    intro x hx hn
    have e : G.rep (G.color x y) x = G.rep (G.color x y) y := G.rep_eq (.single ⟨hx,rfl⟩)
    revert e
    generalize G.color x y = i
    intro e
    fin_cases i
    · exact False.elim (hn (mem_insert.mpr (.inl e)))
    · exact e
    · exact False.elim (hn (mem_insert.mpr (.inr (mem_union.mpr (.inl
        ((mem 2 _).mpr ⟨x,⟨hx,e⟩,rfl⟩))))))
    · exact False.elim (hn (mem_insert.mpr (.inr (mem_union.mpr (.inr
        ((mem 3 _).mpr ⟨x,⟨hx,e⟩,rfl⟩))))))
  obtain ⟨x,hx,h⟩ := fresh bad hk y 0 T (by omega)
  obtain ⟨w,hw,h'⟩ := fresh bad hk y 0 (insert (G.rep 0 x) T)
    ((card_insert_le _ _).trans (by omega))
  obtain ⟨ne,hwt⟩ := by simpa only [mem_insert,not_or] using h'
  have ex := cover x hx h
  have ew := cover w hw hwt
  obtain ⟨z,hz,ez⟩ := span bad hk x 0
  by_cases hz' : G.part z = G.part w
  · have nz : G.part z ≠ G.part y := by rwa [hz']
    have ez1 := cover z nz (by rwa [ez])
    exact (show (0 : Fin 4) ≠ 1 by decide) ((unique bad hz 0 ez).symm.trans
      (unique bad hz 1 (ez1.trans ex.symm)))
  obtain ⟨r,hr,er,tr⟩ := escape bad (Ne.symm hz') 0 (by rwa [ez])
  have hrt : G.rep 0 r ∉ T := by rwa [er,ez]
  exact tr 1 ((cover r (by rwa [hr]) hrt).trans ew.symm)

omit bad in
theorem upper (G : Graph k 4) (hk : 2 ≤ k) : G.cost ≤ 6 := by
  by_contra! h
  exact impossible h hk

end Gap.Four.Bound
