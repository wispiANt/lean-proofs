module
public import Core
@[expose] public section
namespace Stiebitz
variable {V : Type} {q : ℕ}

theorem extract [Fintype V] (G : SimpleGraph V) (hq : 0 < q) (bad : ¬ Paint G q) :
    ∃ m ≤ Fintype.card V, ∃ K : SimpleGraph (Fin m), IsChromaticCritical K (q+1) ∧
      ∃ f : Fin m ↪ V, ∀ ⦃x y⦄, K.Adj x y → G.Adj (f x) (f y) := by
  classical
  let hard := fun E : Set (V × V) => ∀ c : V → Fin q, ∃ p ∈ E, c p.1 = c p.2
  let S : Set (Set (V × V)) := {E | (∀ p ∈ E, G.Adj p.1 p.2) ∧ hard E}
  have hs : S.Nonempty := by
    refine ⟨{p | G.Adj p.1 p.2}, fun _ h => h, fun c => ?_⟩
    by_contra hn
    exact bad ⟨c,fun {x y} h eq => hn ⟨(x,y),h,eq⟩⟩
  obtain ⟨E,⟨sub,fail⟩,minE⟩ := S.toFinite.exists_minimal hs
  let A := fun x y => (x,y) ∈ E ∨ (y,x) ∈ E
  have subA : ∀ {x y}, A x y → G.Adj x y :=
    fun {x y} h => h.elim (sub (x,y)) (fun h' => (sub (y,x) h').symm)
  let U := {x : V // ∃ y, A x y}
  let m := Fintype.card U
  let e : Fin m ≃ U := (Fintype.equivFin U).symm
  let f : Fin m ↪ V := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  let K : SimpleGraph (Fin m) :=
    { Adj := fun x y => A (f x) (f y)
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun _ h => (subA h).ne rfl⟩ }
  have nb : ¬ Paint K q := by
    rintro ⟨c,hc⟩
    let d := fun x : V => if h : ∃ y, A x y then c (e.symm ⟨x,h⟩) else ⟨0,hq⟩
    obtain ⟨⟨x,y⟩,h,eq⟩ := fail d
    have hx : ∃ t, A x t := ⟨y,Or.inl h⟩
    have hy : ∃ t, A y t := ⟨x,Or.inr h⟩
    change d x = d y at eq
    rw [show d x = _ from dite_eq_left hx, show d y = _ from dite_eq_left hy] at eq
    apply hc _ eq
    change A (e (e.symm ⟨x,hx⟩)).val (e (e.symm ⟨y,hy⟩)).val
    simpa using (show A x y from Or.inl h)
  have cuts : ∀ a b, K.Adj a b → Cut K q a b := by
    intro a b h
    let T := {p ∈ E | ¬ PairOf (f a) (f b) p.1 p.2}
    have nt : ¬ hard T := by
      intro ht
      have r : E ⊆ T := minE (show T ∈ S from ⟨fun p hp => sub p hp.1, ht⟩)
        (show T ⊆ E from fun _ hp => hp.1)
      rcases h with h|h
      · exact (r h).2 (.inl ⟨rfl,rfl⟩)
      · exact (r h).2 (.inr ⟨rfl,rfl⟩)
    unfold hard at nt
    push Not at nt
    obtain ⟨c,hc⟩ := nt
    refine ⟨c ∘ f, fun {x y} he eq => ?_⟩
    by_contra hn
    rcases he with h'|h'
    · exact hc (f x,f y) ⟨h',by simpa [PairOf, f.injective.eq_iff] using hn⟩ eq
    · exact hc (f y,f x) ⟨h',by simp [PairOf, f.injective.eq_iff]; unfold PairOf at hn; tauto⟩ (Eq.symm eq)
  have vert : ∀ a, ∃ c : Fin m → Fin q, ∀ ⦃x y⦄, K.Adj x y → c x = c y → x = a ∨ y = a := by
    intro a
    obtain ⟨y,hy⟩ := (e a).property
    have yt : ∃ t, A y t := ⟨f a,Or.symm hy⟩
    obtain ⟨c,hc⟩ := cuts a (e.symm ⟨y,yt⟩) (by
      change A (e a).val (e (e.symm ⟨y,yt⟩)).val
      simpa using hy)
    exact ⟨c,fun {_ _} h eq => (hc h eq).imp And.left And.right⟩
  refine ⟨m,Fintype.card_subtype_le _,K,?_,f,fun {_ _} h => subA h⟩
  unfold IsChromaticCritical
  rw [Nat.add_sub_cancel]
  refine ⟨?_,nb,vert,cuts⟩
  have hm : Nonempty (Fin m) := by
    by_contra hn
    exact nb ⟨fun _ => ⟨0,hq⟩,fun {x _} => (hn ⟨x⟩).elim⟩
  obtain ⟨a⟩ := hm
  obtain ⟨c,hc⟩ := vert a
  refine ⟨fun i => if i = a then Fin.last q else (c i).castSucc, fun {x y} he eq => ?_⟩
  have ne := he.ne
  dsimp only at eq
  have aux := hc he
  split_ifs at eq <;> grind

end Stiebitz
