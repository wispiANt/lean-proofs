module
public import Tree
public import Position

@[expose] public noncomputable section
namespace Shore
open Set Sum Module
variable {X Y A B : Type*} {p n : ℕ}

lemma tuple_of_marked (v : Y → Vec n) (y : Y) (P : Family Y p)
    (h : marked v y P ≠ ⊥) :
    ∃ t, P t ∧ Function.Injective (Fin.append (fun _ : Fin 1 => y) t) := by
  let R : Family Y (1+p) := fun u => ∃ t, P t ∧ u = Fin.append (fun _ : Fin 1 => y) t
  have le : marked v y P ≤ space ℚ v R := attach_span v y fun a ha => ⟨a,ha,rfl⟩
  obtain ⟨_,⟨t,ht,rfl⟩,hi⟩ := nonzero_copy v (show space ℚ v R ≠ ⊥ from
    fun he => h (eq_bot_iff.mpr (le.trans_eq he)))
  exact ⟨t,ht,hi⟩

variable [Finite X] [Finite Y] [Finite A] [Finite B] [Nonempty A] [Nonempty B]

omit [Finite X] [Finite Y] [Finite A] [Nonempty A] [Nonempty B] in
lemma reserve (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (v : Y → Vec n) (D : Set (A ⊕ B)) (b : B) (hb : inr b ∈ D)
    (x : X) (y : Y) (U : Set X) (hx : x ∉ U) (hg : G x y)
    (h : marked v y (fits G T (D \ {inr b}) (inr b)
      (cols (D \ {inr b})).ncard x y U) ≠ ⊥) :
    Reserved G T D b := by
  classical
  obtain ⟨t,⟨f,g,hf,hu,_,he,ht⟩,hi⟩ := tuple_of_marked v y _ h
  rw [rows_erase] at hf
  refine ⟨x,f,Function.update g b y,by rw [Function.update_self]; exact hg,hf,?_,?_,?_⟩
  · intro a ha eq
    exact hx (eq ▸ (hu a ⟨ha,by simp⟩).1)
  · change InjOn _ (cols D)
    apply injOn_of_ncard_image_eq
    rw [col_insert hb,ht,← Set.range_const (ι := Fin 1),← range_append,
      ncard_range_of_injective hi,Nat.card_fin,count_col hb]
    exact toFinite _
  · intro a ha c hc e
    by_cases eq : c = b
    · subst c
      rw [Function.update_self]
      exact (hu a ⟨ha,by simp⟩).2 e
    rw [Function.update_of_ne eq]
    exact he a ⟨ha,by simp⟩ c ⟨hc,fun hh => eq (inr.inj hh)⟩ e

theorem embed (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (ht : T.IsTree) (hc : Crossing T)
    (hd : ∀ x, Nat.card B ≤ degree G x)
    (he : (Nat.card A - 1) * Nat.card Y < pairs G) : Copies G T := by
  classical
  refine embed_of_reserved G T ht hc hd he ?_
  intro D a b hj hr
  obtain ⟨⟨⟨x,y⟩,_⟩⟩ := (Nat.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt he)).1
  let _ : Nonempty X := ⟨x⟩
  let _ : Nonempty Y := ⟨y⟩
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let k := Nat.card B - 1
  have hk : k+1 = Nat.card B := Nat.sub_add_cancel Nat.card_pos
  have hy : k+1 ≤ Fintype.card Y := by
    rw [hk,← Nat.card_eq_fintype_card]
    exact (hd x).trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  obtain ⟨v,hv⟩ := general_position Y (k+1)
  have bound := tree_cost G T (n := k) v hv hy (fun w => hk ▸ hd w) ht.isAcyclic hc hj
  let S := D \ {inr b}
  have hn : (cols S).ncard ≤ k := by
    have hu := (cols D).ncard_le_card
    have eq : 1 + (cols S).ncard = (cols D).ncard := count_col hj.1
    omega
  have hrows : (rows S).ncard = Nat.card A - 1 := by
    unfold S
    rw [rows_erase,show rows D = univ \ {a} by ext u; simp [rows,hr],
      ncard_sdiff_singleton_of_mem (mem_univ _), ncard_univ]
  have hcost := bound _ rfl hn
  rw [hrows] at hcost
  rw [Nat.card_eq_fintype_card (α := Y)] at he
  obtain ⟨l,w,z,hw,hz⟩ := cost_present G v _ hn _ he hcost
  exact reserve G T v D b hj.1 w z _ (not_before l.val w) hw hz

theorem liu (G : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (ht : T.IsTree) (hc : Crossing T)
    (hb : 2 ≤ Nat.card B)
    (hcdeg : ∀ b : B, 2 ≤ Nat.card {a : A // T.Adj (.inl a) (.inr b)})
    (hd : ∀ x, 2 * Nat.card A - 1 ≤ degree G x)
    (he : (Nat.card A - 1) * Nat.card Y < pairs G) : Copies G T :=
  liu_of_embed G T (embed G T) ht hc hb hcdeg hd he

end Shore
