module
public import Pieces
public import Reduction

@[expose] public section
namespace Shore
open SimpleGraph Set Sum
variable {V : Type*} {T : SimpleGraph V} {S : Set V} {r : V}

lemma Joined.reroot (h : Joined T S r) {c} (hc : c ∈ S) : Joined T S c := by
  refine ⟨hc,fun P hp step => h.2 P ?_ step⟩
  by_contra hn
  exact h.2 (fun u => ¬ P u) hn (fun u hu v hv e hnu pv =>
    hnu (step v hv u hu e.symm pv)) c hc hp

lemma Joined.connected (h : Joined T S r) : (T.induce S).Connected := by
  let _ : Nonempty S := ⟨⟨r,h.1⟩⟩
  refine Connected.mk fun u v => ?_
  have H := h.reroot u.property
  exact H.2 (fun w => ∀ hw : w ∈ S, (T.induce S).Reachable u ⟨w,hw⟩)
    (fun _ => Reachable.rfl) (fun a ha b hb e ih _ =>
      (ih ha).trans (show (T.induce S).Adj ⟨a,ha⟩ ⟨b,hb⟩ from e).reachable)
    v.val v.property v.property

lemma Joined.remove (h : Joined T S r) {u v} (hv : v ∈ S) (hne : v ≠ u)
    (unique : ∀ w ∈ S, T.Adj u w → w = v) : Joined T (S \ {u}) v := by
  refine ⟨⟨hv,hne⟩,fun P hp step w hw => ?_⟩
  apply (h.reroot hv).2 (fun z => z ≠ u → P z) (fun _ => hp) _ w hw.1 hw.2
  intro a ha b hb e ih hbu
  by_cases eq : a = u
  · subst a
    exact (unique b hb e).symm ▸ hp
  · exact step _ ⟨ha,eq⟩ _ ⟨hb,hbu⟩ e (ih eq)

variable {A B : Type*} [Finite A] [Finite B] [Nontrivial A]
    {G : SimpleGraph (A ⊕ B)}

/-- Strip column leaves until a row leaf a is available. The output D is
the remaining tree after also deleting a, rooted at its neighbour b. -/
theorem strip_aux (ht : G.IsAcyclic) (hc : Crossing G)
    (U : Set (A ⊕ B)) (x : A ⊕ B) (h : Joined G U x)
    (rows : ∀ a, inl a ∈ U)
    (removed : ∀ b, inr b ∉ U → ∃! a, G.Adj (inl a) (inr b)) :
    ∃ (D : Set (A ⊕ B)) (a : A) (b : B), Joined G D (inr b) ∧
      (∀ u, inl u ∈ D ↔ u ≠ a) ∧ (∀ v, inr v ∈ D → G.Adj (inl a) (inr v) → v = b) ∧
      G.Adj (inl a) (inr b) ∧ (∀ v, inr v ∉ D → ∃! u, G.Adj (inl u) (inr v)) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have nt : Nontrivial U := by
    obtain ⟨a,c,hn⟩ := exists_pair_ne A
    exact ⟨⟨⟨_,rows a⟩,⟨_,rows c⟩,fun e => hn (inl.inj (congrArg Subtype.val e))⟩⟩
  let _ := Fintype.ofFinite U
  have tree : (G.induce U).IsTree := ⟨h.connected, ht.induce U⟩
  obtain ⟨⟨u,hu⟩,deg⟩ := tree.exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨v,hv⟩,adj,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp deg
  have e : G.Adj u v := adj
  have un : ∀ w ∈ U, G.Adj u w → w = v :=
    fun w hw he => congrArg Subtype.val (uniq ⟨w,hw⟩ he)
  have rest := h.remove hv e.ne.symm un
  have lt : (U \ {u}).ncard < U.ncard :=
    ncard_lt_ncard ⟨sdiff_subset,fun sub => (sub hu).2 rfl⟩
  cases u with
  | inl a =>
    cases v with
    | inl c => exact (hc.1 a c e).elim
    | inr b =>
      refine ⟨_,a,b,rest,fun w => ?_,fun w hw ew => inr.inj (un _ hw.1 ew),e,?_⟩
      · simp [rows]
      · exact fun w hw => removed w fun he => hw ⟨he,by simp⟩
  | inr b =>
    cases v with
    | inr c => exact (hc.2 b c e).elim
    | inl a =>
      apply strip_aux ht hc _ _ rest (fun w => ⟨rows w,by simp⟩)
      intro c hh
      by_cases eq : c = b
      · subst c
        exact ⟨a,e.symm,fun w ew => inl.inj (un _ (rows w) ew.symm)⟩
      · exact removed c fun he => hh ⟨he,by simpa using eq⟩
termination_by U.ncard
decreasing_by exact lt


section
variable {X Y : Type*} [Finite X] [Finite Y]

/-- A copy of the column-rooted remainder, with an unused adjacent row. -/
def Reserved (H : X → Y → Prop) (T : SimpleGraph (A ⊕ B))
    (D : Set (A ⊕ B)) (b : B) : Prop :=
  ∃ (x : X) (f : A → X) (g : B → Y), H x (g b) ∧
    InjOn f {u | inl u ∈ D} ∧ (∀ u, inl u ∈ D → f u ≠ x) ∧
    InjOn g {v | inr v ∈ D} ∧
    ∀ u, inl u ∈ D → ∀ v, inr v ∈ D → T.Adj (inl u) (inr v) → H (f u) (g v)

omit [Nontrivial A] [Finite X] in
theorem embed_of_reserved [Nonempty A] [Nonempty B]
    (H : X → Y → Prop) (T : SimpleGraph (A ⊕ B)) (ht : T.IsTree) (hc : Crossing T)
    (hd : ∀ x, Nat.card B ≤ degree H x)
    (he : (Nat.card A - 1) * Nat.card Y < pairs H)
    (key : ∀ D : Set (A ⊕ B), ∀ a : A, ∀ b : B, Joined T D (inr b) →
      (∀ u, inl u ∈ D ↔ u ≠ a) → Reserved H T D b) :
    Copies H T := by
  classical
  rcases subsingleton_or_nontrivial A with hs|hn
  · obtain ⟨⟨⟨x,_⟩,_⟩⟩ := (Nat.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt he)).1
    let _ := Fintype.ofFinite B
    let _ := Fintype.ofFinite {y // H x y}
    have le := hd x
    unfold degree at le
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at le
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le le
    exact ⟨⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩,
      g.trans (Function.Embedding.subtype _),fun _ b _ => (g b).property⟩
  obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
  obtain ⟨D,a,b,hj,rows,one,adj,removed⟩ :=
    strip_aux ht.isAcyclic hc univ (inl a₀) (joined_full ht.connected _)
      (fun _ => trivial) (fun _ h => (h trivial).elim)
  obtain ⟨x,f,g,hx,hf,avoid,hg,ok⟩ := key D a b hj rows
  let k := Function.update f a x
  have ka : k a = x := Function.update_self _ _ _
  have ko (u) (hu : u ≠ a) : k u = f u := Function.update_of_ne hu _ _
  have inj : Function.Injective k := by
    intro u w eq
    by_cases hu : u = a
    · subst u
      by_contra h
      exact avoid w ((rows w).mpr (Ne.symm h))
        ((ko w (Ne.symm h)).symm.trans (eq.symm.trans ka))
    by_cases hw : w = a
    · subst w
      exact (avoid u ((rows u).mpr hu) ((ko u hu).symm.trans (eq.trans ka))).elim
    exact hf ((rows u).mpr hu) ((rows w).mpr hw) ((ko u hu).symm.trans (eq.trans (ko w hw)))
  obtain ⟨g',_,e⟩ := restore H (fun u v => T.Adj (inl u) (inr v)) k hd
    {v | inr v ∈ D} g hg (by
      intro v hv u huv
      by_cases hu : u = a
      · subst u
        rw [ka,one v hv huv]
        exact hx
      rw [ko u hu]
      exact ok _ ((rows u).mpr hu) _ hv huv) removed
  exact ⟨⟨k,inj⟩,g',e⟩

end
end Shore
