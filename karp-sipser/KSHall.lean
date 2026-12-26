module

public import KSCore
public import KSDeficit

@[expose] public section

namespace KS
open Finset
variable {L R : Type} {E H : L → R → Prop} {k : ℕ}

theorem Peels.induced (p : Peels E H k) {u v}
    (l : ∃ w, H u w) (r : ∃ i, H i v) (e : E u v) : H u v := by
  induction p with
  | refl => exact e
  | step _ p ih =>
    obtain ⟨w,hw⟩ := l
    obtain ⟨i,hi⟩ := r
    exact ih ⟨w,hw⟩ ⟨i,hi⟩ ⟨e,(terminal_sub p _ _ hw).2.1,(terminal_sub p _ _ hi).2.2⟩

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
theorem centre_after_cols (p : Peels E H k) {x : L} {v : R}
    (ex : E x v) (live : ∃ u, H u v) (out : ∀ j, ¬ H x j)
    (S : Finset R) (hs : ∀ j ∈ S, ∃ i, H i j) :
    ¬ Exposed (fun i j => E i j ∧ j ∉ S) x := by
  induction p with
  | refl => exact False.elim (out v ex)
  | @step E H u w k h tail ih =>
    obtain ⟨z,hz⟩ := live
    have vw : v ≠ w := (terminal_sub tail _ _ hz).2.2
    have us : w ∉ S := by
      intro hu
      obtain ⟨j,hj⟩ := hs w hu
      exact (terminal_sub tail _ _ hj).2.2 rfl
    have pair : (fun i j => E i j ∧ j ∉ S) u w := ⟨h.1,us⟩
    by_cases xu : x = u
    · subst x
      rcases h.2 with l | r
      · exact False.elim (vw (l v ex))
      exact centre_locked pair (fun i hi => r i hi.1)
    have leaf : Leaf (fun i j => E i j ∧ j ∉ S) u w :=
      ⟨pair, h.2.imp (fun l j e => l j e.1) (fun r i e => r i e.1)⟩
    intro hfree
    have projected := project_cut leaf hfree
    have eq : cut (fun i j => E i j ∧ j ∉ S) u w =
        (fun i j => cut E u w i j ∧ j ∉ S) := by
      funext i j
      simp only [cut]
      exact propext ⟨fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩, fun a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩⟩
    rw [eq] at projected
    exact ih ⟨ex,xu,vw⟩ ⟨z,hz⟩ out hs projected

theorem avoid_after_rows (p : Peels E H k) {S : Finset L} (hs : S ⊆ live H)
    {u v} (hu : u ∈ S) (hv : v ∉ nbr H S)
    (free : v ∈ D (fun j i => E i j ∧ i ∉ S)) : ¬ E u v := by
  intro e
  have out : ∀ i, ¬ H i v := by
    intro i hi
    exact hv (mem_nbr.mpr ⟨u,hu,p.induced (mem_live.mp (hs hu)) ⟨i,hi⟩ e⟩)
  exact centre_after_cols p.reverse (x := v) (v := u) e (mem_live.mp (hs hu))
    out S (fun _ hi => mem_live.mp (hs hi)) (mem_D.mp free)

omit [DecidableEq R] in
theorem active_deficit (H : L → R → Prop) :
    (D H ∩ live H).card + nu H =
      (live H).card + (nbr H (D H ∩ live H)).card := by
  have all : D H ∪ live H = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ live H
    · exact mem_union_right _ hx
    obtain ⟨M,m,eq⟩ := maximum H
    refine mem_union_left _ (mem_D.mpr ⟨M,m,eq,?_⟩)
    intro e he ex
    exact hx (mem_live.mpr ⟨e.2, ex ▸ m.edge e he⟩)
  have same : nbr H (D H ∩ live H) = nbr H (D H) := by
    ext v
    simp only [mem_nbr,mem_inter]
    exact ⟨fun ⟨x,hx,e⟩ => ⟨x,hx.1,e⟩,
      fun ⟨x,hx,e⟩ => ⟨x,⟨hx,mem_live.mpr ⟨v,e⟩⟩,e⟩⟩
  have eq := card_union_add_card_inter (D H) (live H)
  rw [all,card_univ] at eq
  rw [same]
  have := deficit H
  omega

/-- The internal rectangle of a minimal Hall obstruction. -/
structure Rectangle (H : L → R → Prop) (S : Finset L) : Prop where
  size : (nbr H S).card + 1 = S.card
  rows : ∀ i ∈ S, ∃ v ∈ nbr H S, ∃ w ∈ nbr H S, v ≠ w ∧ H i v ∧ H i w
  cols : ∀ j ∈ nbr H S, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ H u j ∧ H v j

omit [DecidableEq R] in
theorem minimal_rectangle (h : Terminal H) (bad : nu H < (live H).card) :
    ∃ S ⊆ D H ∩ live H, Rectangle H S := by
  classical
  let X := D H ∩ live H
  let F := X.powerset.filter fun S => (nbr H S).card < S.card
  have hd : X ∈ F := by
    have a := active_deficit H
    exact mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by unfold X; omega⟩
  obtain ⟨S,hs,minS⟩ := exists_min_image F Finset.card ⟨X,hd⟩
  obtain ⟨ss,lt⟩ := mem_filter.mp hs
  have sx := mem_powerset.mp ss
  have lower (u : L) (hu : u ∈ S) : (S.erase u).card ≤ (nbr H (S.erase u)).card := by
    by_contra! hl
    have he := minS _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sx),hl⟩)
    have := card_erase_add_one hu
    omega
  have sub (u : L) : nbr H (S.erase u) ⊆ nbr H S := by
    intro j hj
    obtain ⟨i,hi,e⟩ := mem_nbr.mp hj
    exact mem_nbr.mpr ⟨i,mem_of_mem_erase hi,e⟩
  refine ⟨S,sx,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_of_lt lt)
    have b := (lower u hu).trans (card_le_card (sub u))
    have := card_erase_add_one hu
    omega
  · intro i hi
    obtain ⟨v,ev⟩ := mem_live.mp (mem_inter.mp (sx hi)).2
    have other : ∃ w, H i w ∧ w ≠ v := by
      by_contra! no
      exact h i v ⟨ev,.inl no⟩
    obtain ⟨w,ew,ne⟩ := other
    exact ⟨v,mem_nbr.mpr ⟨i,hi,ev⟩,w,mem_nbr.mpr ⟨i,hi,ew⟩,ne.symm,ev,ew⟩
  · intro j hj
    obtain ⟨u,hu,eu⟩ := mem_nbr.mp hj
    have eq : nbr H (S.erase u) = nbr H S := by
      have := card_erase_add_one hu
      have := lower u hu
      exact eq_of_subset_of_card_le (sub u) (by omega)
    obtain ⟨v,hv,ev⟩ := mem_nbr.mp (eq.symm ▸ hj : j ∈ nbr H (S.erase u))
    exact ⟨u,hu,v,mem_of_mem_erase hv,(mem_erase.mp hv).1.symm,eu,ev⟩

open scoped Classical in
noncomputable def senders (E : L → R → Prop) (t : ℕ) :=
  univ.filter (KSWarning.full E t)

/-- The Hall set has at most as many rows as the gap between all
exposable rows and the finite-depth certificate count. -/
structure Witness (E H : L → R → Prop) (S : Finset L) : Prop where
  active : S ⊆ live H
  rect : Rectangle H S
  small : ∀ t, S.card + (senders E t).card ≤ (D E).card
  avoid : ∀ u ∈ S, ∀ v, v ∉ nbr H S →
    v ∈ D (fun j i => E i j ∧ i ∉ S) → ¬ E u v

theorem witness_of_shortfall (p : Peels E H k) (h : Terminal H)
    (bad : nu H < (live H).card) : ∃ S, Witness E H S := by
  classical
  obtain ⟨S,sub,r⟩ := minimal_rectangle h bad
  have active : S ⊆ live H := fun _ hi => (mem_inter.mp (sub hi)).2
  refine ⟨S,active,r,?_,fun _ hu _ hv => avoid_after_rows p active hu hv⟩
  intro t
  have dis : Disjoint S (senders E t) := by
    apply disjoint_left.mpr
    intro i hi hw
    obtain ⟨v,ev⟩ := mem_live.mp (active hi)
    exact full_outside p h (mem_filter.mp hw).2 v ev
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro i hi
  apply mem_D.mpr
  rcases mem_union.mp hi with a | b
  · exact p.lift (active a) (mem_D.mp (mem_inter.mp (sub a)).1)
  · exact full_exposed (mem_filter.mp b).2

/-- Deterministic reduction for any complete legal peeling order. -/
theorem exact_or_witnesses (p : Peels E H k) (h : Terminal H)
    (bal : Fintype.card L = Fintype.card R) :
    nu E = Fintype.card L - max (isolates H k) (isolates (rev H) k) ∨
    ((∃ S, Witness E H S) ∧ ∃ T, Witness (rev E) (rev H) T) := by
  by_cases sat : nu H = (live H).card ∨ nu H = (live (rev H)).card
  · exact .inl (peeling_exact p bal sat)
  push Not at sat
  refine .inr ⟨witness_of_shortfall p h ((live_bound H).lt_of_ne sat.1),
    witness_of_shortfall p.reverse h.reverse ?_⟩
  exact (live_bound _).lt_of_ne (by rw [nu_rev]; exact sat.2)

#print axioms exact_or_witnesses
end KS
