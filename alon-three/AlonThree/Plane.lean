module

public import Transversals.Placement
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Finite-plane initialization

Count bad interval choices as words with specified coordinates. For distinct
omitted lines we forbid even the selection of their common point by one of
the lines. This stronger condition still costs at most one interval per pair.
-/

namespace AlonThree.Plane
open Finset
open scoped Classical

variable {H J : ℕ}

private noncomputable def event (D : Finset (Fin H)) (test : Fin H → Fin J → Prop) :=
  univ.filter fun w : Fin H → Fin J => ∀ i ∈ D, test i (w i)

/-- Each constrained coordinate has at most one option. -/
private theorem count (D : Finset (Fin H)) (test : Fin H → Fin J → Prop)
    (unique : ∀ i j k, test i j → test i k → j = k) :
    (event D test).card ≤ J^(H-D.card) := by
  let f (w : Fin H → Fin J) : (↑(Dᶜ : Finset (Fin H)) → Fin J) := fun i => w i
  have inj : Set.InjOn f (↑(event D test)) := by
    intro v hv w hw he
    funext i
    by_cases hi : i ∈ D
    · exact unique i _ _ ((mem_filter.mp hv).2 i hi) ((mem_filter.mp hw).2 i hi)
    · exact congrFun he ⟨i,mem_compl.mpr hi⟩
  have h := card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) inj
  simpa [Fintype.card_fun, card_compl] using h

private theorem union_bound {α β : Type} [DecidableEq β] (D : Finset α) (bad : α → Finset β) (n : ℕ)
    (h : ∀ a ∈ D, (bad a).card ≤ n) :
    (D.biUnion bad).card ≤ D.card * n := by
  refine card_biUnion_le.trans ?_
  simpa [sum_const, Nat.nsmul_eq_mul] using sum_le_sum h

/-- Simultaneously avoid unary prohibitions and permit at most four hits
in every row of a second system of tests. -/
theorem choose_word {A L : Type} [Fintype A] [Fintype L]
    (forbid : A → Fin H → Fin J → Prop) (hit : L → Fin H → Fin J → Prop)
    (u : ∀ a i j k, forbid a i j → forbid a i k → j = k)
    (v : ∀ l i j k, hit l i j → hit l i k → j = k)
    (budget : Fintype.card A * (H * J^(H-1)) +
      Fintype.card L * (H.choose 5 * J^(H-5)) < J^H) :
    ∃ w : Fin H → Fin J, (∀ a i, ¬ forbid a i (w i)) ∧
      ∀ l, (univ.filter fun i => hit l i (w i)).card ≤ 4 := by
  let first := fun a => univ.biUnion fun i => event {i} (forbid a)
  let M := powersetCard 5 (univ : Finset (Fin H))
  let second := fun l => M.biUnion fun D => event D (hit l)
  have f : (univ.biUnion first).card ≤ Fintype.card A * (H * J^(H-1)) := by
    rw [← card_univ]
    apply union_bound
    intro a _
    have h := union_bound univ (fun i => event {i} (forbid a)) (J^(H-1))
      (fun i _ => by simpa using count {i} (forbid a) (u a))
    simpa [first] using h
  have g : (univ.biUnion second).card ≤ Fintype.card L * (H.choose 5 * J^(H-5)) := by
    rw [← card_univ]
    apply union_bound
    intro l _
    have h := union_bound M (fun D => event D (hit l)) (J^(H-5)) (by
      intro D hD
      exact (count D _ (v l)).trans (by rw [(mem_powersetCard.mp hD).2]))
    simpa [second, M, card_powersetCard] using h
  have few : (univ.biUnion first ∪ univ.biUnion second).card <
      (univ : Finset (Fin H → Fin J)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add f g)) budget
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨w, ?_, ?_⟩
  · intro a i h
    apply hw
    exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨a, mem_univ _, mem_biUnion.mpr
      ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, by simpa using h⟩⟩⟩))
  · intro l
    by_contra! bad
    obtain ⟨D, sub, size⟩ := exists_subset_card_eq (show 5 ≤ _ from bad)
    apply hw
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨l, mem_univ _, mem_biUnion.mpr
      ⟨D, mem_powersetCard.mpr ⟨subset_univ _, size⟩,
        mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp (sub hi)).2⟩⟩⟩))

abbrev Unit (p : ℕ) := ZMod p × ZMod p
variable {p : ℕ} [Fact p.Prime] {V : Type}

def OnLine (l z : Unit p) : Prop := z.2 = l.1 * z.1 + l.2

/-- The label of a sender is the site in its interval. -/
def point (x : Fin J × V ↪ ZMod p) (l : Unit p) (j : Fin J) (v : V) : Unit p :=
  (x (j,v), l.1 * x (j,v) + l.2)

theorem intersection {x : Fin J × V ↪ ZMod p} {l m : Unit p} {j k : Fin J} {v w : V}
    (ne : l ≠ m) (a : OnLine m (point x l j v)) (b : OnLine m (point x l k w)) :
    (j,v) = (k,w) := by
  change l.1 * x (j,v) + l.2 = m.1 * x (j,v) + m.2 at a
  change l.1 * x (k,w) + l.2 = m.1 * x (k,w) + m.2 at b
  have diff : l.1 - m.1 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    rw [he] at a
    exact ne (Prod.ext he (add_left_cancel a))
  apply x.injective
  apply mul_left_cancel₀ diff
  rw [sub_mul,sub_mul]
  rw [add_comm (m.1 * _) m.2] at a b
  exact (sub_eq_sub_iff_add_eq_add.mpr a).trans (sub_eq_sub_iff_add_eq_add.mpr b).symm

def hits (x : Fin J × V ↪ ZMod p) (om : Fin H ↪ Unit p)
    (m : Unit p) (i : Fin H) (j : Fin J) : Prop :=
  om i ≠ m ∧ ∃ v, OnLine m (point x (om i) j v)

theorem hits_unique (x : Fin J × V ↪ ZMod p) (om : Fin H ↪ Unit p)
    (m : Unit p) (i : Fin H) (j k : Fin J)
    (a : hits x om m i j) (b : hits x om m i k) : j = k := by
  obtain ⟨ne, v, hv⟩ := a
  obtain ⟨_, w, hw⟩ := b
  exact congrArg Prod.fst (intersection ne hv hw)

/-- At each retained line, all marks occur among a set of at most four
sites. The index pairs producing those marks also number at most four. -/
theorem allocate (x : Fin J × V ↪ ZMod p) (om : Fin H ↪ Unit p)
    (budget : 2*H^2*J^(H-1) + p^2*H.choose 5*J^(H-5) < J^H) :
    ∃ w : Fin H → Fin J,
      Function.Injective (fun z : Fin H × V => point x (om z.1) (w z.1) z.2) ∧
      (∀ i v k, point x (om i) (w i) v ≠ om k) ∧
      ∀ m : Unit p, (∀ i, om i ≠ m) →
        ∃ D : Finset (Fin H × V), D.card ≤ 4 ∧
          ∀ i v, OnLine m (point x (om i) (w i) v) → (i,v) ∈ D := by
  let forbid : Fin H ⊕ Fin H → Fin H → Fin J → Prop :=
    Sum.elim (fun k i j => ∃ v, point x (om i) j v = om k)
      (fun k => hits x om (om k))
  have u : ∀ a i j k, forbid a i j → forbid a i k → j = k := by
    rintro (a|a) i j k
    · rintro ⟨v,hv⟩ ⟨z,hz⟩
      have e : x (j,v) = x (k,z) := congrArg Prod.fst (hv.trans hz.symm)
      exact congrArg Prod.fst (x.injective e)
    · exact hits_unique x om (om a) i j k
  obtain ⟨w, avoid, light⟩ := choose_word forbid (hits x om) u (hits_unique x om) (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, ZMod.card]
    convert budget using 1
    ring)
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro ⟨i,v⟩ ⟨k,z⟩ e
    have h : i = k := by
      by_contra ne
      apply avoid (.inr k) i
      refine ⟨om.injective.ne ne,v,?_⟩
      change point x (om i) (w i) v = point x (om k) (w k) z at e
      rw [e]
      rfl
    subst k
    have eq : x (w i,v) = x (w i,z) := congrArg Prod.fst e
    have ev : v = z := congrArg Prod.snd (x.injective eq)
    exact Prod.ext rfl ev
  · exact fun i v k e => avoid (.inl k) i ⟨v,e⟩
  · intro m hm
    let B := univ.filter fun i => hits x om m i (w i)
    have exists_site : ∀ i : B, ∃ v, OnLine m (point x (om i) (w i) v) :=
      fun i => (mem_filter.mp i.property).2.2
    choose site hsite using exists_site
    refine ⟨B.attach.image (fun i => (i.val,site i)), card_image_le.trans ?_, ?_⟩
    · rw [card_attach]
      exact light m
    · intro i v hv
      have hi : i ∈ B := mem_filter.mpr ⟨mem_univ _,hm i,v,hv⟩
      have hs : site ⟨i,hi⟩ = v :=
        congrArg Prod.snd (intersection (x := x) (hm i) (hsite ⟨i,hi⟩) hv)
      exact mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,Prod.ext rfl hs⟩

/-- A single sender pool and marking relation work for every set of H
omissions. The selected senders are distinct and retained, mark every
assigned coordinate and touch at most four sites in any retained line.
The construction uses disjoint images of intervals, without requiring an
order on the site type. -/
theorem system (V : Type) [Fintype V] (room : 2 * (J * Fintype.card V) ≤ p)
    (budget : 2*H^2*J^(H-1) + p^2*H.choose 5*J^(H-5) < J^H) :
    ∃ (senders : Finset (Unit p)) (mark : Unit p → Unit p → V → Prop),
      2 * senders.card ≤ p^2 ∧
      ∀ D : Finset (Unit p), D.card = H →
        ∃ f : (↥D × V) ↪ Unit p,
          (∀ z, f z ∈ senders ∧ f z ∉ D ∧ mark (f z) z.1.val z.2) ∧
          ∀ m ∉ D, ∃ B : Finset V, B.card ≤ 4 ∧ ∀ z v, mark (f z) m v → v ∈ B := by
  obtain ⟨x⟩ : Nonempty (Fin J × V ↪ ZMod p) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
      omega)
  let pool : Finset (Unit p) := univ.image fun a : (Fin J × V) × ZMod p => (x a.1, a.2)
  let mark := fun (z m : Unit p) (v : V) => OnLine m z ∧ ∃ j, z.1 = x (j,v)
  refine ⟨pool, mark, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left 2 (card_image_le (f := fun a : (Fin J × V) × ZMod p =>
      (x a.1, a.2)) (s := univ))).trans
    rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card,
        ← mul_assoc, sq]
    exact Nat.mul_le_mul_right p room
  intro D hD
  let e : D ≃ Fin H := Finset.equivFinOfCardEq hD
  let om : Fin H ↪ Unit p := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have om_e (d : D) : om (e d) = d.val := by
    change (e.symm (e d)).val = d.val
    rw [e.symm_apply_apply]
  obtain ⟨w, inj, good, sparse⟩ := allocate x om budget
  let g : Fin H × V ↪ Unit p := ⟨_,inj⟩
  let f := (e.prodCongr (Equiv.refl V)).toEmbedding.trans g
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨d,v⟩
    change point x (om (e d)) (w (e d)) v ∈ pool ∧
      point x (om (e d)) (w (e d)) v ∉ D ∧ mark (point x (om (e d)) (w (e d)) v) d.val v
    refine ⟨mem_image.mpr ⟨((w (e d),v),_),mem_univ _,rfl⟩,?_,?_,⟨w (e d),rfl⟩⟩
    · intro h
      exact good (e d) v (e ⟨_,h⟩) (om_e ⟨_,h⟩).symm
    · rw [om_e]
      rfl
  · intro m hm
    obtain ⟨T,small,cover⟩ := sparse m (fun i h => hm (h ▸ (e.symm i).property))
    refine ⟨T.image Prod.snd,card_image_le.trans small,?_⟩
    rintro ⟨d,v⟩ u ⟨hon,j,hj⟩
    change x (w (e d),v) = x (j,u) at hj
    have hv : v = u := congrArg Prod.snd (x.injective hj)
    exact mem_image.mpr ⟨(e d,v),cover (e d) v hon,hv⟩


/-- The two strict half-budget estimates suffice after clearing denominators.
For a positive block size the interval count used in the first rise is
`p / 2 / Fintype.card V`. -/
theorem estimates (a p H : ℕ) (many : 5 ≤ H)
    (few : 4*H^2 < p / 2 / a) (rare : 2*p^2*H.choose 5 < (p / 2 / a)^5) :
    let J := p / 2 / a
    2 * (J * a) ≤ p ∧ 2*H^2*J^(H-1) + p^2*H.choose 5*J^(H-5) < J^H := by
  let J := p / 2 / a
  have pos : 0 < J := Nat.zero_lt_of_lt few
  refine ⟨(Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (p / 2) a)).trans
    (Nat.mul_div_le p 2), ?_⟩
  have h₁ := Nat.mul_lt_mul_of_pos_right few (show 0 < J^(H-1) by positivity)
  have h₂ := Nat.mul_lt_mul_of_pos_right rare (show 0 < J^(H-5) by positivity)
  change 4*H^2*J^(H-1) < J*J^(H-1) at h₁
  change 2*p^2*H.choose 5*J^(H-5) < J^5*J^(H-5) at h₂
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ H)] at h₁
  rw [← pow_add, Nat.add_sub_of_le many] at h₂
  change 2*H^2*J^(H-1) + p^2*H.choose 5*J^(H-5) < J^H
  nlinarith only [h₁,h₂]

end AlonThree.Plane
