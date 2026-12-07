module

public import Frucht.Core

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] {k : ℕ}

/-- The induced graph on the spine vertices, with the ports and markers removed. -/
def spineGraph (H : SimpleGraph (BuildVertex G k)) :=
  H.induce {v | v.IsSpine}

def spineAt (g : G) (p : ArcPoint k) : {v : BuildVertex G k // v.IsSpine} :=
  ⟨.spine g p, g, p, rfl⟩

def spineKey : BuildVertex G k → Option (G × Fin k)
  | .spine g p => some (g, p.1)
  | _ => none

theorem spineWalk_key (s : Fin k → G) {v w} (walk : (spineGraph (buildGraph s)).Walk v w) :
    spineKey v.val = spineKey w.val := by
  induction walk with
  | nil => rfl
  | @cons u v w edge _ ih =>
    refine Eq.trans ?_ ih
    obtain ⟨g, p, hu⟩ := u.property
    obtain ⟨a, q, hv⟩ := v.property
    change buildAdj s u.val v.val at edge
    rw [hu, hv] at edge ⊢
    exact congrArg some (Prod.ext edge.1 edge.2.1)

theorem spine_reachable_from_first (s : Fin k → G) (g : G) (i : Fin k)
    (x : Fin (i.val + 2)) :
    (spineGraph (buildGraph s)).Reachable (spineAt g (ArcPoint.first i)) (spineAt g ⟨i, x⟩) := by
  have go (n : ℕ) (hn : n < i.val + 2) :
      (spineGraph (buildGraph s)).Reachable (spineAt g (ArcPoint.first i)) (spineAt g ⟨i, ⟨n, hn⟩⟩) := by
    induction n with
    | zero => exact ⟨.nil⟩
    | succ n ih =>
      obtain ⟨w⟩ := ih (by omega)
      have step : (spineGraph (buildGraph s)).Adj
          (spineAt g ⟨i, ⟨n, by omega⟩⟩) (spineAt g ⟨i, ⟨n + 1, hn⟩⟩) :=
        ⟨rfl, rfl, Or.inl rfl⟩
      exact ⟨w.append (.cons step .nil)⟩
  exact go x.val x.isLt

/-- R11: within the induced spine graph, two vertices are reachable exactly when
    they are positions of the same arc, indexed by its source and color. -/
theorem spine_reachable_iff (s : Fin k → G) (v w : {v : BuildVertex G k // v.IsSpine}) :
    (spineGraph (buildGraph s)).Reachable v w ↔
      ∃ (g : G) (i : Fin k) (x y : Fin (i.val + 2)),
        v.val = .spine g ⟨i, x⟩ ∧ w.val = .spine g ⟨i, y⟩ := by
  constructor
  · rintro ⟨walk⟩
    obtain ⟨g, ⟨i, x⟩, hv⟩ := v.property
    obtain ⟨a, ⟨j, y⟩, hw⟩ := w.property
    have he := spineWalk_key s walk
    rw [hv, hw] at he
    have hpair : (g, i) = (a, j) := Option.some.inj he
    have hg : g = a := congrArg Prod.fst hpair
    have hi : i = j := congrArg Prod.snd hpair
    subst a
    subst j
    exact ⟨g, i, x, y, hv, hw⟩
  · rintro ⟨g, i, x, y, hv, hw⟩
    rw [show v = spineAt g ⟨i, x⟩ from Subtype.ext hv,
      show w = spineAt g ⟨i, y⟩ from Subtype.ext hw]
    exact (spine_reachable_from_first s g i x).symm.trans (spine_reachable_from_first s g i y)

/-- The spine vertices belonging to the arc of color `i` with source `g`. -/
def arcSpine (g : G) (i : Fin k) : Set (BuildVertex G k) :=
  Set.range fun x : Fin (i.val + 2) => BuildVertex.spine g ⟨i, x⟩

variable [Finite G]

/-- Restriction of a whole-graph automorphism to the induced spine graph. -/
noncomputable def cayleySpineIso (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G) :
    spineGraph (cayleyBuild G) ≃g spineGraph (cayleyBuild G) where
  toEquiv :=
    { toFun := fun v => ⟨f v.val, (cayley_isSpine_apply_iff h f v.val).mpr v.property⟩
      invFun := fun v => ⟨f.symm v.val, (cayley_isSpine_apply_iff h f.symm v.val).mpr v.property⟩
      left_inv := fun v => Subtype.ext (f.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (f.apply_symm_apply v.val) }
  map_rel_iff' := f.map_rel_iff'

omit [Finite G] in
theorem arcSpine_iff_reachable (g : G) (i : Fin k) (s : Fin k → G)
    (v : {v : BuildVertex G k // v.IsSpine}) :
    v.val ∈ arcSpine g i ↔ (spineGraph (buildGraph s)).Reachable (spineAt g (ArcPoint.first i)) v := by
  rw [spine_reachable_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨g, i, (ArcPoint.first i).2, y, rfl, hy.symm⟩
  · rintro ⟨a, j, x, y, hx, hy⟩
    obtain ⟨hg, hp⟩ := BuildVertex.spine.inj hx
    have hi : i = j := congrArg Sigma.fst hp
    subst a
    subst j
    exact ⟨y, hy.symm⟩

/-- R11: every automorphism takes the entire spine of an arc onto an entire arc spine. -/
theorem cayley_image_arcSpine (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (i : Fin (genCount G)) :
    ∃ a j, f '' arcSpine g i = arcSpine a j := by
  let e := cayleySpineIso h f
  let v := spineAt g (ArcPoint.first i)
  obtain ⟨a, ⟨j, y⟩, ha⟩ := (e v).property
  have he : e v = spineAt a ⟨j, y⟩ := Subtype.ext ha
  have pivot : (spineGraph (cayleyBuild G)).Reachable (spineAt a (ArcPoint.first j)) (e v) := by
    rw [he]
    exact spine_reachable_from_first _ a j y
  refine ⟨a, j, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, hx⟩ := hw
    let w' : {v : BuildVertex G (genCount G) // v.IsSpine} := ⟨w, g, ⟨i, x⟩, hx.symm⟩
    have hr := (arcSpine_iff_reachable g i (fun i => (genEquiv G i).val) w').mp ⟨x, hx⟩
    exact (arcSpine_iff_reachable a j _ (e w')).mpr (pivot.trans (hr.map e.toHom))
  · intro hz
    obtain ⟨x, hx⟩ := hz
    let z' : {v : BuildVertex G (genCount G) // v.IsSpine} := ⟨z, a, ⟨j, x⟩, hx.symm⟩
    have hr := (arcSpine_iff_reachable a j (fun i => (genEquiv G i).val) z').mp ⟨x, hx⟩
    have back : (spineGraph (cayleyBuild G)).Reachable v (e.symm z') := by
      have hb := (pivot.symm.trans hr).map e.symm.toHom
      change (spineGraph (cayleyBuild G)).Reachable (e.symm (e v)) (e.symm z') at hb
      rwa [e.symm_apply_apply] at hb
    exact ⟨f.symm z, (arcSpine_iff_reachable g i _ (e.symm z')).mpr back, f.apply_symm_apply z⟩

omit [Group G] [Finite G] in
/-- R12: a path of one-based color `i.val + 1` has one more vertex than its color. -/
theorem arcSpine_card (g : G) (i : Fin k) : Nat.card (arcSpine g i) = i.val + 2 := by
  let e : Fin (i.val + 2) ≃ arcSpine g i := Equiv.ofBijective
    (fun x => ⟨.spine g ⟨i, x⟩, x, rfl⟩) (by
      constructor
      · intro x y hxy
        have hp := (BuildVertex.spine.inj (congrArg Subtype.val hxy)).2
        exact Fin.ext (congrArg (fun p : ArcPoint k => p.2.val) hp)
      · rintro ⟨v, x, rfl⟩
        exact ⟨x, rfl⟩)
  simpa using (Nat.card_congr e).symm

/-- R12: any two arc spines related by the automorphism have the same color. -/
theorem cayley_arcSpine_color (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {i j : Fin (genCount G)} (h : f '' arcSpine g i = arcSpine a j) : i = j := by
  let e : arcSpine g i ≃ arcSpine a j := Equiv.ofBijective
    (fun x => ⟨f x.val, h ▸ Set.mem_image_of_mem f x.property⟩) (by
      constructor
      · intro x y hxy
        exact Subtype.ext (f.injective (congrArg Subtype.val hxy))
      · intro z
        have hz : z.val ∈ f '' arcSpine g i := h.symm ▸ z.property
        obtain ⟨v, hv, hvz⟩ := hz
        exact ⟨⟨v, hv⟩, Subtype.ext hvz⟩)
  have hc := Nat.card_congr e
  rw [arcSpine_card, arcSpine_card] at hc
  exact Fin.ext (by omega)

/-- R11–R12 together: the image arc has the original color. -/
theorem cayley_image_arcSpine_same_color (h : 3 ≤ Nat.card G)
    (f : cayleyBuild G ≃g cayleyBuild G) (g : G) (i : Fin (genCount G)) :
    ∃ a, f '' arcSpine g i = arcSpine a i := by
  obtain ⟨a, j, hj⟩ := cayley_image_arcSpine h f g i
  have hi := cayley_arcSpine_color f hj
  subst j
  exact ⟨a, hj⟩

#print axioms spine_reachable_iff
#print axioms cayley_image_arcSpine
#print axioms arcSpine_card
#print axioms cayley_arcSpine_color
#print axioms cayley_image_arcSpine_same_color

end Frucht
