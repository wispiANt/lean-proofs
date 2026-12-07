module

public import Frucht.Rings
public import Frucht.Paths
public import Frucht.Copies

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] [Finite G]

/-- R13: the unique bridge out of a spine vertex maps its attachment root to the new root. -/
theorem cayley_map_attachment_root (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {p q : ArcPoint (genCount G)}
    (hv : f (.spine g p) = .spine a q) :
    f (.mark g p markerRoot) = .mark a q markerRoot := by
  obtain ⟨b, r, hr⟩ := (cayley_isRoot_apply_iff h f (.mark g p markerRoot)).mpr ⟨g, p, rfl⟩
  have ha : (cayleyBuild G).Adj (.spine g p) (.mark g p markerRoot) := ⟨rfl, rfl, rfl⟩
  have hm := (f.map_adj_iff).mpr ha
  rw [hv, hr] at hm
  change a = b ∧ q = r ∧ markerRoot = markerRoot at hm
  rw [hr, hm.1, hm.2.1]

/-- The restriction of the original graph automorphism to the two rooted marker copies. -/
noncomputable def cayleyMarkerRestrict (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {p q : ArcPoint (genCount G)}
    (hr : f (.mark g p markerRoot) = .mark a q markerRoot) :
    cayleyMarkerCopy g p ≃g cayleyMarkerCopy a q := by
  have transfer (v : BuildVertex G (genCount G)) :
      f v ∈ cayleyMarkerVerts a q ↔ v ∈ cayleyMarkerVerts g p := by
    change (bridgeFree (cayleyBuild G)).Reachable (.mark a q markerRoot) (f v) ↔
      (bridgeFree (cayleyBuild G)).Reachable (.mark g p markerRoot) v
    rw [← hr]
    constructor
    · intro hv
      have hv' : (bridgeFree (cayleyBuild G)).Reachable
          ((bridgeFreeIso f).symm (f (.mark g p markerRoot))) ((bridgeFreeIso f).symm (f v)) :=
        hv.map (bridgeFreeIso f).symm.toHom
      change (bridgeFree (cayleyBuild G)).Reachable
        ((bridgeFreeIso f).symm ((bridgeFreeIso f) (.mark g p markerRoot)))
        ((bridgeFreeIso f).symm ((bridgeFreeIso f) v)) at hv'
      simpa using hv'
    · intro hv
      exact hv.map (bridgeFreeIso f).toHom
  refine f.induce ⟨fun v hv => (transfer v).mpr hv, f.injective.injOn, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := f.surjective w
  exact ⟨v, (transfer v).mp hw, rfl⟩

@[simp] theorem cayleyMarkerRestrict_val (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {p q : ArcPoint (genCount G)}
    (hr : f (.mark g p markerRoot) = .mark a q markerRoot) (v : cayleyMarkerVerts g p) :
    (cayleyMarkerRestrict f hr v).val = f v.val := rfl

@[simp] theorem cayleyMarkerRestrict_root (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {p q : ArcPoint (genCount G)}
    (hr : f (.mark g p markerRoot) = .mark a q markerRoot) :
    cayleyMarkerRestrict f hr (cayleyMarkerRoot g p) = cayleyMarkerRoot a q := Subtype.ext hr

/-- R13: marker kind is preserved at every spine position. -/
theorem cayley_map_attachment_kind (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {p q : ArcPoint (genCount G)}
    (hv : f (.spine g p) = .spine a q) : p.kind = q.kind :=
  marker_iso_kind (((cayleyMarkerCopyIso h g p).symm.trans
    (cayleyMarkerRestrict f (cayley_map_attachment_root h f hv))).trans
    (cayleyMarkerCopyIso h a q))

/-- R13: the unique A attachment of a color is its first position. -/
theorem arcPoint_kind_a_iff {k : ℕ} (p : ArcPoint k) :
    p.kind = .a ↔ p = ArcPoint.first p.1 := by
  constructor
  · intro hk
    refine ArcPoint.eq_of_vals (p := p) (q := ArcPoint.first p.1) rfl ?_
    change p.2.val = 0
    by_contra hn
    simp [ArcPoint.kind, hn] at hk
  · intro hp
    have h0 := congrArg (fun q : ArcPoint k => q.2.val) hp
    simp [ArcPoint.kind, show p.2.val = 0 from h0]

/-- The marked start is preserved when a same-color spine path is transported. -/
theorem cayley_map_arc_first (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {i : Fin (genCount G)} (he : f '' arcSpine g i = arcSpine a i) :
    f (.spine g (ArcPoint.first i)) = .spine a (ArcPoint.first i) := by
  have hm : f (.spine g (ArcPoint.first i)) ∈ arcSpine a i :=
    he ▸ ⟨_, ⟨(ArcPoint.first i).2, rfl⟩, rfl⟩
  obtain ⟨j, hj⟩ := hm
  have hk := (cayley_map_attachment_kind h f hj.symm).symm
  have hq := (arcPoint_kind_a_iff (⟨i, j⟩ : ArcPoint (genCount G))).mp (by simpa [ArcPoint.kind, ArcPoint.first] using hk)
  exact hj.symm.trans (congrArg (BuildVertex.spine a) hq)

theorem arc_port_of_adj {a b : G} {i : Fin (genCount G)} {j : Fin (i.val + 2)}
    {q : RingPort (genCount G)}
    (ha : (cayleyBuild G).Adj (.spine a ⟨i, j⟩) (.port b q)) :
    (⟨i, j⟩ = ArcPoint.first i ∧ b = a ∧ q = (i, false)) ∨
    (⟨i, j⟩ = ArcPoint.last i ∧ b = a * (genEquiv G i).val ∧ q = (i, true)) := by
  obtain ⟨c, flag⟩ := q
  cases flag
  · change b = a ∧ (⟨i, j⟩ : ArcPoint (genCount G)) = ArcPoint.first c at ha
    have hc : i = c := congrArg Sigma.fst ha.2
    subst c
    exact .inl ⟨ha.2, ha.1, rfl⟩
  · change b = a * (genEquiv G c).val ∧ (⟨i, j⟩ : ArcPoint (genCount G)) =
      ArcPoint.last c at ha
    have hc : i = c := congrArg Sigma.fst ha.2
    subst c
    exact .inr ⟨ha.2, ha.1, rfl⟩

theorem arc_first_ne_last {k : ℕ} (i : Fin k) : ArcPoint.first i ≠ ArcPoint.last i := by
  intro he
  have hn := congrArg (fun p : ArcPoint k => p.2.val) he
  change 0 = i.val + 1 at hn
  omega

/-- R14: an oriented arc determines its outgoing and incoming ports, in that order. -/
theorem cayley_map_arc_endPorts (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {i : Fin (genCount G)} (he : f '' arcSpine g i = arcSpine a i) :
    f (.port g (i, false)) = .port a (i, false) ∧
    f (.port (g * (genEquiv G i).val) (i, true)) = .port (a * (genEquiv G i).val) (i, true) := by
  have hfirst := cayley_map_arc_first h f he
  constructor
  · obtain ⟨q, hq⟩ := cayley_ringPerm_port h f g (i, false)
    have hadj : (cayleyBuild G).Adj (.spine g (ArcPoint.first i)) (.port g (i, false)) :=
      ⟨rfl, rfl⟩
    have hm := (f.map_adj_iff).mpr hadj
    rw [hfirst, hq] at hm
    rcases arc_port_of_adj hm with ⟨_, hb, rfl⟩ | ⟨hp, _, _⟩
    · rwa [hb] at hq
    · exact (arc_first_ne_last i hp).elim
  · obtain ⟨q, hq⟩ := cayley_ringPerm_port h f (g * (genEquiv G i).val) (i, true)
    have hmem : f (.spine g (ArcPoint.last i)) ∈ arcSpine a i :=
      he ▸ ⟨_, ⟨(ArcPoint.last i).2, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    change BuildVertex.spine a ⟨i, j⟩ = f (.spine g (ArcPoint.last i)) at hj
    have hadj : (cayleyBuild G).Adj (.spine g (ArcPoint.last i))
        (.port (g * (genEquiv G i).val) (i, true)) := ⟨rfl, rfl⟩
    have hm := (f.map_adj_iff).mpr hadj
    rw [← hj, hq] at hm
    rcases arc_port_of_adj hm with ⟨hp, _, _⟩ | ⟨_, hb, rfl⟩
    · rw [hp, ← hfirst] at hj
      exact (arc_first_ne_last i (BuildVertex.spine.inj (f.injective hj)).2).elim
    · rwa [hb] at hq

/-- R14: the ordered endpoint rings are transported to the ordered endpoint rings; the
    nonidentity generator keeps them distinct, also when it is an involution. -/
theorem cayley_map_arc_endRings (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {i : Fin (genCount G)} (he : f '' arcSpine g i = arcSpine a i) :
    cayleyRingPerm h f g = a ∧
    cayleyRingPerm h f (g * (genEquiv G i).val) = a * (genEquiv G i).val ∧
    a ≠ a * (genEquiv G i).val := by
  obtain ⟨ht, hh⟩ := cayley_map_arc_endPorts h f he
  obtain ⟨_, ht'⟩ := cayley_ringPerm_port h f g (i, false)
  obtain ⟨_, hh'⟩ := cayley_ringPerm_port h f (g * (genEquiv G i).val) (i, true)
  refine ⟨(BuildVertex.port.inj (ht'.symm.trans ht)).1,
    (BuildVertex.port.inj (hh'.symm.trans hh)).1, ?_⟩
  intro hsame
  exact (genEquiv G i).property (mul_left_cancel (show a * (genEquiv G i).val = a * 1 by
    simpa using hsame.symm))

/-- R15: the target of the spine is determined by the permuted tail and the original color. -/
theorem cayley_image_arcSpine_tail (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (i : Fin (genCount G)) : f '' arcSpine g i = arcSpine (cayleyRingPerm h f g) i := by
  obtain ⟨a, he⟩ := cayley_image_arcSpine_same_color h f g i
  rwa [(cayley_map_arc_endRings h f he).1]

/-- R15: the permutation of rings respects every directed generator step. -/
theorem cayleyRingPerm_mul_gen (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (i : Fin (genCount G)) :
    cayleyRingPerm h f (g * (genEquiv G i).val) = cayleyRingPerm h f g * (genEquiv G i).val :=
  (cayley_map_arc_endRings h f (cayley_image_arcSpine_tail h f g i)).2.1

/-- The vertices of the full arc gadget: its two end ports, its spine, and its marker copies. -/
def arcGadget (g : G) (i : Fin (genCount G)) : Set (BuildVertex G (genCount G)) :=
  ({.port g (i, false), .port (g * (genEquiv G i).val) (i, true)} ∪ arcSpine g i) ∪
    ⋃ j : Fin (i.val + 2), cayleyMarkerVerts g ⟨i, j⟩

theorem cayley_image_arc_markers (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    {g a : G} {i : Fin (genCount G)} (he : f '' arcSpine g i = arcSpine a i) :
    f '' (⋃ j : Fin (i.val + 2), cayleyMarkerVerts g ⟨i, j⟩) =
      ⋃ j : Fin (i.val + 2), cayleyMarkerVerts a ⟨i, j⟩ := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨j, hw⟩ := Set.mem_iUnion.mp hw
    have hs : f (.spine g ⟨i, j⟩) ∈ arcSpine a i := he ▸ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨l, hl⟩ := hs
    have hr := cayley_map_attachment_root h f hl.symm
    exact Set.mem_iUnion.mpr ⟨l, (cayleyMarkerRestrict f hr ⟨w, hw⟩).property⟩
  · intro hv
    obtain ⟨l, hv⟩ := Set.mem_iUnion.mp hv
    have hs : .spine a ⟨i, l⟩ ∈ f '' arcSpine g i := he.symm ▸ ⟨l, rfl⟩
    obtain ⟨w, ⟨j, rfl⟩, hj⟩ := hs
    have hr := cayley_map_attachment_root h f hj
    obtain ⟨z, hz⟩ := (cayleyMarkerRestrict f hr).surjective ⟨v, hv⟩
    exact ⟨z.val, Set.mem_iUnion.mpr ⟨j, z.property⟩, congrArg Subtype.val hz⟩

/-- R15: the entire arc gadget goes onto the same-color gadget from the image tail. -/
theorem cayley_image_arcGadget (h : 3 ≤ Nat.card G) (f : cayleyBuild G ≃g cayleyBuild G)
    (g : G) (i : Fin (genCount G)) : f '' arcGadget g i = arcGadget (cayleyRingPerm h f g) i := by
  have he := cayley_image_arcSpine_tail h f g i
  obtain ⟨ht, hh⟩ := cayley_map_arc_endPorts h f he
  rw [arcGadget, arcGadget, Set.image_union, Set.image_union, Set.image_pair, ht, hh, he,
    cayley_image_arc_markers h f he]

#print axioms cayley_image_arcSpine_tail
#print axioms cayleyRingPerm_mul_gen
#print axioms cayley_image_arcGadget
#print axioms cayley_map_arc_endPorts
#print axioms cayley_map_arc_endRings
#print axioms cayley_map_attachment_root
#print axioms cayleyMarkerRestrict_root
#print axioms cayley_map_attachment_kind
#print axioms arcPoint_kind_a_iff
#print axioms cayley_map_arc_first

end Frucht
