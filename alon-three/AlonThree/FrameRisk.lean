module

public import AlonThree.Survive
public import AlonThree.RiseFrame

@[expose] public section

/-!
# Risk of a rise with unfilled slots

Sample a full site trial and a slot trial independently in every unit.
Observe only the sites in sender units and only the slot bits elsewhere.
The exact mixed cover identity also applies to sets crossing the two regions.
-/

namespace AlonThree
open Finset Amplify

structure MixedTrial (X P : Type) [DecidableEq X] [DecidableEq P] (p q : ℝ) where
  Ω : Type
  [fin : Fintype Ω]
  [dec : DecidableEq Ω]
  w : Ω → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  sites : Ω → Finset X
  slots : Ω → Finset P
  cover : ∀ E : Finset X, ∀ F : Finset P,
    (∑ i with E ⊆ sites i ∧ F ⊆ slots i, w i) = p^E.card * q^F.card

attribute [instance] MixedTrial.fin MixedTrial.dec

namespace Trial

variable {X P C : Type} [DecidableEq X] [DecidableEq P] {p q : ℝ}
  (t : Trial X p) (z : Trial P q)

noncomputable def pairWeight (a : t.Ω × z.Ω) := t.w a.1 * z.w a.2

theorem pair_nonneg (a : t.Ω × z.Ω) : 0 ≤ pairWeight t z a :=
  mul_nonneg (t.nonneg _) (z.nonneg _)

theorem pair_sum (A : Finset t.Ω) (B : Finset z.Ω) :
    ∑ i ∈ A ×ˢ B, pairWeight t z i = (∑ i ∈ A, t.w i) * ∑ i ∈ B, z.w i := by
  rw [Finset.sum_product, sum_mul]
  exact sum_congr rfl fun x _ => (mul_sum B z.w (t.w x)).symm

theorem pair_total : ∑ i, pairWeight t z i = 1 := by
  simpa [t.total, z.total] using pair_sum t z univ univ

variable [Fintype X] [Fintype P] [Fintype C] [DecidableEq C]

private theorem prod_cover (T : Trial X p) (E : Finset (C × X)) :
    ∏ c : C, (∑ i with (univ.filter fun x => (c,x) ∈ E) ⊆ T.erased i, T.w i) =
      p^E.card := by
  simp_rw [T.cover]
  rw [prod_pow_eq_pow_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (show (E : Set (C × X)).MapsTo Prod.fst
    (univ : Finset C) from fun _ _ => mem_univ _)]
  refine sum_congr rfl fun c _ => ?_
  apply card_bij (fun x _ => (c,x))
  · exact fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨a,v⟩ h
    obtain ⟨hv,rfl⟩ := mem_filter.mp h
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem pair_cover (E : Finset (C × X)) (F : Finset (C × P)) :
    (∑ w : C → t.Ω × z.Ω with
      E ⊆ (product C t).erased (fun c => (w c).1) ∧
      F ⊆ (product C z).erased (fun c => (w c).2),
      weight (fun _ => pairWeight t z) w) = p^E.card * q^F.card := by
  let A (c : C) := univ.filter fun i => (univ.filter fun x => (c,x) ∈ E) ⊆ t.erased i
  let B (c : C) := univ.filter fun i => (univ.filter fun y => (c,y) ∈ F) ⊆ z.erased i
  have eq : (univ.filter fun w : C → t.Ω × z.Ω =>
      E ⊆ (product C t).erased (fun c => (w c).1) ∧
      F ⊆ (product C z).erased (fun c => (w c).2)) = rect (fun c => A c ×ˢ B c) := by
    ext w
    rw [mem_filter, mem_rect, and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨he,hf⟩ c
      exact Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun x hx =>
        (Trial.mem_product t _ c x).mp (he (mem_filter.mp hx).2)⟩,
        mem_filter.mpr ⟨mem_univ _,fun y hy =>
        (Trial.mem_product z _ c y).mp (hf (mem_filter.mp hy).2)⟩⟩
    · intro h
      constructor
      · rintro ⟨c,x⟩ hx
        exact (Trial.mem_product t _ c x).mpr ((mem_filter.mp
          (Finset.mem_product.mp (h c)).1).2 (mem_filter.mpr ⟨mem_univ _,hx⟩))
      · rintro ⟨c,y⟩ hy
        exact (Trial.mem_product z _ c y).mpr ((mem_filter.mp
          (Finset.mem_product.mp (h c)).2).2 (mem_filter.mpr ⟨mem_univ _,hy⟩))
  rw [eq, rect_mass]
  simp_rw [pair_sum]
  rw [prod_mul_distrib, prod_cover, prod_cover]

end Trial

namespace Rise
open Trial

variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]
    {D s L loss : ℕ} {G : SimpleGraph V} {p q : ℝ}
    (S : Finset C) (t : Trial (Fin D × V) p) (z : Trial (Fin D) q)

private theorem restrict_cover {A : Type} [Fintype A] [DecidableEq A] (f : A → Prop)
    [DecidablePred f] (E : Finset {x // f x}) (X : Finset A) :
    E ⊆ (univ.filter fun x => x.val ∈ X) ↔ E.map (Function.Embedding.subtype f) ⊆ X := by
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp (h hx)).2
  · exact fun h x hx => mem_filter.mpr ⟨mem_univ _,h (mem_map.mpr ⟨x,hx,rfl⟩)⟩

noncomputable def frameTrial : MixedTrial (Outer S D V) (Slot S D) p q where
  Ω := C → t.Ω × z.Ω
  w := weight (fun _ => pairWeight t z)
  nonneg := weight_nonneg (fun _ => pair_nonneg t z)
  total := weight_total (fun _ => pair_total t z)
  sites w := univ.filter fun x => x.val ∈ (product C t).erased (fun c => (w c).1)
  slots w := univ.filter fun x => x.val ∈ (product C z).erased (fun c => (w c).2)
  cover := by
    intro E F
    simp_rw [restrict_cover]
    rw [pair_cover,card_map,card_map]

theorem frame_risk (B : Block V G s L loss) {δ : ℝ}
    (hr : ∑ i ∈ t.fail (fun U => ∃ d, B.bad (univ.filter fun v => (d,v) ∈ U)), t.w i ≤ δ)
    (hz : ∑ i ∈ z.fail Finset.Nonempty, z.w i ≤ δ) (M : ℕ) :
    let r := frameTrial S t z
    ∃ K : Finset r.Ω, (∑ w ∈ K, r.w w) ≤ (Fintype.card C * δ)^(M+1) ∧
      ∀ w ∉ K, (frameFaults B (r.sites w) (r.slots w)).card ≤ M := by
  intro r
  let A := t.fail (fun U => ∃ d, B.bad (univ.filter fun v => (d,v) ∈ U))
  let Z := z.fail Finset.Nonempty
  let E (c : C) := if c ∈ S then A ×ˢ (univ : Finset z.Ω) else univ ×ˢ Z
  have he (c : C) : ∑ a ∈ E c, pairWeight t z a ≤ δ := by
    unfold E
    split
    · rw [pair_sum,z.total,mul_one]; exact hr
    · rw [pair_sum,t.total,one_mul]; exact hz
  refine ⟨many (M+1) E, ?_, ?_⟩
  · refine (many_mass (fun _ => pairWeight t z) (fun _ => pair_nonneg t z)
      (fun _ => pair_total t z) E he (M+1)).trans ?_
    rw [mul_pow]
    have pos : 0 ≤ δ := (sum_nonneg fun i _ => z.nonneg i).trans hz
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow (Fintype.card C) (M+1))
      (by positivity)
  · intro w hw
    change C → t.Ω × z.Ω at w
    have small := Nat.le_of_not_gt (mt mem_many.mpr hw)
    refine le_trans (card_le_card ?_) small
    intro c hc
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hc with hf | hs
    · obtain ⟨d,hd⟩ := (mem_faults B).mp hf
      have gen : ∀ v ∈ part ((r.sites w).map (Function.Embedding.subtype _)) c d,
          c ∈ S ∧ (d,v) ∈ t.erased (w c).1 := by
        intro v hv
        obtain ⟨⟨⟨a,e,y⟩,ha⟩,hx,eq⟩ := mem_map.mp (mem_part.mp hv)
        change (a,e,y) = (c,d,v) at eq
        cases eq
        exact ⟨ha, (Trial.mem_product t (fun c => (w c).1) _ _).mp (mem_filter.mp hx).2⟩
      have mem : c ∈ S := by
        by_contra hn
        exact B.good_empty (B.increasing (fun v hv => (hn (gen v hv).1).elim) hd)
      rw [show E c = A ×ˢ univ by simp [E, mem]]
      exact Finset.mem_product.mpr ⟨(t.mem_fail _ _).mpr ⟨d, B.increasing
        (fun v hv => mem_filter.mpr ⟨mem_univ _, (gen v hv).2⟩) hd⟩, mem_univ _⟩
    · obtain ⟨⟨⟨a,d⟩,ha⟩,hx,rfl⟩ := mem_image.mp hs
      change a ∉ S at ha
      change w a ∈ E a
      rw [show E a = univ ×ˢ Z by simp [E, ha]]
      exact Finset.mem_product.mpr ⟨mem_univ _,(z.mem_fail _ _).mpr
        ⟨d, (Trial.mem_product z (fun c => (w c).2) _ _).mp (mem_filter.mp hx).2⟩⟩

end Rise

namespace Stage
open Rise

variable {v b C : ℕ} {c p : ℝ} {a : Stage c v}

/-- The fault bound for a rise with open slots. The same experiment works for
every marking scheme using this set of sender units. -/
theorem Survives.frame_risk (h : Survives a b p)
    (S : Finset (Fin (Stage.units v))) :
    let D := (Stage.units v)^b
    let M := omitCount v / 4
    ∃ r : MixedTrial (Outer S D a.V) (Slot S D) p (slotRate b v),
      ∃ K : Finset r.Ω, (∑ w ∈ K, r.w w) ≤ 1 / 2^(v*M) ∧
        ∀ w ∉ K, (frameFaults a.A (r.sites w) (r.slots w)).card ≤ M := by
  intro D M
  obtain ⟨t,ht⟩ := h
  let u := Trial.product (Fin D) t
  let z := Trial.bernoulli (Fin D) (slotRate_pos b v).le (slotRate_le_one b v)
  let E := many 1 (fun _ : Fin D => t.fail a.A.bad)
  have bound : ∑ i ∈ E, u.w i ≤ (D:ℝ)*slotRate b v := by
    simpa only [Fintype.card_fin,pow_one] using!
      Trial.threshold (C := Fin D) t.w t.nonneg t.total _ ht 1
  have hr : ∑ i ∈ u.fail (fun U => ∃ d, a.A.bad (univ.filter fun v => (d,v) ∈ U)),
      u.w i ≤ (D:ℝ)*slotRate b v := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => u.nonneg i)) bound
    intro i hi
    change Fin D → t.Ω at i
    obtain ⟨d,hd⟩ := (u.mem_fail _ _).mp hi
    refine mem_many.mpr (card_pos.mpr ⟨d,mem_filter.mpr ⟨mem_univ _, (t.mem_fail _ _).mpr ?_⟩⟩)
    have eq : (univ.filter fun x => (d,x) ∈ u.erased i) = t.erased (i d) := by
      ext x
      exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (Trial.mem_product t i d x)
    rwa [eq] at hd
  have hz : ∑ i ∈ z.fail Finset.Nonempty, z.w i ≤ (D:ℝ)*slotRate b v := by
    simpa only [Fintype.card_fin] using z.any Finset.Nonempty (by simp)
  obtain ⟨K, hk, safe⟩ := Rise.frame_risk S u z a.A hr hz M
  rw [Fintype.card_fin, ← mul_assoc] at hk
  exact ⟨frameTrial S u z,K,hk.trans (rise_rate b v M),safe⟩

/-- At a descent the lost open slots carry at most a quarter of the
next slot rate. -/
theorem Survives.frame_margin (h : Survives a b p) (rate : RateBounds b C v)
    (S : Finset (Fin (Stage.units v))) :
    let D := (Stage.units v)^b
    ∃ r : MixedTrial (Outer S D a.V) (Slot S D) p (slotRate b v),
      ∃ K : Finset r.Ω, (∑ w ∈ K, r.w w) ≤ slotRate b (C*v) / 4 ∧
        ∀ w ∉ K, (frameFaults a.A (r.sites w) (r.slots w)).card ≤ omitCount v / 4 := by
  obtain ⟨r,K,hk,good⟩ := h.frame_risk S
  exact ⟨r,K,hk.trans rate.2,good⟩

end Stage
end AlonThree
