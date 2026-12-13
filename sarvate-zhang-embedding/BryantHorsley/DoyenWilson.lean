module

public import BryantHorsley.Basic
public import BryantHorsley.Colouring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley
namespace PSTS

variable {V W X : Type*}

private def Tri (A : PSTS V) (x y z : V) : Prop :=
  x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ ∃ t ∈ A.blocks, x ∈ t ∧ y ∈ t ∧ z ∈ t

private theorem tri_swap {A : PSTS V} {x y z : V} (h : A.Tri x y z) : A.Tri y x z := by
  rcases h with ⟨hn, hm, hk, t, ht, hx, hy, hz⟩
  exact ⟨hn.symm, hk.symm, hm.symm, t, ht, hy, hx, hz⟩

private theorem tri_cycle {A : PSTS V} {x y z : V} (h : A.Tri x y z) : A.Tri y z x := by
  rcases h with ⟨hn, hm, hk, t, ht, hx, hy, hz⟩
  exact ⟨hm, hk, hn, t, ht, hy, hz, hx⟩

private theorem tri_unique {A : PSTS V} {x y z w : V} (h : A.Tri x y z) (k : A.Tri x y w) : z = w := by
  classical
  rcases h with ⟨hn, hyz, hzx, t, ht, hx, hy, hz⟩
  rcases k with ⟨_, hm, hk, s, hs, sx, sy, sw⟩
  have e := A.pair_unique ht hs hn hx hy sx sy
  have hz' : z ∈ s := e ▸ hz
  have ht' := A.eq_triple hs hn hk.symm hm sx sy sw
  obtain rfl | rfl | he : z = x ∨ z = y ∨ z = w := by simpa [ht'] using hz'
  · exact (hzx rfl).elim
  · exact (hyz rfl).elim
  · exact he

private theorem tri_exists {A : PSTS V} (hA : A.Complete) {x y : V} (h : x ≠ y) :
    ∃ z, A.Tri x y z := by
  obtain ⟨t, ht, hx, hy⟩ := hA h
  obtain ⟨z, hz, hzx, hzy⟩ := A.exists_third ht h
  exact ⟨z, h, hzy.symm, hzx, t, ht, hx, hy, hz⟩

private structure TripleRule (X : Type*) where
  rel : X → X → X → Prop
  swap : ∀ ⦃x y z⦄, rel x y z → rel y x z
  cycle : ∀ ⦃x y z⦄, rel x y z → rel y z x
  ne : ∀ ⦃x y z⦄, rel x y z → x ≠ y
  unique : ∀ ⦃x y z w⦄, rel x y z → rel x y w → z = w
  exists_of_ne : ∀ ⦃x y⦄, x ≠ y → ∃ z, rel x y z

private noncomputable def TripleRule.blockSet [Fintype X] (R : TripleRule X) : Finset (Finset X) := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun t =>
    ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x ≠ y → y ≠ z → z ≠ x → R.rel x y z

private theorem TripleRule.triple_mem [Fintype X] (R : TripleRule X) {x y z : X}
    (h : R.rel x y z) : (by classical exact ({x,y,z} : Finset X)) ∈ R.blockSet := by
  classical
  have hxy := R.ne h
  have hyz := R.ne (R.cycle h)
  have hzx := R.ne (R.cycle (R.cycle h))
  simp only [TripleRule.blockSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨by simp [hxy, hyz, hzx.symm], ?_⟩
  intro a ha b hb c hc hab hbc hca
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first
    | contradiction
    | exact h
    | exact R.swap h
    | exact R.cycle h
    | exact R.cycle (R.cycle h)
    | exact R.swap (R.cycle h)
    | exact R.swap (R.cycle (R.cycle h))

private theorem eq_three [DecidableEq X] {t : Finset X} (ht : t.card = 3)
    {x y z : X} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) : t = {x,y,z} := by
  symm
  exact Finset.eq_of_subset_of_card_le (by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption) (by simp [ht, hxy, hyz, hzx.symm])

private noncomputable def TripleRule.toPSTS [Fintype X] (R : TripleRule X) : PSTS X where
  blocks := R.blockSet
  triple := by
    classical
    intro t ht
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
  pair_unique := by
    classical
    intro s t x y hs ht hxy sx sy tx ty
    have hsc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    have htc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    have third (p : Finset X) (hc : p.card = 3) : ∃ z ∈ p, y ≠ z ∧ z ≠ x := by
      by_contra! hn
      have hh : p ⊆ {x,y} := by
        intro z hz
        by_cases he : y = z
        · simp [← he]
        · simp [hn z hz he]
      have hh' := Finset.card_le_card hh
      simp [hc, hxy] at hh'
    obtain ⟨z, sz, hyz, hzx⟩ := third s hsc
    obtain ⟨w, tw, hyw, hwx⟩ := third t htc
    have he := R.unique ((Finset.mem_filter.mp hs).2 x sx y sy z sz hxy hyz hzx)
      ((Finset.mem_filter.mp ht).2 x tx y ty w tw hxy hyw hwx)
    subst w
    exact (eq_three hsc hxy hyz hzx sx sy sz).trans (eq_three htc hxy hyz hzx tx ty tw).symm

private theorem TripleRule.complete [Fintype X] (R : TripleRule X) : R.toPSTS.Complete := by
  classical
  intro x y hxy
  obtain ⟨z, hz⟩ := R.exists_of_ne hxy
  exact ⟨{x,y,z}, R.triple_mem hz, by simp, by simp⟩

/-- Pair data for the points outside a complete subsystem. Each old point supplies a
perfect matching and the remaining pairs are partitioned into triples. -/
structure ExtensionData (V W : Type*) where
  mate : V → W → W
  involution : ∀ x, Function.Involutive (mate x)
  fixedFree : ∀ x a, mate x a ≠ a
  colorUnique : ∀ ⦃x y a⦄, mate x a = mate y a → x = y
  outside : W → W → W → Prop
  swap : ∀ ⦃a b c⦄, outside a b c → outside b a c
  cycle : ∀ ⦃a b c⦄, outside a b c → outside b c a
  ne : ∀ ⦃a b c⦄, outside a b c → a ≠ b
  unique : ∀ ⦃a b c d⦄, outside a b c → outside a b d → c = d
  disjoint : ∀ ⦃a b c⦄, outside a b c → ∀ x, mate x a ≠ b
  covers : ∀ ⦃a b⦄, a ≠ b → (∃ x, mate x a = b) ∨ ∃ c, outside a b c

private def ExtensionData.rel (D : ExtensionData V W) (A : PSTS V) : V ⊕ W → V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y, .inl z => A.Tri x y z
  | .inl x, .inr a, .inr b | .inr a, .inl x, .inr b | .inr a, .inr b, .inl x => D.mate x a = b
  | .inr a, .inr b, .inr c => D.outside a b c
  | _, _, _ => False

private theorem ExtensionData.mate_flip (D : ExtensionData V W) {x : V} {a b : W}
    (h : D.mate x a = b) : D.mate x b = a := h ▸ D.involution x a

private def ExtensionData.rule (D : ExtensionData V W) {A : PSTS V} (hA : A.Complete) :
    TripleRule (V ⊕ W) where
  rel := D.rel A
  swap := by
    rintro (x|a) (y|b) (z|c) h <;> simp only [rel] at h ⊢
    all_goals first | exact tri_swap h | exact D.mate_flip h | exact D.swap h | exact h
  cycle := by
    rintro (x|a) (y|b) (z|c) h <;> simp only [rel] at h ⊢
    all_goals first | exact tri_cycle h | exact D.mate_flip h | exact D.cycle h | exact h
  ne := by
    rintro (x|a) (y|b) (z|c) h <;> simp only [rel] at h
    all_goals first
    | exact fun e => h.1 (Sum.inl.inj e)
    | exact fun e => D.ne h (Sum.inr.inj e)
    | exact fun e => D.fixedFree z a (h.trans (Sum.inr.inj e).symm)
    | simp
  unique := by
    rintro (x|a) (y|b) (z|c) (w|d) h k <;> simp only [rel] at h k
    all_goals first
    | contradiction
    | exact congrArg Sum.inl (tri_unique h k)
    | exact congrArg Sum.inr (h.symm.trans k)
    | exact congrArg Sum.inl (D.colorUnique (h.trans k.symm))
    | exact (D.disjoint k z h).elim
    | exact (D.disjoint h w k).elim
    | exact congrArg Sum.inr (D.unique h k)
  exists_of_ne := by
    rintro (x|a) (y|b) h
    · obtain ⟨z, hz⟩ := tri_exists hA (fun e => h (congrArg Sum.inl e))
      exact ⟨.inl z, hz⟩
    · exact ⟨.inr (D.mate x b), rfl⟩
    · exact ⟨.inr (D.mate y a), rfl⟩
    · rcases D.covers (fun e => h (congrArg Sum.inr e)) with ⟨x, hx⟩ | ⟨c, hc⟩
      · exact ⟨.inl x, hx⟩
      · exact ⟨.inr c, hc⟩

/-- Fill the subsystem with any complete system on its points. -/
theorem ExtensionData.extend [Fintype V] [Fintype W] (D : ExtensionData V W)
    {A : PSTS V} (hA : A.Complete) :
    ∃ B : PSTS (V ⊕ W), B.Complete ∧ Nonempty (A.Embedding B) := by
  classical
  let R := D.rule hA
  refine ⟨R.toPSTS, R.complete, ⟨⟨⟨Sum.inl, Sum.inl_injective⟩, ?_⟩⟩⟩
  intro t ht
  have hpos : 0 < t.card := by rw [A.triple ht]; decide
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hy : ∃ y ∈ t, x ≠ y := by
    by_contra! h
    have hs : t ⊆ {x} := by simpa [Finset.subset_iff, eq_comm] using h
    have hc := Finset.card_le_card hs
    simp [A.triple ht] at hc
  obtain ⟨y, hy, hxy⟩ := hy
  obtain ⟨z, hz, hzx, hzy⟩ := A.exists_third ht hxy
  rw [A.eq_triple ht hxy hzx.symm hzy.symm hx hy hz]
  simp only [Finset.map_insert, Finset.map_singleton]
  have hR := R.triple_mem (x := Sum.inl x) (y := Sum.inl y) (z := Sum.inl z)
    (show A.Tri x y z from ⟨hxy, hzy.symm, hzx, t, ht, hx, hy, hz⟩)
  convert hR using 1 <;> try rfl
  ext p
  simp

/-- Relabel a complete target at its absolute order. -/
theorem embedsAtOrder [Fintype X] {A : PSTS V} {B : PSTS X} (hB : B.Complete)
    (e : A.Embedding B) {n : ℕ} (hn : Fintype.card X = n) :
    ∃ C : PSTS (Fin n), C.Complete ∧ Nonempty (A.Embedding C) := by
  let f := Fintype.equivFinOfCardEq hn
  let g : Finset X ↪ Finset (Fin n) := ⟨Finset.map f.toEmbedding, Finset.map_injective _⟩
  let C : PSTS (Fin n) := {
    blocks := B.blocks.map g
    triple := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.card_map _).trans (B.triple hs)
    pair_unique := by
      intro s t a b hs ht hab sa sb ta tb
      obtain ⟨s₀, hs₀, rfl⟩ := Finset.mem_map.mp hs
      obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.mp ht
      have hm (c : Fin n) (p : Finset X) : c ∈ g p ↔ f.symm c ∈ p := by
        change c ∈ p.map f.toEmbedding ↔ _
        rw [← f.apply_symm_apply c, ← Equiv.toEmbedding_apply, Finset.mem_map']
        simp
      exact congrArg g (B.pair_unique hs₀ ht₀ (f.symm.injective.ne hab)
        ((hm _ _).mp sa) ((hm _ _).mp sb) ((hm _ _).mp ta) ((hm _ _).mp tb)) }
  refine ⟨C, ?_, ⟨⟨e.points.trans f.toEmbedding, ?_⟩⟩⟩
  · intro a b hab
    obtain ⟨t, ht, ha, hb⟩ := hB (f.symm.injective.ne hab)
    exact ⟨g t, Finset.mem_map.mpr ⟨t, ht, rfl⟩,
      Finset.mem_map.mpr ⟨_, ha, f.apply_symm_apply a⟩,
      Finset.mem_map.mpr ⟨_, hb, f.apply_symm_apply b⟩⟩
  · intro t ht
    exact Finset.mem_map.mpr ⟨t.map e.points, e.block_mem ht, (Finset.map_map _ _ _ )⟩

private noncomputable def doubleMate {A : PSTS V} (hA : A.Complete) (x : V) (a : Option V) : Option V := by
  classical
  exact match a with
    | none => some x
    | some y => if h : x = y then none else some (Classical.choose (tri_exists hA h))

private theorem doubleMate_eq {A : PSTS V} (hA : A.Complete) {x y z : V} (h : A.Tri x y z) :
    doubleMate hA x (some y) = some z := by
  classical
  rw [doubleMate, dite_eq_right h.1]
  exact congrArg some (tri_unique (Classical.choose_spec (tri_exists hA h.1)) h)

private theorem doubleMate_tri {A : PSTS V} (hA : A.Complete) {x y z : V}
    (h : doubleMate hA x (some y) = some z) : A.Tri x y z := by
  classical
  by_cases he : x = y
  · simp [doubleMate, he] at h
  · have hx := Classical.choose_spec (tri_exists hA he)
    rw [doubleMate, dite_eq_right he] at h
    exact Option.some.inj h ▸ hx

private noncomputable def doubleData {A : PSTS V} (hA : A.Complete) : ExtensionData V (Option V) where
  mate := doubleMate hA
  involution := by
    classical
    rintro x (_|y)
    · simp [doubleMate]
    · by_cases h : x = y
      · subst y; simp [doubleMate]
      · obtain ⟨z, hz⟩ := tri_exists hA h
        rw [doubleMate_eq hA hz, doubleMate_eq hA (tri_cycle (tri_swap hz))]
  fixedFree := by
    rintro x (_|y) h
    · simp [doubleMate] at h
    · exact (doubleMate_tri hA h).2.1 rfl
  colorUnique := by
    classical
    rintro x y (_|a) h
    · simpa [doubleMate] using h
    · by_cases hx : x = a
      · by_cases hy : y = a
        · exact hx.trans hy.symm
        · simp [doubleMate, hx, hy] at h
      · obtain ⟨z, hz⟩ := tri_exists hA hx
        rw [doubleMate_eq hA hz] at h
        exact tri_unique (tri_cycle hz) (tri_cycle (doubleMate_tri hA h.symm))
  outside := fun _ _ _ => False
  swap := by intro a b c h; exact h
  cycle := by intro a b c h; exact h
  ne := by intro a b c h; exact h.elim
  unique := by intro a b c d h; exact h.elim
  disjoint := by intro a b c h; exact h.elim
  covers := by
    rintro (_|a) (_|b) h
    · exact (h rfl).elim
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inl ⟨a, by simp [doubleMate]⟩
    · obtain ⟨x, hx⟩ := tri_exists hA (fun e => h (congrArg some e))
      exact Or.inl ⟨x, doubleMate_eq hA (tri_cycle (tri_cycle hx))⟩

/-- The doubling case of Theorem 7.1. -/
theorem doyenWilson_double [Fintype V] {A : PSTS V} (hA : A.Complete) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 1)), B.Complete ∧ Nonempty (A.Embedding B) := by
  obtain ⟨B, hB, ⟨e⟩⟩ := (doubleData hA).extend hA
  exact embedsAtOrder hB e (by simp; omega)

private def ExtensionData.reindex (D : ExtensionData X W) (e : V ≃ X) : ExtensionData V W where
  mate x := D.mate (e x)
  involution x := D.involution (e x)
  fixedFree x := D.fixedFree (e x)
  colorUnique := by intro x y a h; exact e.injective (D.colorUnique h)
  outside := D.outside
  swap := D.swap
  cycle := D.cycle
  ne := D.ne
  unique := D.unique
  disjoint := by intro a b c h x; exact D.disjoint h (e x)
  covers := by
    intro a b h
    exact (D.covers h).imp (fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩) id

private abbrev Round (k : ℕ) := ZMod (2 * k + 1)

private theorem round_half (k : ℕ) : (2 : Round k) * (k + 1 : ℕ) = 1 := by
  have h : ((2 * k + 1 : ℕ) : Round k) = 0 := ZMod.natCast_self _
  push_cast at h ⊢
  linear_combination h

private theorem round_mid_inj (k : ℕ) {a b : Round k} (h : 2 * a = 2 * b) : a = b := by
  calc
    a = (2 * a) * (k + 1 : ℕ) := by
      rw [mul_comm (2 : Round k) a, mul_assoc, round_half, mul_one]
    _ = (2 * b) * (k + 1 : ℕ) := by rw [h]
    _ = b := by rw [mul_comm (2 : Round k) b, mul_assoc, round_half, mul_one]

private def roundMate {k : ℕ} (x : Round k) : Option (Round k) → Option (Round k)
  | none => some x
  | some y => if x = y then none else some (2*x-y)

private theorem round_reflect_ne {k : ℕ} {x y : Round k} (h : x ≠ y) : 2*x-y ≠ x := by
  intro he
  apply h
  linear_combination he

private theorem round_inv {k : ℕ} (x : Round k) : Function.Involutive (roundMate x) := by
  rintro (_|y)
  · simp [roundMate]
  · by_cases h : x = y
    · subst y; simp [roundMate]
    · have hn := (round_reflect_ne h).symm
      simp only [roundMate, ite_eq_right h, ite_eq_right hn, Option.some.injEq]
      ring

private theorem round_free {k : ℕ} (x : Round k) (a : Option (Round k)) : roundMate x a ≠ a := by
  cases a with
  | none => simp [roundMate]
  | some y =>
    by_cases h : x = y
    · simp [roundMate, h]
    · simp only [roundMate, ite_eq_right h, ne_eq, Option.some.injEq]
      intro he
      apply h (round_mid_inj k _)
      linear_combination he

private theorem round_unique {k : ℕ} {x y : Round k} {a : Option (Round k)}
    (h : roundMate x a = roundMate y a) : x = y := by
  cases a with
  | none => simpa [roundMate] using h
  | some b =>
    by_cases hx : x = b <;> by_cases hy : y = b
    · exact hx.trans hy.symm
    · simp [roundMate, hx, hy] at h
    · simp [roundMate, hx, hy] at h
    · simp only [roundMate, ite_eq_right hx, ite_eq_right hy, Option.some.injEq] at h
      apply round_mid_inj k
      linear_combination h

private theorem round_covers {k : ℕ} {a b : Option (Round k)} (h : a ≠ b) :
    ∃ x, roundMate x a = b := by
  cases a with
  | none => cases b with
    | none => exact (h rfl).elim
    | some y => exact ⟨y, rfl⟩
  | some y => cases b with
    | none => exact ⟨y, by simp [roundMate]⟩
    | some z =>
      let x : Round k := ((k + 1 : ℕ) : Round k) * (y + z)
      have hx : 2*x = y + z := by rw [show 2*x = (2 * ((k + 1 : ℕ) : Round k)) * (y+z) by
        dsimp [x]; ring, round_half, one_mul]
      have hn : x ≠ y := by
        intro he
        apply h
        congr 1
        rw [he] at hx
        linear_combination hx
      exact ⟨x, by simp [roundMate, hn, hx]⟩

private abbrev GroupPoint (k : ℕ) := Option (Round k) × ZMod 3

private def plusThreeData (k : ℕ) : ExtensionData (Round k × ZMod 3) (GroupPoint k) where
  mate x a := (roundMate x.1 a.1, x.2 - a.2)
  involution := by
    intro ⟨x,i⟩ ⟨a,j⟩
    exact Prod.ext (round_inv x a) (by dsimp; ring)
  fixedFree := fun x a h => round_free x.1 a.1 (congrArg Prod.fst h)
  colorUnique := by
    intro x y a h
    refine Prod.ext (round_unique (congrArg Prod.fst h)) ?_
    have hh := congrArg Prod.snd h
    change x.2 - a.2 = y.2 - a.2 at hh
    linear_combination hh
  outside a b c := a.1 = b.1 ∧ b.1 = c.1 ∧ a.2 ≠ b.2 ∧ b.2 ≠ c.2 ∧ c.2 ≠ a.2
  swap := by
    rintro a b c ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨h₁.symm,h₁.trans h₂,h₃.symm,h₅.symm,h₄.symm⟩
  cycle := by
    rintro a b c ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨h₂,(h₁.trans h₂).symm,h₄,h₅,h₃⟩
  ne := by intro a b c h he; exact h.2.2.1 (congrArg Prod.snd he)
  unique := by
    intro a b c d h j
    refine Prod.ext (h.2.1.symm.trans j.2.1) ?_
    revert h j
    generalize a.2 = p, b.2 = q, c.2 = r, d.2 = s
    have ht : ∀ p q r s : Fin 3, p ≠ q → q ≠ r → r ≠ p → q ≠ s → s ≠ p → r = s := by decide
    exact fun h j => ht p q r s h.2.2.1 h.2.2.2.1 h.2.2.2.2 j.2.2.2.1 j.2.2.2.2
  disjoint := by
    intro a b c h x he
    exact round_free x.1 _ ((congrArg Prod.fst he).trans h.1.symm)
  covers := by
    intro a b h
    by_cases he : a.1 = b.1
    · have hs : a.2 ≠ b.2 := fun e => h (Prod.ext he e)
      have ht : ∀ p q : Fin 3, p ≠ q → ∃ r, q ≠ r ∧ r ≠ p := by decide
      obtain ⟨r, hqr, hrp⟩ := ht _ _ hs
      exact Or.inr ⟨(b.1,r), he,rfl,hs,hqr,hrp⟩
    · obtain ⟨x,hx⟩ := round_covers he
      exact Or.inl ⟨(x,b.2+a.2), Prod.ext hx (by dsimp; ring)⟩

/-- The case with two more points than doubling. The new points are arranged
in groups of three; the intergroup pairs use one-factorizations. -/
theorem doyenWilson_plusThree [Fintype V] {A : PSTS V} (hA : A.Complete)
    (hadm : Fintype.card V % 6 = 3) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 3)), B.Complete ∧ Nonempty (A.Embedding B) := by
  let k := Fintype.card V / 6
  have hu : Fintype.card V = 3 * (2*k+1) := by dsimp [k]; omega
  have hcard : Fintype.card (Round k × ZMod 3) = Fintype.card V := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, hu, Nat.mul_comm]
  let e := (Fintype.equivFinOfCardEq hu).trans
    (Fintype.equivFinOfCardEq (hcard.trans hu)).symm
  obtain ⟨B, hB, ⟨f⟩⟩ := ((plusThreeData k).reindex e).extend hA
  apply embedsAtOrder hB f
  simp [Fintype.card_prod, ZMod.card, hu]
  omega

private def smallMate (i : Fin 7) (a : Fin 12) : Fin 12 :=
  if i.val = 6 then ⟨a.val / 6 * 6 + (a.val + 3) % 6, by omega⟩
  else ⟨(1 - a.val / 6) * 6 + (i.val + 6 - a.val % 6) % 6, by omega⟩

private abbrev smallOutside (a b c : Fin 12) : Prop :=
  a.val / 6 = b.val / 6 ∧ b.val / 6 = c.val / 6 ∧
    a.val % 3 ≠ b.val % 3 ∧ b.val % 3 ≠ c.val % 3 ∧ c.val % 3 ≠ a.val % 3 ∧
    (a.val % 6 / 3 + b.val % 6 / 3 + c.val % 6 / 3) % 2 = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private def smallData : ExtensionData (Fin 7) (Fin 12) where
  mate := smallMate
  involution := by
    change ∀ x a, smallMate x (smallMate x a) = a
    decide +kernel
  fixedFree := by decide +kernel
  colorUnique := by decide +kernel
  outside := smallOutside
  swap := by decide +kernel
  cycle := by decide +kernel
  ne := by decide +kernel
  unique := by decide +kernel
  disjoint := by decide +kernel
  covers := by decide +kernel

/-- The small case needed in the left-hand branch of Lemma 7.4. The
new points split into two octahedra; their complements use seven matchings. -/
theorem doyenWilson_seven_nineteen [Fintype V] {A : PSTS V} (hA : A.Complete)
    (hu : Fintype.card V = 7) :
    ∃ B : PSTS (Fin 19), B.Complete ∧ Nonempty (A.Embedding B) := by
  obtain ⟨B, hB, ⟨f⟩⟩ := (smallData.reindex (Fintype.equivFinOfCardEq hu)).extend hA
  exact embedsAtOrder hB f (by simp [hu])

private def seed (i : Fin 3) : ℕ := if i = 2 then 3 else i.val

private def step (i j : Fin 3) : ℕ := seed j + (3 - seed i)

private theorem seed_le (i : Fin 3) : seed i ≤ 3 := by fin_cases i <;> decide

private theorem step_cast {m : ℕ} (i j : Fin 3) :
    (step i j : ZMod m) = (seed j : ZMod m) - seed i + 3 := by
  rw [step, Nat.cast_add, Nat.cast_sub (seed_le i)]
  ring

private theorem step_lt (i j : Fin 3) : step i j < 7 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem step_unique {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (h : step i j = step k l) : i = k ∧ j = l := by
  have ht : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → step i j = step k l → i = k ∧ j = l := by decide
  exact ht i j k l hij hkl h

private theorem step_ne_center {i j : Fin 3} (h : i ≠ j) : step i j ≠ 3 := by
  have ht : ∀ i j : Fin 3, i ≠ j → step i j ≠ 3 := by decide
  exact ht i j h

/-- The seven offsets reserved in a pair of layers: zero and the six ordered
pair differences of the seed triple. -/
private def SevenOffset {m : ℕ} (d : ZMod m) : Prop :=
  ∃ i : Fin 7, d + 3 = (i.val : ZMod m)

/-- An edge joins points of one layer with a nonzero reserved offset. -/
private def SevenEdge {m : ℕ} (a b : Bool × ZMod m) : Prop :=
  a.1 = b.1 ∧ a.2 ≠ b.2 ∧ SevenOffset (b.2 - a.2)

private def sevenOutside {m : ℕ} (a b c : Bool × ZMod m) : Prop :=
  a.1 = b.1 ∧ b.1 = c.1 ∧ ∃ t : ZMod m, ∃ i j k : Fin 3,
    i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ a.2 = t + seed i ∧ b.2 = t + seed j ∧ c.2 = t + seed k

private theorem seven_swap {m : ℕ} {a b c : Bool × ZMod m} (h : sevenOutside a b c) :
    sevenOutside b a c := by
  rcases h with ⟨hab,hbc,t,i,j,k,hij,hjk,hki,hi,hj,hk⟩
  exact ⟨hab.symm,hab.trans hbc,t,j,i,k,hij.symm,hki.symm,hjk.symm,hj,hi,hk⟩

private theorem seven_cycle {m : ℕ} {a b c : Bool × ZMod m} (h : sevenOutside a b c) :
    sevenOutside b c a := by
  rcases h with ⟨hab,hbc,t,i,j,k,hij,hjk,hki,hi,hj,hk⟩
  exact ⟨hbc,(hab.trans hbc).symm,t,j,k,i,hjk,hki,hij,hj,hk,hi⟩

private theorem sevenOutside_edge {m : ℕ} (hm : 7 ≤ m) {a b c : Bool × ZMod m}
    (h : sevenOutside a b c) : SevenEdge a b := by
  rcases h with ⟨hab,_,t,i,j,k,hij,_,_,hi,hj,_⟩
  have he : b.2 - a.2 + 3 = (step i j : ZMod m) := by
    rw [hi, hj, step_cast]
    ring
  refine ⟨hab, ?_, ⟨⟨step i j, step_lt i j⟩, he⟩⟩
  intro eq
  rw [eq, sub_self, zero_add] at he
  have hv := congrArg ZMod.val he
  change ((3 : ℕ) : ZMod m).val = _ at hv
  rw [ZMod.val_natCast_of_lt (by omega : 3 < m), ZMod.val_natCast_of_lt ((step_lt i j).trans_le hm)] at hv
  exact step_ne_center hij hv.symm

private theorem seven_unique {m : ℕ} (hm : 7 ≤ m) {a b c d : Bool × ZMod m}
    (h : sevenOutside a b c) (h' : sevenOutside a b d) : c = d := by
  rcases h with ⟨_,hbc,t,i,j,k,hij,hjk,hki,hi,hj,hk⟩
  rcases h' with ⟨_,hbd,s,i',j',k',hij',hjk',hki',hi',hj',hk'⟩
  have he : (step i j : ZMod m) = (step i' j' : ZMod m) := by
    rw [step_cast, step_cast]
    linear_combination hj' - hi' - hj + hi
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt ((step_lt i j).trans_le hm),
    ZMod.val_natCast_of_lt ((step_lt i' j').trans_le hm)] at hv
  obtain ⟨rfl,rfl⟩ := step_unique hij hij' hv
  have hh : k = k' := by
    have ht : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → k ≠ i → j ≠ l → l ≠ i → k = l := by decide
    exact ht _ _ _ _ hij hjk hki hjk' hki'
  subst k'
  exact Prod.ext (hbc.symm.trans hbd) (by linear_combination hk - hk' - hi + hi')

private theorem sevenEdge_outside {m : ℕ} {a b : Bool × ZMod m}
    (h : SevenEdge a b) : ∃ c, sevenOutside a b c := by
  obtain ⟨hab, hne, q, hq⟩ := h
  have hq' : q.val ≠ 3 := by
    intro h3
    apply hne
    rw [h3] at hq
    linear_combination -hq
  have ht : ∀ q : Fin 7, q.val ≠ 3 → ∃ i j k : Fin 3,
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ q.val = step i j := by decide
  obtain ⟨i,j,k,hij,hjk,hki,hstep⟩ := ht q hq'
  let t := a.2 - seed i
  refine ⟨(b.1,t + seed k),hab,rfl,t,i,j,k,hij,hjk,hki,?_,?_,rfl⟩
  · dsimp [t]; ring
  · rw [hstep, step_cast] at hq
    dsimp [t]
    linear_combination hq

/-- The order `2u+7` case reduces to factoring the complement of the two
cyclic triangle packings, each generated from the translates of `{0,1,3}`.
This lemma verifies the triangle packing and fills it with any such factors. -/
private theorem doyenWilson_plusSeven_of_factorization [Fintype V] {A : PSTS V} (hA : A.Complete)
    {m : ℕ} (hm : 7 ≤ m) (hcard : 2*m = Fintype.card V + 7)
    (mate : V → (Bool × ZMod m) → Bool × ZMod m)
    (invol : ∀ x, Function.Involutive (mate x))
    (free : ∀ x a, mate x a ≠ a)
    (unique : ∀ ⦃x y a⦄, mate x a = mate y a → x = y)
    (covered : ∀ ⦃a b⦄, a ≠ b → ((∃ x, mate x a = b) ↔ ¬ SevenEdge a b)) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 7)), B.Complete ∧ Nonempty (A.Embedding B) := by
  let _ : NeZero m := ⟨by omega⟩
  let D : ExtensionData V (Bool × ZMod m) := {
    mate := mate
    involution := invol
    fixedFree := free
    colorUnique := unique
    outside := sevenOutside
    swap := by intro a b c h; exact seven_swap h
    cycle := by intro a b c h; exact seven_cycle h
    ne := by
      intro a b c h he
      exact (sevenOutside_edge hm h).2.1 (congrArg Prod.snd he)
    unique := by intro a b c d h j; exact seven_unique hm h j
    disjoint := by
      intro a b c h x hx
      have hn : a ≠ b := fun e => free x a (hx.trans e.symm)
      exact (covered hn).mp ⟨x,hx⟩ (sevenOutside_edge hm h)
    covers := by
      classical
      intro a b h
      by_cases he : SevenEdge a b
      · exact Or.inr (sevenEdge_outside he)
      · exact Or.inl ((covered h).mpr he) }
  obtain ⟨B, hB, ⟨e⟩⟩ := D.extend hA
  apply embedsAtOrder hB e
  simp [Fintype.card_prod, ZMod.card]
  omega

private theorem offset_zero (m : ℕ) : SevenOffset (0 : ZMod m) := ⟨3, by simp⟩

private theorem offset_neg {m : ℕ} {d : ZMod m} (h : SevenOffset d) : SevenOffset (-d) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨⟨6-q.val, by omega⟩, ?_⟩
  change -d + 3 = ((6-q.val : ℕ) : ZMod m)
  rw [Nat.cast_sub (by omega : q.val ≤ 6)]
  push_cast
  linear_combination -hq

private def sevenGraph (m : ℕ) : SimpleGraph (ZMod m) where
  Adj x y := ¬ SevenOffset (y - x)
  symm := by
    constructor
    intro x y h j
    exact h (by simpa [neg_sub] using offset_neg j)
  loopless := by
    constructor
    intro x h
    exact h (by simpa using offset_zero m)

private theorem offset_card {m : ℕ} [NeZero m] (hm : 7 ≤ m) (x : ZMod m) :
    haveI := Classical.decEq (ZMod m)
    haveI : DecidablePred (fun y : ZMod m => SevenOffset (y-x)) := Classical.decPred _
    Fintype.card {y : ZMod m // SevenOffset (y-x)} = 7 := by
  classical
  let f (q : Fin 7) : {y : ZMod m // SevenOffset (y-x)} :=
    ⟨x + q.val - 3, q, by ring⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have hh : (p.val : ZMod m) = q.val := by
        have hh := congrArg Subtype.val he
        change x + (p.val : ZMod m) - 3 = x + q.val - 3 at hh
        linear_combination hh
      apply Fin.ext
      simpa [ZMod.val_natCast_of_lt (p.isLt.trans_le hm), ZMod.val_natCast_of_lt (q.isLt.trans_le hm)] using
        congrArg ZMod.val hh
    · intro ⟨y,q,hq⟩
      refine ⟨q, Subtype.ext ?_⟩
      change x + (q.val : ZMod m) - 3 = y
      linear_combination -hq
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin 7)

section RegularColoring

variable {G : SimpleGraph X} {k : ℕ}

private def edgeAt (G : SimpleGraph X) {x y : X} (h : G.Adj x y) : G.edgeSet :=
  ⟨s(x,y), G.mem_edgeSet.mpr h⟩

private def Named (C : G.lineGraph.Coloring (Fin k)) (x y : X) (i : Fin k) : Prop :=
  ∃ h : G.Adj x y, C (edgeAt G h) = i

private theorem named_symm (C : G.lineGraph.Coloring (Fin k)) {x y : X} {i : Fin k}
    (h : Named C x y i) : Named C y x i := by
  obtain ⟨h, hi⟩ := h
  have e : edgeAt G h.symm = edgeAt G h := Subtype.ext (Sym2.eq_swap)
  exact ⟨h.symm, e ▸ hi⟩

private theorem named_two (C : G.lineGraph.Coloring (Fin k)) {x y z : X} {i : Fin k}
    (h : Named C x y i) (j : Named C x z i) : y = z := by
  obtain ⟨h, hh⟩ := h
  obtain ⟨j, hj⟩ := j
  have he : edgeAt G h = edgeAt G j := by
    by_contra hn
    have hline : G.lineGraph.Adj (edgeAt G h) (edgeAt G j) :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hn,x,Sym2.mem_mk_left x y,Sym2.mem_mk_left x z⟩
    exact (C.map_rel hline) (hh.trans hj.symm)
  have he' : s(x,y) = s(x,z) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (x,y)) (q := (x,z))).mp he' with hh' | hh'
  · exact congrArg Prod.snd hh'
  · exact (h.ne (congrArg Prod.snd hh').symm).elim

private noncomputable def partner (C : G.lineGraph.Coloring (Fin k)) (i : Fin k) (x : X) : X := by
  classical
  exact if h : ∃ y, Named C x y i then h.choose else x

private theorem partner_named (C : G.lineGraph.Coloring (Fin k)) (i : Fin k) {x y : X}
    (h : Named C x y i) : partner C i x = y := by
  classical
  have he : ∃ y, Named C x y i := ⟨y,h⟩
  rw [partner, dite_eq_left he]
  exact named_two C he.choose_spec h

private theorem partner_spec (C : G.lineGraph.Coloring (Fin k)) (i : Fin k) (x : X) :
    Named C x (partner C i x) i ∨ (partner C i x = x ∧ ¬ ∃ y, Named C x y i) := by
  classical
  by_cases h : ∃ y, Named C x y i
  · left
    rw [partner, dite_eq_left h]
    exact h.choose_spec
  · exact Or.inr ⟨by simp [partner, h],h⟩

variable [Fintype X] [DecidableRel G.Adj] in
private theorem missing_unique (C : G.lineGraph.Coloring (Fin k)) (x : X)
    (hdeg : G.degree x + 1 = k) : ∃! i : Fin k, ¬ ∃ y, Named C x y i := by
  classical
  let f : G.neighborSet x ↪ Fin k := ⟨fun y => C (edgeAt G y.2), fun a b h =>
    Subtype.ext (named_two C ⟨a.2,rfl⟩ ⟨b.2,h.symm⟩)⟩
  let S := (Finset.univ : Finset (G.neighborSet x)).map f
  have hS (i : Fin k) : i ∈ S ↔ ∃ y, Named C x y i := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨y,hy⟩,h⟩ => ⟨y,hy,h⟩, fun ⟨y,hy,h⟩ => ⟨⟨y,hy⟩,h⟩⟩
  have hc : Sᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, G.card_neighborSet_eq_degree, Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  have hh (j : Fin k) : (¬ ∃ y, Named C x y j) ↔ j = i := by
    rw [← hS, ← Finset.mem_compl, hi, Finset.mem_singleton]
  exact ⟨i,(hh i).mpr rfl,fun j => (hh j).mp⟩

private noncomputable def layerMate (C : G.lineGraph.Coloring (Fin k)) (i : Fin k)
    (a : Bool × X) : Bool × X := by
  classical
  exact if partner C i a.2 = a.2 then (!a.1,a.2) else (a.1,partner C i a.2)

private theorem layer_partner (C : G.lineGraph.Coloring (Fin k)) {i : Fin k} {a : Bool × X} {y : X}
    (h : Named C a.2 y i) : layerMate C i a = (a.1,y) := by
  classical
  simp [layerMate, partner_named C i h, h.choose.ne.symm]

private theorem layer_missing (C : G.lineGraph.Coloring (Fin k)) {i : Fin k} {a : Bool × X}
    (h : ¬ ∃ y, Named C a.2 y i) : layerMate C i a = (!a.1,a.2) := by
  classical
  simp [layerMate, partner, h]

private theorem layer_inv (C : G.lineGraph.Coloring (Fin k)) (i : Fin k) (a : Bool × X) :
    layerMate C i (layerMate C i a) = a := by
  rcases partner_spec C i a.2 with h | ⟨_,h⟩
  · rw [layer_partner C h, layer_partner C (named_symm C h)]
  · rw [layer_missing C h, layer_missing C (a := (!a.1,a.2)) h]
    simp

variable [Fintype X] [DecidableRel G.Adj] in
private theorem layer_unique (C : G.lineGraph.Coloring (Fin k)) {i j : Fin k} {a : Bool × X}
    (hdeg : G.degree a.2 + 1 = k) (h : layerMate C i a = layerMate C j a) : i = j := by
  rcases partner_spec C i a.2 with hi | ⟨_,hi⟩ <;> rcases partner_spec C j a.2 with hj | ⟨_,hj⟩
  · rw [layer_partner C hi, layer_partner C hj, Prod.mk.injEq] at h
    rcases h.2 with he
    revert hj
    rw [← he]
    rintro ⟨hj,hj'⟩
    exact hi.choose_spec.symm.trans hj'
  · rw [layer_partner C hi, layer_missing C hj] at h
    exact (hi.choose.ne (congrArg Prod.snd h).symm).elim
  · rw [layer_missing C hi, layer_partner C hj] at h
    exact (hj.choose.ne (congrArg Prod.snd h)).elim
  · obtain ⟨l,_,hl⟩ := missing_unique C a.2 hdeg
    exact (hl _ hi).trans (hl _ hj).symm

end RegularColoring

private def crossMate {m : ℕ} (d : ZMod m) (a : Bool × ZMod m) : Bool × ZMod m :=
  (!a.1, if a.1 then a.2 - d else a.2 + d)

private theorem crossMate_inv {m : ℕ} (d : ZMod m) (a : Bool × ZMod m) :
    crossMate d (crossMate d a) = a := by
  rcases a with ⟨_|_,x⟩ <;> simp [crossMate]

private theorem seven_factorization {m : ℕ} [NeZero m] (hm : 7 ≤ m) :
    let I := Fin (m-6) ⊕ {d : ZMod m // d ≠ 0}
    ∃ mate : I → (Bool × ZMod m) → Bool × ZMod m,
      (∀ i, Function.Involutive (mate i)) ∧
      (∀ i a, mate i a ≠ a) ∧
      (∀ ⦃i j a⦄, mate i a = mate j a → i = j) ∧
      (∀ ⦃a b⦄, a ≠ b → ((∃ i, mate i a = b) ↔ ¬ SevenEdge a b)) := by
  classical
  let G := sevenGraph m
  have hdeg (x : ZMod m) : G.degree x = m - 7 := by
    have hc : Fintype.card (G.neighborSet x) = Fintype.card {y : ZMod m // ¬ SevenOffset (y-x)} :=
      Fintype.card_congr (Equiv.refl _)
    rw [← G.card_neighborSet_eq_degree, hc, Fintype.card_subtype_compl, ZMod.card, offset_card hm]
  have hdeg' (x : ZMod m) : G.degree x + 1 = m - 6 := by rw [hdeg]; omega
  have hG : G.maxDegree < m - 6 := by
    obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
    rw [hx,hdeg]; omega
  obtain ⟨C⟩ := Colouring.vizing_aux G _ hG
  refine ⟨Sum.elim (layerMate C) (fun d => crossMate d.val), ?_, ?_, ?_, ?_⟩
  · rintro (i|d) a
    · exact layer_inv C i a
    · exact crossMate_inv d.val a
  · rintro (i|d) a h
    · change layerMate C i a = a at h
      rcases partner_spec C i a.2 with hi | ⟨_,hi⟩
      · rw [layer_partner C hi] at h
        exact hi.choose.ne (congrArg Prod.snd h).symm
      · rw [layer_missing C hi] at h
        simpa using congrArg Prod.fst h
    · change crossMate d.val a = a at h
      simpa [crossMate] using congrArg Prod.fst h
  · have mixed (i : Fin (m-6)) (d : {d : ZMod m // d ≠ 0}) (a : Bool × ZMod m) :
        layerMate C i a ≠ crossMate d.val a := by
      intro h
      rcases partner_spec C i a.2 with hi | ⟨_,hi⟩
      · rw [layer_partner C hi] at h
        simpa [crossMate] using congrArg Prod.fst h
      · rw [layer_missing C hi] at h
        apply d.2
        have hh := congrArg Prod.snd h
        rcases a with ⟨_|_,x⟩ <;> simp [crossMate] at hh <;> linear_combination hh
    rintro (i|d) (j|e) a h
    · exact congrArg Sum.inl (layer_unique C (hdeg' a.2) h)
    · exact (mixed i e a h).elim
    · exact (mixed j d a h.symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      have hh := congrArg Prod.snd h
      change (crossMate d.val a).2 = (crossMate e.val a).2 at hh
      rcases a with ⟨_|_,x⟩ <;> simp [crossMate] at hh <;> linear_combination hh
  · intro a b hab
    constructor
    · rintro ⟨i|d,rfl⟩ h
      · change SevenEdge a (layerMate C i a) at h
        rcases partner_spec C i a.2 with hi | ⟨_,hi⟩
        · rw [layer_partner C hi] at h
          exact hi.choose h.2.2
        · rw [layer_missing C hi] at h
          simpa using h.1
      · change SevenEdge a (crossMate d.val a) at h
        simpa [crossMate] using h.1
    · intro h
      by_cases hs : a.1 = b.1
      · have hd : a.2 ≠ b.2 := fun e => hab (Prod.ext hs e)
        have g : G.Adj a.2 b.2 := fun he => h ⟨hs,hd,he⟩
        exact ⟨Sum.inl (C (edgeAt G g)), (layer_partner C ⟨g,rfl⟩).trans (Prod.ext hs rfl)⟩
      · have hb : (!a.1) = b.1 := by
          cases a with | mk p x => cases b with | mk q y => cases p <;> cases q <;> simp_all
        by_cases hd : a.2 = b.2
        · obtain ⟨i,hi,_⟩ := missing_unique C a.2 (hdeg' a.2)
          exact ⟨Sum.inl i, (layer_missing C hi).trans (Prod.ext hb hd)⟩
        · let d : ZMod m := if a.1 then a.2-b.2 else b.2-a.2
          have hdn : d ≠ 0 := by
            intro he
            apply hd
            rcases a with ⟨_|_,x⟩ <;> simp [d] at he
            · linear_combination -he
            · linear_combination he
          refine ⟨Sum.inr ⟨d,hdn⟩, Prod.ext hb ?_⟩
          change (crossMate d a).2 = b.2
          rcases a with ⟨_|_,x⟩ <;> simp [crossMate,d]

/-- The seven-point excess case used in Theorem 7.5, with the original
system of odd order at least seven. -/
theorem doyenWilson_plusSeven [Fintype V] {A : PSTS V} (hA : A.Complete)
    (hu : 7 ≤ Fintype.card V) (ho : Fintype.card V % 2 = 1) :
    ∃ B : PSTS (Fin (2 * Fintype.card V + 7)), B.Complete ∧ Nonempty (A.Embedding B) := by
  classical
  let m := (Fintype.card V + 7) / 2
  have hm : 7 ≤ m := by dsimp [m]; omega
  have he : 2*m = Fintype.card V + 7 := by dsimp [m]; omega
  let _ : NeZero m := ⟨by omega⟩
  let I := Fin (m-6) ⊕ {d : ZMod m // d ≠ 0}
  have hc : Fintype.card I = Fintype.card V := by
    simp only [I, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      ZMod.card, Fintype.card_subtype_eq]
    omega
  let f : V ≃ I := (Fintype.equivFin V).trans (Fintype.equivFinOfCardEq hc).symm
  obtain ⟨mate,hinv,hfree,huniq,hcover⟩ := seven_factorization hm
  apply doyenWilson_plusSeven_of_factorization hA hm he (fun x => mate (f x))
    (fun x => hinv (f x)) (fun x => hfree (f x))
  · intro x y a h
    exact f.injective (huniq h)
  · intro a b hab
    rw [← hcover hab]
    exact ⟨fun ⟨x,h⟩ => ⟨f x,h⟩, fun ⟨i,h⟩ => ⟨f.symm i, by simpa using h⟩⟩

#print axioms doyenWilson_plusSeven
#print axioms doyenWilson_double
#print axioms doyenWilson_plusThree
#print axioms doyenWilson_seven_nineteen

end PSTS
end BryantHorsley
