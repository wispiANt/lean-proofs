module

public import Tuza32.Designs

@[expose] public section

/-!
# Lemma P and Lemma W (Tuza Problem 32 design route), on top of `Designs.lean`

* `boseCore`: deleting the verticals from Bose's STS leaves a 3-GDD of type `3^u` on
  `ZMod u × ZMod 3` (`u` odd): a triangle decomposition of the complete multipartite graph whose
  parts are the fibres of `Prod.fst`.
* `lemmaP`: for `u ≡ 3 (mod 6)`, the classes `P_{d,c} = {T(x,d,a) : x ≡ c (mod 3)}` with
  `3 ∤ d` are parallel classes of the core, pairwise disjoint, and there are at least `u` of them.
* `lemmaW`: for `u ≡ 3 (mod 6)` and every even `h ≤ 8u`, a 3-GDD of type `12^u h^1`, as a
  triangle decomposition of the complete multipartite graph with `u` groups of 12 and one of `h`.
* `lemmaW2`: the weight-2 variant (octahedron fillings), type `6^u h^1` for even `h ≤ 4u`.
* Both are instances of `lemmaW_gen` (any weight `k` with a kernel-checked `Filling k`).

Paper: tuza32-w8-opus-gdd-route/RESULT.md §2B–2D with the fixes of tuza32-w9-sol-read/REVIEW.md
(`I_0` is the XOR Latin square). Standard axioms only; the five `K_{4,4,4}` fillings (k444.json)
and the three octahedron fillings are checked by `decide +kernel`.
-/

namespace Tuza32.Designs

set_option linter.unusedSectionVars false

open Finset

section Tools

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The complete multipartite graph whose parts are the fibres of `g`. -/
def gdd {ι : Type*} (g : α → ι) : SimpleGraph α where
  Adj x y := g x ≠ g y
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem gdd_adj {ι : Type*} (g : α → ι) (x y : α) : (gdd g).Adj x y ↔ g x ≠ g y := Iff.rfl

/-- A decomposition of `G` restricts to a smaller graph `G'` and the blocks that carry its edges. -/
theorem IsTriangleDecomposition.restrict {G G' : SimpleGraph α} {B B' : Finset (Finset α)}
    (h : IsTriangleDecomposition G B) (hsub : B' ⊆ B) (hle : G' ≤ G)
    (hB' : ∀ b ∈ B', ∀ x ∈ b, ∀ y ∈ b, x ≠ y → G'.Adj x y)
    (hcov : ∀ b ∈ B, ∀ x ∈ b, ∀ y ∈ b, G'.Adj x y → b ∈ B') :
    IsTriangleDecomposition G' B' := by
  refine ⟨fun b hb => ⟨(h.1 b (hsub hb)).1, hB' b hb⟩, fun x y hxy => ?_⟩
  obtain ⟨b, ⟨hb, hx, hy⟩, hu⟩ := h.2 x y (hle hxy)
  exact ⟨b, ⟨hcov b hb x hx y hy hxy, hx, hy⟩, fun b' ⟨hb', hx', hy'⟩ => hu b' ⟨hsub hb', hx', hy'⟩⟩

/-- Gluing: if every edge of `G` lies in exactly one piece `P i`, and each piece is decomposed by
`B i`, then the union of the `B i` decomposes `G`. -/
theorem IsTriangleDecomposition.biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph α} (P : ι → SimpleGraph α) (B : ι → Finset (Finset α))
    (hP : ∀ i, IsTriangleDecomposition (P i) (B i))
    (hsub : ∀ i x y, (P i).Adj x y → G.Adj x y)
    (hex : ∀ x y, G.Adj x y → ∃ i, (P i).Adj x y)
    (huniq : ∀ i i' x y, (P i).Adj x y → (P i').Adj x y → i = i') :
    IsTriangleDecomposition G (univ.biUnion B) := by
  refine ⟨fun b hb => ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, -, hb⟩ := Finset.mem_biUnion.1 hb
    obtain ⟨h3, hc⟩ := (hP i).1 b hb
    exact ⟨h3, fun x hx y hy hxy => hsub i x y (hc x hx y hy hxy)⟩
  · obtain ⟨i, hi⟩ := hex x y hxy
    obtain ⟨b, ⟨hb, hx, hy⟩, hu⟩ := (hP i).2 x y hi
    refine ⟨b, ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hb⟩, hx, hy⟩, ?_⟩
    rintro b' ⟨hb', hx', hy'⟩
    obtain ⟨i', -, hb'⟩ := Finset.mem_biUnion.1 hb'
    have hi' : (P i').Adj x y := ((hP i').1 b' hb').2 x hx' y hy' hxy.ne
    obtain rfl := huniq i i' x y hi hi'
    exact hu b' ⟨hb', hx', hy'⟩

/-- Push a decomposition forward along an embedding. -/
theorem IsTriangleDecomposition.map {H : SimpleGraph β} {B : Finset (Finset β)}
    (h : IsTriangleDecomposition H B) (f : β ↪ α) :
    IsTriangleDecomposition (H.map f) (B.image (Finset.map f)) := by
  obtain ⟨hB, hU⟩ := h
  refine ⟨?_, ?_⟩
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
    refine ⟨by rw [Finset.card_map]; exact (hB b hb).1, ?_⟩
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    exact (SimpleGraph.map_adj _ _ _ _).2
      ⟨x', y', (hB b hb).2 x' hx' y' hy' (fun h => hxy (by rw [h])), rfl, rfl⟩
  · intro x y hxy
    obtain ⟨x', y', hadj, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hxy
    obtain ⟨b, ⟨hb, hx, hy⟩, hu⟩ := hU x' y' hadj
    refine ⟨b.map f, ⟨Finset.mem_image.2 ⟨b, hb, rfl⟩, Finset.mem_map_of_mem _ hx,
      Finset.mem_map_of_mem _ hy⟩, ?_⟩
    rintro b'' ⟨hb'', hx'', hy''⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb''
    rw [Finset.mem_map'] at hx'' hy''
    rw [hu c ⟨hc, hx'', hy''⟩]

section Cone

variable {γ : Type*} [DecidableEq γ] [Fintype β]

/-- The cone from the apex `inr c` over all of `β`, plus the perfect matching `z ↦ σ z`. -/
def coneRel (c : γ) (σ : β → β) (x y : β ⊕ γ) : Prop :=
  (x = Sum.inr c ∧ ∃ z, y = Sum.inl z) ∨ ∃ z, x = Sum.inl z ∧ y = Sum.inl (σ z)

def coneG (c : γ) (σ : β → β) : SimpleGraph (β ⊕ γ) := SimpleGraph.fromRel (coneRel c σ)

/-- The triangle `{inr c, inl z, inl (σ z)}`. -/
def coneBlk (c : γ) (σ : β → β) (z : β) : Finset (β ⊕ γ) :=
  {Sum.inr c, Sum.inl z, Sum.inl (σ z)}

def coneB (c : γ) (σ : β → β) : Finset (Finset (β ⊕ γ)) := univ.image (coneBlk c σ)

def coneSel (c : γ) (σ : β → β) : β ⊕ γ → β ⊕ γ → Finset (β ⊕ γ)
  | Sum.inl z, _ => coneBlk c σ z
  | Sum.inr _, Sum.inl z => coneBlk c σ z
  | Sum.inr _, Sum.inr _ => ∅

/-- Coning a fixed-point-free involution (a perfect matching) to one apex. -/
theorem cone_isTD (c : γ) (σ : β → β) (hinv : ∀ z, σ (σ z) = z) (hfix : ∀ z, σ z ≠ z) :
    IsTriangleDecomposition (coneG c σ) (coneB c σ) := by
  have hsw : ∀ z, coneBlk c σ (σ z) = coneBlk c σ z := by
    intro z; simp only [coneBlk, hinv]; congr 1; exact Finset.pair_comm _ _
  apply IsTriangleDecomposition.of_selector (coneSel c σ)
  · intro b hb
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨?_, ?_⟩
    · rw [Finset.card_eq_three]
      exact ⟨_, _, _, by simp, by simp, by simpa using (hfix z).symm, rfl⟩
    · intro x hx y hy hxy
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy, ?_⟩
      simp only [coneBlk, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy
        | exact Or.inl (Or.inl ⟨rfl, _, rfl⟩)
        | exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
        | exact Or.inl (Or.inr ⟨_, rfl, rfl⟩)
        | exact Or.inr (Or.inr ⟨_, rfl, rfl⟩)
  · intro x y hxy
    obtain ⟨-, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
    · rcases h with ⟨rfl, z, rfl⟩ | ⟨z, rfl, rfl⟩
      · exact ⟨mem_image_of_mem _ (mem_univ z), by simp [coneSel, coneBlk],
          by simp [coneSel, coneBlk]⟩
      · exact ⟨mem_image_of_mem _ (mem_univ z), by simp [coneSel, coneBlk],
          by simp [coneSel, coneBlk]⟩
    · rcases h with ⟨rfl, z, rfl⟩ | ⟨z, rfl, rfl⟩
      · exact ⟨mem_image_of_mem _ (mem_univ z), by simp [coneSel, coneBlk],
          by simp [coneSel, coneBlk]⟩
      · exact ⟨mem_image_of_mem _ (mem_univ (σ z)), by simp [coneSel, coneBlk],
          by simp [coneSel, coneBlk, hinv]⟩
  · intro b hb x hx y hy hxy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hb
    simp only [coneBlk, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | rfl
      | exact hsw z

end Cone

end Tools

/-! ## The Bose core: a 3-GDD of type `3^w` -/

section Core

variable {w : ℕ} [NeZero w]

theorem two_inv (hw : w % 2 = 1) : 2 * (((w + 1) / 2 : ℕ) : ZMod w) = 1 := by
  have h1 : 2 * ((w + 1) / 2) = w + 1 := by omega
  have h2 : ((2 * ((w + 1) / 2) : ℕ) : ZMod w) = ((w + 1 : ℕ) : ZMod w) := by rw [h1]
  push_cast at h2
  rw [h2, ZMod.natCast_self, zero_add]

variable (w) in
/-- The Bose triangles `T(x,d,a)` with `d ≠ 0` (Bose's STS without its verticals). -/
def coreBlocks : Finset (Finset (ZMod w × ZMod 3)) :=
  (univ.filter fun p : ZMod w × ZMod w × ZMod 3 => p.2.1 ≠ 0).image
    fun p => boseT p.1 p.2.1 p.2.2

variable (w) in
/-- Canonical differences: `0 < d.val` and `2 d.val < w`. -/
def Pos (d : ZMod w) : Prop := 0 < d.val ∧ 2 * d.val < w

instance : DecidablePred (Pos w) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem Pos.ne_zero {d : ZMod w} (h : Pos w d) : d ≠ 0 := by
  rintro rfl; simp [Pos] at h

theorem Pos.add_ne_zero {d d' : ZMod w} (h : Pos w d) (h' : Pos w d') : d + d' ≠ 0 := by
  intro h0
  have := congrArg ZMod.val h0
  unfold Pos at h h'
  rw [ZMod.val_add, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem pos_or_neg (hw : w % 2 = 1) {d : ZMod w} (hd : d ≠ 0) : Pos w d ∨ Pos w (-d) := by
  have hv := ZMod.val_lt d
  have h0 : d.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
  unfold Pos; rw [ZMod.neg_val, ite_eq_right hd]; omega

/-- Oriented core triangles: `(x, d, a)` with `d` canonical. -/
abbrev Idx (w : ℕ) := ZMod w × {d : ZMod w // Pos w d} × ZMod 3

/-- The three corners of `T(x,d,a)`: role 0 is `(x−d,a)`, role 1 `(x+d,a)`, role 2 `(x,a+1)`. -/
def pt (τ : Idx w) : Fin 3 → ZMod w × ZMod 3
  | 0 => (τ.1 - τ.2.1.1, τ.2.2)
  | 1 => (τ.1 + τ.2.1.1, τ.2.2)
  | 2 => (τ.1, τ.2.2 + 1)

/-- The block of an oriented triangle. -/
def bT (τ : Idx w) : Finset (ZMod w × ZMod 3) := boseT τ.1 τ.2.1.1 τ.2.2

theorem fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp

theorem mem_bT {τ : Idx w} {p : ZMod w × ZMod 3} : p ∈ bT τ ↔ ∃ r, pt τ r = p := by
  constructor
  · intro hp
    simp only [bT, boseT, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨r, rfl⟩
    rcases fin3_cases r with rfl | rfl | rfl <;> simp [bT, boseT, pt]

theorem mem_core (hw : w % 2 = 1) {b : Finset (ZMod w × ZMod 3)} :
    b ∈ coreBlocks w ↔ ∃ τ : Idx w, bT τ = b := by
  simp only [coreBlocks, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, d, a⟩, hd, rfl⟩
    rcases pos_or_neg hw hd with hp | hn
    · exact ⟨(x, ⟨d, hp⟩, a), rfl⟩
    · exact ⟨(x, ⟨-d, hn⟩, a), boseT_neg x d a⟩
  · rintro ⟨⟨x, ⟨d, hd⟩, a⟩, rfl⟩
    exact ⟨(x, d, a), hd.ne_zero, rfl⟩

theorem bT_mem_bose (hw : w % 2 = 1) (τ : Idx w) : bT τ ∈ boseBlocksW w :=
  mem_union_right _ ((mem_core hw).2 ⟨τ, rfl⟩)

/-- Distinct corners of a core triangle lie in distinct groups. -/
theorem pt_cross (hw : w % 2 = 1) (τ : Idx w) {r s : Fin 3} (hrs : r ≠ s) :
    (pt τ r).1 ≠ (pt τ s).1 := by
  have hc := two_inv hw
  obtain ⟨x, ⟨d, hd⟩, a⟩ := τ
  have h2 := two_ne_zero_of hc hd.ne_zero
  have h0 := hd.ne_zero
  rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hrs
    | (intro e; simp only [pt] at e
       first
       | exact h2 (by linear_combination -e)
       | exact h2 (by linear_combination e)
       | exact h0 (by linear_combination -e)
       | exact h0 (by linear_combination e))

theorem pt_inj (hw : w % 2 = 1) (τ : Idx w) {r s : Fin 3} (h : pt τ r = pt τ s) : r = s := by
  by_contra hrs; exact pt_cross hw τ hrs (congrArg Prod.fst h)

/-- An oriented core triangle is determined by its block. -/
theorem bT_inj {τ τ' : Idx w} (h : bT τ = bT τ') : τ = τ' := by
  obtain ⟨x, ⟨d, hd⟩, a⟩ := τ
  obtain ⟨x', ⟨d', hd'⟩, a'⟩ := τ'
  have h1 : (x, a + 1) ∈ boseT x' d' a' := by
    have : (x, a + 1) ∈ bT (x, ⟨d, hd⟩, a) := by simp [bT, boseT]
    rw [h] at this; exact this
  have h2 : (x - d, a) ∈ boseT x' d' a' := by
    have : (x - d, a) ∈ bT (x, ⟨d, hd⟩, a) := by simp [bT, boseT]
    rw [h] at this; exact this
  simp only [boseT, mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨-, h1a⟩ | ⟨-, h1a⟩ | ⟨h1x, h1a⟩
  · subst h1a
    rcases h2 with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact absurd e (z3_ne_succ a)
    · exact absurd e (z3_ne_succ a)
    · exact absurd e (z3_ne_succ_succ a)
  · subst h1a
    rcases h2 with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact absurd e (z3_ne_succ a)
    · exact absurd e (z3_ne_succ a)
    · exact absurd e (z3_ne_succ_succ a)
  · subst h1x
    have ha : a = a' := add_right_cancel h1a
    subst ha
    rcases h2 with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, e⟩
    · have : d = d' := by linear_combination -e
      subst this; rfl
    · exact absurd (by linear_combination -e) (hd.add_ne_zero hd')
    · exact absurd e (z3_ne_succ a)

/-- **Bose core**: for odd `w`, the Bose triangles decompose the complete multipartite graph with
parts `{x} × ZMod 3`, i.e. they form a 3-GDD of type `3^w`. -/
theorem boseCore (hw : w % 2 = 1) :
    IsTriangleDecomposition (gdd (Prod.fst : ZMod w × ZMod 3 → ZMod w)) (coreBlocks w) := by
  have hc := two_inv hw
  refine (bose_isSTS hc).restrict (fun b hb => mem_union_right _ hb) le_top ?_ ?_
  · intro b hb x hx y hy hxy
    obtain ⟨τ, rfl⟩ := (mem_core hw).1 hb
    obtain ⟨r, rfl⟩ := mem_bT.1 hx
    obtain ⟨s, rfl⟩ := mem_bT.1 hy
    exact (gdd_adj _ _ _).2 (pt_cross hw τ (r := r) (s := s) (fun e => hxy (by rw [e])))
  · intro b hb x hx y hy hxy
    rcases mem_union.1 hb with hb | hb
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hb
      exact absurd ((mem_boseV.1 hx).trans (mem_boseV.1 hy).symm) ((gdd_adj _ _ _).1 hxy)
    · exact hb

/-- Every cross pair lies on some oriented core triangle. -/
theorem orient_exists (hw : w % 2 = 1) {p q : ZMod w × ZMod 3} (h : p.1 ≠ q.1) :
    ∃ τ : Idx w, ∃ r s, pt τ r = p ∧ pt τ s = q := by
  obtain ⟨b, ⟨hb, hp, hq⟩, -⟩ := (boseCore hw).2 p q ((gdd_adj _ _ _).2 h)
  obtain ⟨τ, rfl⟩ := (mem_core hw).1 hb
  obtain ⟨r, hr⟩ := mem_bT.1 hp
  obtain ⟨s, hs⟩ := mem_bT.1 hq
  exact ⟨τ, r, s, hr, hs⟩

/-- Two corners in distinct roles determine the oriented core triangle. -/
theorem orient_uniq (hw : w % 2 = 1) {τ τ' : Idx w} {r s r' s' : Fin 3} (hrs : r ≠ s)
    (h1 : pt τ r = pt τ' r') (h2 : pt τ s = pt τ' s') : τ = τ' := by
  have hc := two_inv hw
  have hne : pt τ r ≠ pt τ s := fun e => pt_cross hw τ hrs (congrArg Prod.fst e)
  obtain ⟨b, -, hu⟩ := (bose_isSTS hc).2 (pt τ r) (pt τ s) ((SimpleGraph.top_adj _ _).2 hne)
  have e1 := hu (bT τ) ⟨bT_mem_bose hw τ, mem_bT.2 ⟨r, rfl⟩, mem_bT.2 ⟨s, rfl⟩⟩
  have e2 := hu (bT τ') ⟨bT_mem_bose hw τ', mem_bT.2 ⟨r', h1.symm⟩, mem_bT.2 ⟨s', h2.symm⟩⟩
  exact bT_inj (e1.trans e2.symm)

end Core

end Tuza32.Designs

/-! ## Lemma P: parallel classes of the core for `u ≡ 3 (mod 6)` -/

namespace Tuza32.Designs

set_option linter.unusedSectionVars false

open Finset

section ParClass

variable {u : ℕ}

/-- The difference of an oriented triangle, as a natural number in `[1, (u-1)/2]`. -/
def dv (τ : Idx u) : ℕ := (τ.2.1.1 : ZMod u).val

theorem dv_pos (τ : Idx u) : 0 < dv τ := τ.2.1.2.1
theorem dv_lt (τ : Idx u) : 2 * dv τ < u := τ.2.1.2.2

variable [NeZero u]

/-- `τ` lies in the class `P_{d,c}`: difference `d` and centre `x ≡ c (mod 3)`. -/
def inC (d c : ℕ) (τ : Idx u) : Prop := dv τ = d ∧ τ.1.val % 3 = c

theorem val_add_mod3 (h3 : 3 ∣ u) (x y : ZMod u) : (x + y).val % 3 = (x.val + y.val) % 3 := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ h3]

theorem val_sub_mod3 (h3 : 3 ∣ u) (x y : ZMod u) :
    (x - y).val % 3 = (x.val + 2 * y.val) % 3 := by
  have := val_add_mod3 h3 (x - y) y
  rw [sub_add_cancel] at this
  omega

/-- The offset of the centre from the corner in role `r`, in units of `d`. -/
def ro : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0

theorem pt_key (h3 : 3 ∣ u) (τ : Idx u) (r : Fin 3) :
    τ.1.val % 3 = ((pt τ r).1.val + ro r * dv τ) % 3 := by
  obtain ⟨x, ⟨d, hd⟩, a⟩ := τ
  rcases fin3_cases r with rfl | rfl | rfl <;> simp only [pt, ro, dv]
  · have := val_add_mod3 h3 (x - d) d
    rw [sub_add_cancel] at this
    omega
  · have := val_sub_mod3 h3 (x + d) d
    rw [add_sub_cancel_right] at this
    omega
  · simp

theorem pt_det {τ τ' : Idx u} {r : Fin 3} (h : pt τ r = pt τ' r) (hd : τ.2.1 = τ'.2.1) :
    τ = τ' := by
  obtain ⟨x, ⟨d, hd1⟩, a⟩ := τ
  obtain ⟨x', ⟨d', hd1'⟩, a'⟩ := τ'
  simp only [Subtype.mk.injEq] at hd
  subst hd
  rcases fin3_cases r with rfl | rfl | rfl <;> simp only [pt, Prod.mk.injEq] at h
  · obtain ⟨h1, rfl⟩ := h
    have : x = x' := by linear_combination h1
    subst this; rfl
  · obtain ⟨h1, rfl⟩ := h
    have : x = x' := by linear_combination h1
    subst this; rfl
  · obtain ⟨rfl, h2⟩ := h
    have : a = a' := add_right_cancel h2
    subst this; rfl

/-- Within a class `P_{d,c}` with `3 ∤ d`, a point fixes its triangle and its role. -/
theorem inC_uniq (h3 : 3 ∣ u) {d c : ℕ} (hd3 : d % 3 ≠ 0) {τ τ' : Idx u} {r r' : Fin 3}
    (h : inC d c τ) (h' : inC d c τ') (e : pt τ r = pt τ' r') : τ = τ' ∧ r = r' := by
  have k1 := pt_key h3 τ r
  have k2 := pt_key h3 τ' r'
  rw [h.1, h.2] at k1
  rw [h'.1, h'.2, ← e] at k2
  have hr : r = r' := by
    rcases fin3_cases r with rfl | rfl | rfl <;> rcases fin3_cases r' with rfl | rfl | rfl <;>
      simp only [ro] at k1 k2 <;> first | rfl | omega
  subst hr
  refine ⟨pt_det e (Subtype.ext (ZMod.val_injective _ ?_)), rfl⟩
  exact h.1.trans h'.1.symm

/-- **Parallel class.** For `u ≡ 3 (mod 6)`, `0 < d`, `2d < u`, `3 ∤ d` and `c < 3`, every point
lies on exactly one triangle of `P_{d,c}`, in exactly one role. -/
theorem inC_parallel (hu : u % 6 = 3) {d c : ℕ} (hd0 : 0 < d) (hd : 2 * d < u)
    (hd3 : d % 3 ≠ 0) (hc3 : c < 3) (p : ZMod u × ZMod 3) :
    ∃! τr : Idx u × Fin 3, inC d c τr.1 ∧ pt τr.1 τr.2 = p := by
  have h3 : 3 ∣ u := ⟨u / 3, by omega⟩
  obtain ⟨y, b⟩ := p
  have hDv : (d : ZMod u).val = d := ZMod.val_cast_of_lt (by omega)
  have hP : Pos u (d : ZMod u) := by unfold Pos; rw [hDv]; omega
  have ex : ∃ τr : Idx u × Fin 3, inC d c τr.1 ∧ pt τr.1 τr.2 = (y, b) := by
    by_cases e2 : y.val % 3 = c
    · exact ⟨((y, ⟨_, hP⟩, b - 1), 2), ⟨hDv, e2⟩, by simp [pt]⟩
    by_cases e0 : (y.val + d) % 3 = c
    · refine ⟨((y + d, ⟨_, hP⟩, b), 0), ⟨hDv, ?_⟩, by simp [pt]⟩
      show (y + (d : ZMod u)).val % 3 = c
      rw [val_add_mod3 h3, hDv]; exact e0
    · refine ⟨((y - d, ⟨_, hP⟩, b), 1), ⟨hDv, ?_⟩, by simp [pt]⟩
      show (y - (d : ZMod u)).val % 3 = c
      rw [val_sub_mod3 h3, hDv]
      rcases (show d % 3 = 1 ∨ d % 3 = 2 by omega) with h | h <;>
        rcases (show y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 by omega) with h' | h' | h' <;>
        omega
  obtain ⟨⟨τ, r⟩, hτ, hp⟩ := ex
  refine ⟨(τ, r), ⟨hτ, hp⟩, ?_⟩
  rintro ⟨τ', r'⟩ ⟨hτ', hp'⟩
  obtain ⟨e1, e2⟩ := inC_uniq h3 hd3 hτ' hτ (hp'.trans hp.symm)
  exact Prod.ext e1 e2

variable (u) in
/-- The class `P_{d,c} = {T(x,d,a) : x ≡ c (mod 3), a ∈ ZMod 3}`. -/
def parClass (d c : ℕ) : Finset (Finset (ZMod u × ZMod 3)) :=
  (univ.filter fun p : ZMod u × ZMod 3 => p.1.val % 3 = c).image
    fun p => boseT p.1 (d : ZMod u) p.2

theorem mem_parClass {d c : ℕ} (hd0 : 0 < d) (hd : 2 * d < u) {b : Finset (ZMod u × ZMod 3)} :
    b ∈ parClass u d c ↔ ∃ τ : Idx u, inC d c τ ∧ bT τ = b := by
  have hDv : (d : ZMod u).val = d := ZMod.val_cast_of_lt (by omega)
  have hP : Pos u (d : ZMod u) := by unfold Pos; rw [hDv]; omega
  simp only [parClass, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, a⟩, hx, rfl⟩
    exact ⟨(x, ⟨_, hP⟩, a), ⟨hDv, hx⟩, rfl⟩
  · rintro ⟨⟨x, ⟨D, hD⟩, a⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨(x, a), h2, ?_⟩
    have : (d : ZMod u) = D := by
      unfold dv at h1; simp only at h1
      rw [← h1, ZMod.natCast_zmod_val]
    simp only [bT, this]

/-- The distances not divisible by 3, in order: `dist j = j + ⌊j/2⌋ + 1` gives `1, 2, 4, 5, …`. -/
def dist (j : ℕ) : ℕ := j + j / 2 + 1

/-- **Lemma P.** Let `u ≡ 3 (mod 6)`.
1. For `0 < d`, `2d < u`, `3 ∤ d` and `c < 3`, `P_{d,c}` is a set of core triangles and a parallel
   class: each point lies on exactly one of its triangles.
2. Classes with different `(d,c)` (`d` in range) share no triangle.
3. There are at least `u` such classes: an injective family of `u` admissible pairs `(d,c)`.
So the capacity `cap(u) = 8 · #classes` is at least `8u`. -/
theorem lemmaP (hu : u % 6 = 3) :
    (∀ d c : ℕ, 0 < d → 2 * d < u → d % 3 ≠ 0 → c < 3 →
      parClass u d c ⊆ coreBlocks u ∧ ∀ p, ∃! b, b ∈ parClass u d c ∧ p ∈ b) ∧
    (∀ d c d' c' : ℕ, 0 < d → 2 * d < u → 0 < d' → 2 * d' < u → (d, c) ≠ (d', c') →
      Disjoint (parClass u d c) (parClass u d' c')) ∧
    ∃ f : Fin u → ℕ × ℕ, Function.Injective f ∧
      ∀ n, 0 < (f n).1 ∧ 2 * (f n).1 < u ∧ (f n).1 % 3 ≠ 0 ∧ (f n).2 < 3 := by
  have hw : u % 2 = 1 := by omega
  have h3 : 3 ∣ u := ⟨u / 3, by omega⟩
  refine ⟨fun d c hd0 hd hd3 hc3 => ⟨?_, fun p => ?_⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨τ, -, rfl⟩ := (mem_parClass hd0 hd).1 hb
    exact (mem_core hw).2 ⟨τ, rfl⟩
  · obtain ⟨⟨τ, r⟩, ⟨hτ, hp⟩, hu'⟩ := inC_parallel hu hd0 hd hd3 hc3 p
    refine ⟨bT τ, ⟨(mem_parClass hd0 hd).2 ⟨τ, hτ, rfl⟩, mem_bT.2 ⟨r, hp⟩⟩, ?_⟩
    rintro b ⟨hb, hpb⟩
    obtain ⟨τ', hτ', rfl⟩ := (mem_parClass hd0 hd).1 hb
    obtain ⟨r', hr'⟩ := mem_bT.1 hpb
    have := hu' (τ', r') ⟨hτ', hr'⟩
    simp only [Prod.mk.injEq] at this
    rw [this.1]
  · intro d c d' c' hd0 hd hd0' hd' hne
    refine Finset.disjoint_left.2 fun b hb hb' => hne ?_
    obtain ⟨τ, hτ, rfl⟩ := (mem_parClass hd0 hd).1 hb
    obtain ⟨τ', hτ', e⟩ := (mem_parClass hd0' hd').1 hb'
    obtain rfl := bT_inj e
    rw [← hτ.1, ← hτ.2, ← hτ'.1, ← hτ'.2]
  · refine ⟨fun n => (dist (n.val / 3), n.val % 3), ?_, fun n => ?_⟩
    · intro n n' e
      simp only [Prod.mk.injEq, dist] at e
      ext; omega
    · have := n.isLt
      simp only [dist]; omega

end ParClass

end Tuza32.Designs

/-! ## Fillings of `K_{k,k,k}`: the ingredients of Lemma W (`k = 4`) and W2 (`k = 2`) -/

namespace Tuza32.Designs

set_option linter.unusedSectionVars false

open Finset

/-- A filling family of weight `k`: for each `j ≤ k`, triangles and `2j` perfect matchings (as
partner tables) on `Fin (3k)`, the points of `K_{k,k,k}` with parts `v / k`. -/
structure Filling (k : ℕ) where
  triL : ℕ → List (Fin (3 * k) × Fin (3 * k) × Fin (3 * k))
  pmL : ℕ → List (List (Fin (3 * k)))

/-- The part of a local point. -/
def kpart (k : ℕ) (v : Fin (3 * k)) : ℕ := v.val / k

/-- `v` is a vertex of the triple `t`. -/
def memT {m : ℕ} (v : Fin m) (t : Fin m × Fin m × Fin m) : Prop :=
  v = t.1 ∨ v = t.2.1 ∨ v = t.2.2

instance {m : ℕ} (v : Fin m) (t : Fin m × Fin m × Fin m) : Decidable (memT v t) :=
  inferInstanceAs (Decidable (_ ∨ _))

namespace Filling

variable {k : ℕ} (F : Filling k)

/-- The `q`-th perfect matching of `I_j`, as a partner map. -/
def pm (j q : ℕ) (v : Fin (3 * k)) : Fin (3 * k) := ((F.pmL j).getD q []).getD v v

/-- The edges of `K_{k,k,k}` that `I_j` covers by triangles (not by its matchings). -/
def rem (j : ℕ) (v w : Fin (3 * k)) : Prop :=
  kpart k v ≠ kpart k w ∧ ∀ q < 2 * j, F.pm j q v ≠ w

instance (j : ℕ) : DecidableRel (F.rem j) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The triangles of `I_j` as 3-sets. -/
def tris (j : ℕ) : Finset (Finset (Fin (3 * k))) :=
  ((F.triL j).map fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin (3 * k)))).toFinset

/-- The local facts that make `I_0, …, I_k` fillings: the triangles of `I_j` decompose
`K_{k,k,k}` minus its `2j` matchings, and those are distinct fixed-point-free involutions across
parts. -/
structure OK : Prop where
  lo1 : ∀ j ≤ k, (F.triL j).all
    (fun t => decide (F.rem j t.1 t.2.1 ∧ F.rem j t.1 t.2.2 ∧ F.rem j t.2.1 t.2.2)) = true
  lo2 : ∀ j ≤ k, ∀ x y, F.rem j x y →
    ((F.triL j).filter fun t => decide (memT x t ∧ memT y t)).length = 1
  lo3 : ∀ j ≤ k, ∀ x y, F.rem j x y → F.rem j y x
  lo4 : ∀ j ≤ k, ∀ q < 2 * j, ∀ v, F.pm j q (F.pm j q v) = v ∧ kpart k (F.pm j q v) ≠ kpart k v
  lo5 : ∀ j ≤ k, ∀ q < 2 * j, ∀ q' < 2 * j, ∀ v, F.pm j q v = F.pm j q' v → q = q'

/-- The graph of the `K_{k,k,k}` edges that `I_j` covers by triangles. -/
def locG (j : ℕ) : SimpleGraph (Fin (3 * k)) := SimpleGraph.fromRel (F.rem j)

variable {F}

theorem locG_adj (hF : F.OK) {j : ℕ} (hj : j ≤ k) {v w : Fin (3 * k)} :
    (F.locG j).Adj v w ↔ F.rem j v w := by
  unfold locG; rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact hF.lo3 j hj _ _ h
  · intro h; exact ⟨fun e => h.1 (by rw [e]), Or.inl h⟩

/-- Each `I_j` decomposes what its matchings leave of `K_{k,k,k}`. -/
theorem loc_isTD (hF : F.OK) {j : ℕ} (hj : j ≤ k) : IsTriangleDecomposition (F.locG j) (F.tris j) := by
  have L3 := hF.lo3 j hj
  have hne : ∀ {v w : Fin (3 * k)}, F.rem j v w → v ≠ w := fun h e => h.1 (by rw [e])
  have memb : ∀ b, b ∈ F.tris j ↔
      ∃ t ∈ F.triL j, ({t.1, t.2.1, t.2.2} : Finset (Fin (3 * k))) = b := by
    intro b; simp only [tris, List.mem_toFinset, List.mem_map]
  have memt : ∀ (t : Fin (3 * k) × Fin (3 * k) × Fin (3 * k)) (v : Fin (3 * k)),
      v ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin (3 * k))) ↔ memT v t := by
    intro t v; simp only [memT, mem_insert, mem_singleton]
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := (memb b).1 hb
    obtain ⟨h12, h13, h23⟩ := of_decide_eq_true (List.all_eq_true.1 (hF.lo1 j hj) t ht)
    refine ⟨Finset.card_eq_three.2 ⟨_, _, _, hne h12, hne h13, hne h23, rfl⟩, ?_⟩
    intro x hx y hy hxy
    rw [locG_adj hF hj]
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact h12 | exact h13 | exact h23
      | exact L3 _ _ h12 | exact L3 _ _ h13 | exact L3 _ _ h23
  · intro x y hxy
    rw [locG_adj hF hj] at hxy
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.1 (hF.lo2 j hj x y hxy)
    have tmem : t ∈ (F.triL j).filter (fun t => decide (memT x t ∧ memT y t)) := by
      rw [ht]; exact List.mem_singleton_self _
    rw [List.mem_filter] at tmem
    obtain ⟨htl, htd⟩ := tmem
    obtain ⟨hxt, hyt⟩ := of_decide_eq_true htd
    refine ⟨{t.1, t.2.1, t.2.2}, ⟨(memb _).2 ⟨t, htl, rfl⟩, (memt t x).2 hxt, (memt t y).2 hyt⟩,
      ?_⟩
    rintro b ⟨hb, hxb, hyb⟩
    obtain ⟨t', ht', rfl⟩ := (memb b).1 hb
    have : t' ∈ (F.triL j).filter (fun t => decide (memT x t ∧ memT y t)) :=
      List.mem_filter.2 ⟨ht', decide_eq_true ⟨(memt t' x).1 hxb, (memt t' y).1 hyb⟩⟩
    rw [ht, List.mem_singleton] at this
    rw [this]

end Filling

/-- Weight 4 (k444.json): triangles of `I_j` on `Fin 12` (parts `0-3`, `4-7`, `8-11`); `I_0` is
the XOR Latin square. -/
def triL4 : ℕ → List (Fin 12 × Fin 12 × Fin 12)
  | 0 => [(0, 4, 8), (0, 5, 9), (0, 6, 10), (0, 7, 11), (1, 4, 9), (1, 5, 8), (1, 6, 11),
      (1, 7, 10), (2, 4, 10), (2, 5, 11), (2, 6, 8), (2, 7, 9), (3, 4, 11), (3, 5, 10), (3, 6, 9),
      (3, 7, 8)]
  | 1 => [(0, 5, 8), (0, 6, 11), (0, 7, 9), (1, 4, 11), (1, 5, 9), (1, 6, 10), (2, 4, 10),
      (2, 6, 8), (2, 7, 11), (3, 4, 9), (3, 5, 10), (3, 7, 8)]
  | 2 => [(0, 5, 10), (0, 7, 11), (1, 4, 9), (1, 7, 8), (2, 5, 8), (2, 6, 9), (3, 4, 11),
      (3, 6, 10)]
  | 3 => [(0, 4, 11), (1, 7, 10), (2, 5, 9), (3, 6, 8)]
  | _ => []

/-- Weight 4 (k444.json): the `2j` perfect matchings of `I_j`, as partner tables. -/
def pmL4 : ℕ → List (List (Fin 12))
  | 0 => []
  | 1 => [[4, 8, 5, 11, 0, 2, 9, 10, 1, 6, 7, 3], [10, 7, 9, 6, 8, 11, 3, 1, 4, 2, 0, 5]]
  | 2 => [[6, 11, 4, 8, 2, 9, 0, 10, 3, 5, 7, 1], [9, 5, 10, 7, 8, 1, 11, 3, 4, 0, 2, 6],
      [4, 10, 7, 9, 0, 11, 8, 2, 6, 3, 1, 5], [8, 6, 11, 5, 10, 3, 1, 9, 0, 7, 4, 2]]
  | 3 => [[7, 5, 10, 9, 8, 1, 11, 0, 4, 3, 2, 6], [10, 6, 8, 7, 9, 11, 1, 3, 2, 4, 0, 5],
      [5, 8, 7, 11, 10, 0, 9, 2, 1, 6, 4, 3], [6, 4, 11, 10, 1, 8, 0, 9, 5, 7, 3, 2],
      [9, 11, 6, 4, 3, 10, 2, 8, 7, 0, 5, 1],
      [8, 9, 4, 5, 2, 3, 10, 11, 0, 1, 6, 7]]
  | _ => [[6, 5, 8, 11, 10, 1, 0, 9, 2, 7, 4, 3], [9, 10, 5, 4, 3, 2, 8, 11, 6, 0, 1, 7],
      [5, 4, 10, 9, 1, 0, 11, 8, 7, 3, 2, 6], [10, 7, 11, 6, 8, 9, 3, 1, 4, 5, 0, 2],
      [7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4], [8, 9, 4, 7, 2, 11, 10, 3, 0, 1, 6, 5],
      [11, 8, 6, 5, 9, 3, 2, 10, 1, 4, 7, 0], [4, 11, 7, 10, 0, 8, 9, 2, 5, 6, 3, 1]]

def F4 : Filling 4 := ⟨triL4, pmL4⟩

theorem F4_ok : F4.OK where
  lo1 := by decide +kernel
  lo2 := by decide +kernel
  lo3 := by decide +kernel
  lo4 := by decide +kernel
  lo5 := by decide +kernel

/-- Weight 2: triangles of the octahedron fillings `J_j` on `Fin 6` (parts `0-1`, `2-3`, `4-5`). -/
def triL2 : ℕ → List (Fin 6 × Fin 6 × Fin 6)
  | 0 => [(0, 2, 4), (0, 3, 5), (1, 2, 5), (1, 3, 4)]
  | 1 => [(0, 2, 4), (1, 3, 5)]
  | _ => []

/-- Weight 2: the `2j` perfect matchings of `J_j`, as partner tables. -/
def pmL2 : ℕ → List (List (Fin 6))
  | 0 => []
  | 1 => [[3, 4, 5, 0, 1, 2], [5, 2, 1, 4, 3, 0]]
  | _ => [[2, 4, 0, 5, 1, 3], [3, 5, 4, 0, 2, 1], [4, 3, 5, 1, 0, 2], [5, 2, 1, 4, 3, 0]]

def F2 : Filling 2 := ⟨triL2, pmL2⟩

theorem F2_ok : F2.OK where
  lo1 := by decide +kernel
  lo2 := by decide +kernel
  lo3 := by decide +kernel
  lo4 := by decide +kernel
  lo5 := by decide +kernel

end Tuza32.Designs

/-! ## Lemma W for any weight `k`: a 3-GDD of type `(3k)^u h^1` -/

namespace Tuza32.Designs

set_option linter.unusedSectionVars false

open Finset

section ConeAdj

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

theorem coneG_inl {c : γ} {σ : β → β} {z z' : β} :
    (coneG c σ).Adj (Sum.inl z) (Sum.inl z') ↔ z ≠ z' ∧ (σ z = z' ∨ σ z' = z) := by
  unfold coneG coneRel
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, (⟨h, -⟩ | ⟨z0, h1, h2⟩) | (⟨h, -⟩ | ⟨z0, h1, h2⟩)⟩
    · cases h
    · refine ⟨fun e => hne (by rw [e]), Or.inl ?_⟩
      cases h1; cases h2; rfl
    · cases h
    · refine ⟨fun e => hne (by rw [e]), Or.inr ?_⟩
      cases h1; cases h2; rfl
  · rintro ⟨hne, h | h⟩
    · exact ⟨fun e => hne (Sum.inl_injective e), Or.inl (Or.inr ⟨z, rfl, by rw [h]⟩)⟩
    · exact ⟨fun e => hne (Sum.inl_injective e), Or.inr (Or.inr ⟨z', rfl, by rw [h]⟩)⟩

theorem coneG_inr {c c' : γ} {σ : β → β} {y : β ⊕ γ} (h : (coneG c σ).Adj (Sum.inr c') y) :
    c' = c ∧ ∃ z, y = Sum.inl z := by
  unfold coneG coneRel at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h with ⟨-, (⟨h1, h2⟩ | ⟨z0, h1, -⟩) | (⟨-, z0, h1⟩ | ⟨z0, -, h1⟩)⟩
  · cases h1; exact ⟨rfl, h2⟩
  · cases h1
  · cases h1
  · cases h1

theorem coneG_apex (c : γ) (σ : β → β) (z : β) : (coneG c σ).Adj (Sum.inr c) (Sum.inl z) :=
  (SimpleGraph.fromRel_adj _ _ _).2 ⟨Sum.inr_ne_inl, Or.inl (Or.inl ⟨rfl, z, rfl⟩)⟩

end ConeAdj

section W

variable {u k : ℕ} [NeZero u] [NeZero k]

/-- The core inflated by weight `k`: `(ZMod u × ZMod 3) × Fin k`. -/
abbrev CoreK (u k : ℕ) := (ZMod u × ZMod 3) × Fin k

/-- Points of `(3k)^u h^1`: the inflated core plus `h` hole points. -/
abbrev WPt (u k h : ℕ) := CoreK u k ⊕ Fin h

/-- The groups: `some x` is the `3k`-set `{x} × ZMod 3 × Fin k`; `none` is the hole. -/
def wGroup (u k h : ℕ) : WPt u k h → Option (ZMod u) :=
  Sum.elim (fun z => some z.1.1) (fun _ => none)

/-- Class number `n < u` is `P_{d,c}` with `d = dist (n / 3)` and `c = n % 3`. -/
def inCls (n : ℕ) (τ : Idx u) : Prop := inC (dist (n / 3)) (n % 3) τ

/-- The class number of a triangle with `3 ∤ d`. -/
def cls (τ : Idx u) : ℕ := 3 * (dv τ - dv τ / 3 - 1) + τ.1.val % 3

/-- The ingredient index: class `n` gets `I_j` with `2j = min (2k) (h − 2kn)` matchings (all of
classes `n < h/(2k)`, part of the next one); every other triangle gets `I_0`. -/
def jT (k h : ℕ) (τ : Idx u) : ℕ := if dv τ % 3 = 0 then 0 else min (2 * k) (h - 2 * k * cls τ) / 2

theorem jT_le (k h : ℕ) (τ : Idx u) : jT k h τ ≤ k := by unfold jT; split_ifs <;> omega

theorem inCls_iff {n : ℕ} {τ : Idx u} : inCls n τ ↔ dv τ % 3 ≠ 0 ∧ cls τ = n := by
  have := dv_pos τ
  unfold inCls inC cls dist
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> omega
  · rintro ⟨h1, h2⟩; refine ⟨?_, ?_⟩ <;> omega

theorem hw_of (hu : u % 6 = 3) : u % 2 = 1 := by omega

theorem two_k_pos : 0 < 2 * k := by have := NeZero.pos k; omega

/-- Local points: part (role) and copy. -/
def rl (v : Fin (3 * k)) : Fin 3 :=
  ⟨v.val / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm 3 k))⟩
def cp (v : Fin (3 * k)) : Fin k := ⟨v.val % k, Nat.mod_lt _ (NeZero.pos k)⟩
def lv (r : Fin 3) (c : Fin k) : Fin (3 * k) :=
  ⟨k * r.val + c.val, by have := r.isLt; have := c.isLt; nlinarith⟩

theorem rl_lv (r : Fin 3) (c : Fin k) : rl (lv r c) = r := by
  ext; simp only [rl, lv]
  rw [Nat.mul_add_div (NeZero.pos k), Nat.div_eq_of_lt c.isLt, add_zero]
theorem cp_lv (r : Fin 3) (c : Fin k) : cp (lv r c) = c := by
  ext; simp only [cp, lv]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
theorem lv_rl_cp (v : Fin (3 * k)) : lv (rl v) (cp v) = v := by
  ext; simp only [rl, cp, lv]; exact Nat.div_add_mod _ _
theorem rl_ne {v w : Fin (3 * k)} (h : kpart k v ≠ kpart k w) : rl v ≠ rl w :=
  fun e => h (congrArg Fin.val e)

/-- The inflated corner: local point `v` of the `K_{k,k,k}` over `τ`. -/
def emb0 (τ : Idx u) (v : Fin (3 * k)) : CoreK u k := (pt τ (rl v), cp v)

theorem emb0_inj (hw : u % 2 = 1) (τ : Idx u) : Function.Injective (emb0 (k := k) τ) := by
  intro v v' e
  simp only [emb0, Prod.mk.injEq] at e
  rw [← lv_rl_cp v, ← lv_rl_cp v', pt_inj hw τ e.1, e.2]

theorem cls_exists (hu : u % 6 = 3) {n : ℕ} (hn : n < u) (z : CoreK u k) :
    ∃ τ v, inCls n τ ∧ emb0 τ v = z := by
  obtain ⟨⟨τ, r⟩, ⟨hτ, hp⟩, -⟩ := inC_parallel hu (d := dist (n / 3)) (c := n % 3)
    (by unfold dist; omega) (by unfold dist; omega) (by unfold dist; omega) (by omega) z.1
  refine ⟨τ, lv r z.2, hτ, ?_⟩
  simp only [emb0, rl_lv, cp_lv]
  exact Prod.ext hp rfl

theorem cls_uniq (hu : u % 6 = 3) {n : ℕ} {τ τ' : Idx u} {v v' : Fin (3 * k)}
    (h : inCls n τ) (h' : inCls n τ') (e : emb0 τ v = emb0 τ' v') : τ = τ' ∧ v = v' := by
  have hn3 : dist (n / 3) % 3 ≠ 0 := by unfold dist; omega
  have h3 : 3 ∣ u := ⟨u / 3, by omega⟩
  simp only [emb0, Prod.mk.injEq] at e
  obtain ⟨rfl, hr⟩ := inC_uniq h3 hn3 h h' e.1
  refine ⟨rfl, ?_⟩
  rw [← lv_rl_cp v, ← lv_rl_cp v', hr, e.2]

variable (F : Filling k)

/-- The perfect matching of hole point `η`: on class `η / 2k`, use matching `η % 2k` of each
triangle's filling. -/
noncomputable def sig (h η : ℕ) (z : CoreK u k) : CoreK u k := by
  classical
  exact if hz : ∃ τv : Idx u × Fin (3 * k), inCls (η / (2 * k)) τv.1 ∧ emb0 τv.1 τv.2 = z then
    emb0 hz.choose.1 (F.pm (jT k h hz.choose.1) (η % (2 * k)) hz.choose.2) else z

/-- The embedding of the `K_{k,k,k}` over `τ`. -/
def embW (hw : u % 2 = 1) (h : ℕ) (τ : Idx u) : Fin (3 * k) ↪ WPt u k h :=
  ⟨fun v => Sum.inl (emb0 τ v), fun _ _ e => emb0_inj hw τ (Sum.inl_injective e)⟩

/-- The pieces: for each core triangle, what its filling covers by triangles; for each hole
point, its cone over its perfect matching. -/
noncomputable def pieceG (hw : u % 2 = 1) (h : ℕ) : Idx u ⊕ Fin h → SimpleGraph (WPt u k h) :=
  Sum.elim (fun τ => (F.locG (jT k h τ)).map (embW hw h τ)) (fun η => coneG η (sig F h η.val))

noncomputable def pieceB (hw : u % 2 = 1) (h : ℕ) :
    Idx u ⊕ Fin h → Finset (Finset (WPt u k h)) :=
  Sum.elim (fun τ => (F.tris (jT k h τ)).image (Finset.map (embW hw h τ)))
    (fun η => coneB η (sig F h η.val))

variable {F}

theorem sig_eq (hu : u % 6 = 3) {h η : ℕ} {τ : Idx u} {v : Fin (3 * k)}
    (hτ : inCls (η / (2 * k)) τ) :
    sig F h η (emb0 τ v) = emb0 τ (F.pm (jT k h τ) (η % (2 * k)) v) := by
  have hz : ∃ τv : Idx u × Fin (3 * k), inCls (η / (2 * k)) τv.1 ∧ emb0 τv.1 τv.2 = emb0 τ v :=
    ⟨(τ, v), hτ, rfl⟩
  unfold sig
  rw [dite_eq_left hz]
  obtain ⟨h1, h2⟩ := hz.choose_spec
  obtain ⟨e1, e2⟩ := cls_uniq hu h1 hτ h2
  rw [e1, e2]

theorem q_lt {h η : ℕ} (hh : h % 2 = 0) (hη : η < h) {τ : Idx u}
    (hτ : inCls (η / (2 * k)) τ) : η % (2 * k) < 2 * jT k h τ := by
  obtain ⟨h1, h2⟩ := inCls_iff.1 hτ
  unfold jT; rw [ite_eq_right h1, h2]
  have e := Nat.div_add_mod η (2 * k)
  have hm := Nat.mod_lt η (two_k_pos (k := k))
  have ev : 2 * k * (η / (2 * k)) = 2 * (k * (η / (2 * k))) := by ring
  omega

theorem sig_spec (hu : u % 6 = 3) {h η : ℕ} (hle : h ≤ 2 * k * u) (hη : η < h) (z : CoreK u k) :
    ∃ τ v, inCls (η / (2 * k)) τ ∧ emb0 τ v = z ∧
      sig F h η z = emb0 τ (F.pm (jT k h τ) (η % (2 * k)) v) := by
  have hn : η / (2 * k) < u := by
    rw [Nat.div_lt_iff_lt_mul two_k_pos]
    exact lt_of_lt_of_le hη (hle.trans (le_of_eq (by ring)))
  obtain ⟨τ, v, hτ, rfl⟩ := cls_exists hu hn z
  exact ⟨τ, v, hτ, rfl, sig_eq hu hτ⟩

variable (hF : F.OK)
include hF

theorem sig_inv (hu : u % 6 = 3) {h η : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * u) (hη : η < h)
    (z : CoreK u k) : sig F h η (sig F h η z) = z := by
  obtain ⟨τ, v, hτ, rfl, e⟩ := sig_spec hu hle hη z
  rw [e, sig_eq hu hτ, (hF.lo4 _ (jT_le k h τ) _ (q_lt hh hη hτ) v).1]

theorem sig_ne (hu : u % 6 = 3) {h η : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * u) (hη : η < h)
    (z : CoreK u k) : sig F h η z ≠ z := by
  obtain ⟨τ, v, hτ, rfl, e⟩ := sig_spec hu hle hη z
  rw [e]; intro e'
  have := emb0_inj (hw_of hu) τ e'
  exact (hF.lo4 _ (jT_le k h τ) _ (q_lt hh hη hτ) v).2 (by rw [this])

theorem sig_cross (hu : u % 6 = 3) {h η : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * u) (hη : η < h)
    (z : CoreK u k) : (sig F h η z).1.1 ≠ z.1.1 := by
  obtain ⟨τ, v, hτ, rfl, e⟩ := sig_spec hu hle hη z
  rw [e]
  exact pt_cross (hw_of hu) τ (rl_ne (hF.lo4 _ (jT_le k h τ) _ (q_lt hh hη hτ) v).2)

/-- Two hole points whose matchings share an edge are equal. -/
theorem sig_sig (hu : u % 6 = 3) {h η η' : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * u)
    (hη : η < h) (hη' : η' < h) {z z' : CoreK u k} (e : sig F h η z = z')
    (e' : sig F h η' z = z') : η = η' := by
  have hw := hw_of hu
  obtain ⟨τ1, v1, h1, rfl, s1⟩ := sig_spec hu hle hη z
  obtain ⟨τ2, v2, h2, e0, s2⟩ := sig_spec hu hle hη' (emb0 τ1 v1)
  rw [s1] at e
  rw [s2] at e'
  have hq1 := q_lt hh hη h1
  have hq2 := q_lt hh hη' h2
  have hrr : rl v2 ≠ rl (F.pm (jT k h τ2) (η' % (2 * k)) v2) :=
    (rl_ne (hF.lo4 _ (jT_le k h τ2) _ hq2 v2).2).symm
  have p1 : pt τ2 (rl v2) = pt τ1 (rl v1) := congrArg Prod.fst e0
  have p2 : pt τ2 (rl (F.pm (jT k h τ2) (η' % (2 * k)) v2)) =
      pt τ1 (rl (F.pm (jT k h τ1) (η % (2 * k)) v1)) :=
    congrArg Prod.fst (e'.trans e.symm)
  have ht := orient_uniq hw hrr p1 p2
  subst ht
  have hv := emb0_inj hw τ2 e0
  subst hv
  have hpm := emb0_inj hw τ2 (e'.trans e.symm)
  have hq := hF.lo5 _ (jT_le k h τ2) _ hq2 _ hq1 v2 hpm
  have hn1 := (inCls_iff.1 h1).2
  have hn2 := (inCls_iff.1 h2).2
  rw [← Nat.div_add_mod η (2 * k), ← Nat.div_add_mod η' (2 * k), ← hn1, ← hn2, hq]

theorem loc_adj (hw : u % 2 = 1) {h : ℕ} {τ : Idx u} {x y : WPt u k h} :
    (pieceG F hw h (Sum.inl τ)).Adj x y ↔
      ∃ v w, F.rem (jT k h τ) v w ∧ x = Sum.inl (emb0 τ v) ∧ y = Sum.inl (emb0 τ w) := by
  simp only [pieceG, Sum.elim_inl, SimpleGraph.map_adj, Filling.locG_adj hF (jT_le k h τ)]
  constructor
  · rintro ⟨v, w, hr, rfl, rfl⟩; exact ⟨v, w, hr, rfl, rfl⟩
  · rintro ⟨v, w, hr, rfl, rfl⟩; exact ⟨v, w, hr, rfl, rfl⟩

/-- An edge covered by a triangle of a filling is in no hole matching. -/
theorem loc_cone_excl (hu : u % 6 = 3) {h : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * u)
    {τ : Idx u} {v w : Fin (3 * k)} (hr : F.rem (jT k h τ) v w) (η : Fin h) :
    ¬ (coneG η (sig F h η.val)).Adj (Sum.inl (emb0 τ v)) (Sum.inl (emb0 τ w)) := by
  have hw := hw_of hu
  have key : ∀ {v w : Fin (3 * k)}, F.rem (jT k h τ) v w → sig F h η.val (emb0 τ v) ≠ emb0 τ w := by
    intro v w hr e
    obtain ⟨τ'', v'', hτ'', e0, es⟩ := sig_spec hu hle η.isLt (emb0 τ v)
    rw [es] at e
    have hrr : rl v'' ≠ rl (F.pm (jT k h τ'') (η.val % (2 * k)) v'') :=
      (rl_ne (hF.lo4 _ (jT_le k h τ'') _ (q_lt hh η.isLt hτ'') v'').2).symm
    have p1 : pt τ'' (rl v'') = pt τ (rl v) := congrArg Prod.fst e0
    have p2 : pt τ'' (rl (F.pm (jT k h τ'') (η.val % (2 * k)) v'')) = pt τ (rl w) :=
      congrArg Prod.fst e
    have ht : τ'' = τ := orient_uniq hw hrr p1 p2
    subst ht
    have hv := emb0_inj hw τ'' e0
    subst hv
    exact hr.2 _ (q_lt hh η.isLt hτ'') (emb0_inj hw τ'' e)
  rw [coneG_inl]
  rintro ⟨-, e | e⟩
  · exact key hr e
  · exact key (hF.lo3 _ (jT_le k h τ) _ _ hr) e

theorem cone_cone (hu : u % 6 = 3) {h : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * u) {η η' : Fin h}
    {x y : WPt u k h} (h1 : (coneG η (sig F h η.val)).Adj x y)
    (h2 : (coneG η' (sig F h η'.val)).Adj x y) : η = η' := by
  rcases x with z | c <;> rcases y with z' | c'
  · rw [coneG_inl] at h1 h2
    have n1 : sig F h η.val z = z' := by
      rcases h1.2 with e | e
      · exact e
      · rw [← e, sig_inv hF hu hh hle η.isLt]
    have n2 : sig F h η'.val z = z' := by
      rcases h2.2 with e | e
      · exact e
      · rw [← e, sig_inv hF hu hh hle η'.isLt]
    exact Fin.ext (sig_sig hF hu hh hle η.isLt η'.isLt n1 n2)
  · exact (coneG_inr h1.symm).1.symm.trans (coneG_inr h2.symm).1
  · exact (coneG_inr h1).1.symm.trans (coneG_inr h2).1
  · obtain ⟨-, z, hz⟩ := coneG_inr h1; cases hz

/-- **Lemma W, any weight.** Inflate the Bose core of `u ≡ 3 (mod 6)` by `k`, fill each core
triangle with `I_0`, or on the first released classes with `I_j`, and cone the class matchings to
`h` hole points: a 3-GDD of type `(3k)^u h^1` for every even `h ≤ 2ku`. -/
theorem lemmaW_gen (hu : u % 6 = 3) (h : ℕ) (hh : h % 2 = 0) (hle : h ≤ 2 * k * u) :
    IsTriangleDecomposition (gdd (wGroup u k h)) (univ.biUnion (pieceB F (hw_of hu) h)) := by
  have hw := hw_of hu
  apply IsTriangleDecomposition.biUnion (pieceG F hw h)
  · rintro (τ | η)
    · exact (Filling.loc_isTD hF (jT_le k h τ)).map (embW hw h τ)
    · exact cone_isTD η (sig F h η.val) (sig_inv hF hu hh hle η.isLt) (sig_ne hF hu hh hle η.isLt)
  · rintro (τ | η) x y hadj <;> rw [gdd_adj]
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (loc_adj hF hw).1 hadj
      simp only [wGroup, Sum.elim_inl, ne_eq, Option.some.injEq]
      exact pt_cross hw τ (rl_ne hr.1)
    · change (coneG η (sig F h η.val)).Adj x y at hadj
      rcases x with z | c <;> rcases y with z' | c'
      · simp only [wGroup, Sum.elim_inl, ne_eq, Option.some.injEq]
        rcases ((coneG_inl).1 hadj).2 with e | e
        · rw [← e]; exact (sig_cross hF hu hh hle η.isLt z).symm
        · rw [← e]; exact sig_cross hF hu hh hle η.isLt z'
      · simp [wGroup]
      · simp [wGroup]
      · obtain ⟨-, z, hz⟩ := coneG_inr hadj; cases hz
  · intro x y hxy
    rw [gdd_adj] at hxy
    rcases x with z | c <;> rcases y with z' | c'
    · simp only [wGroup, Sum.elim_inl, ne_eq, Option.some.injEq] at hxy
      obtain ⟨τ, r, s, hr, hs⟩ := orient_exists hw hxy
      have hrs : r ≠ s := by rintro rfl; exact hxy (by rw [← hr, ← hs])
      have hv : emb0 τ (lv r z.2) = z := by
        simp only [emb0, rl_lv, cp_lv, hr]
      have hw' : emb0 τ (lv s z'.2) = z' := by
        simp only [emb0, rl_lv, cp_lv, hs]
      have hpart : kpart k (lv r z.2) ≠ kpart k (lv s z'.2) := by
        intro e; apply hrs
        rw [← rl_lv r z.2, ← rl_lv s z'.2]; exact Fin.ext e
      by_cases hR : F.rem (jT k h τ) (lv r z.2) (lv s z'.2)
      · exact ⟨Sum.inl τ, (loc_adj hF hw).2 ⟨_, _, hR, by rw [hv], by rw [hw']⟩⟩
      · have : ∃ q < 2 * jT k h τ, F.pm (jT k h τ) q (lv r z.2) = lv s z'.2 := by
          by_contra hc; push Not at hc; exact hR ⟨hpart, hc⟩
        obtain ⟨q, hq, hpm⟩ := this
        have hd3 : dv τ % 3 ≠ 0 := by
          intro e; unfold jT at hq; rw [ite_eq_left e] at hq; omega
        have hcls : inCls (cls τ) τ := inCls_iff.2 ⟨hd3, rfl⟩
        have hq' : 2 * k * cls τ + q < h := by
          unfold jT at hq; rw [ite_eq_right hd3] at hq; omega
        have hqk : q < 2 * k := by have := jT_le k h τ; omega
        have e1 : (2 * k * cls τ + q) / (2 * k) = cls τ := by
          rw [Nat.mul_add_div two_k_pos, Nat.div_eq_of_lt hqk, add_zero]
        have e2 : (2 * k * cls τ + q) % (2 * k) = q := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqk]
        refine ⟨Sum.inr ⟨2 * k * cls τ + q, hq'⟩, ?_⟩
        change (coneG _ (sig F h (2 * k * cls τ + q))).Adj (Sum.inl z) (Sum.inl z')
        rw [coneG_inl]
        refine ⟨?_, Or.inl ?_⟩
        · rintro rfl; exact hxy rfl
        · rw [← hv, ← hw', sig_eq hu (by rw [e1]; exact hcls), e2, hpm]
    · exact ⟨Sum.inr c', (coneG_apex c' _ z).symm⟩
    · exact ⟨Sum.inr c, coneG_apex c _ z'⟩
    · exact absurd rfl hxy
  · rintro (τ | η) (τ' | η') x y h1 h2
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (loc_adj hF hw).1 h1
      obtain ⟨v', w', -, e1, e2⟩ := (loc_adj hF hw).1 h2
      have p1 : pt τ (rl v) = pt τ' (rl v') := congrArg Prod.fst (Sum.inl_injective e1)
      have p2 : pt τ (rl w) = pt τ' (rl w') := congrArg Prod.fst (Sum.inl_injective e2)
      rw [orient_uniq hw (rl_ne hr.1) p1 p2]
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (loc_adj hF hw).1 h1
      exact absurd h2 (loc_cone_excl hF hu hh hle hr η')
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (loc_adj hF hw).1 h2
      exact absurd h1 (loc_cone_excl hF hu hh hle hr η)
    · rw [cone_cone hF hu hh hle h1 h2]

end W

section Sizes

variable {u k h : ℕ} [NeZero u]

/-- Each non-hole group of `WPt u k h` has `3k` points. -/
theorem wGroup_card (x : ZMod u) :
    (univ.filter fun p : WPt u k h => wGroup u k h p = some x).card = 3 * k := by
  have : (univ.filter fun p : WPt u k h => wGroup u k h p = some x) =
      (univ : Finset (ZMod 3 × Fin k)).map
        ⟨fun q => Sum.inl ((x, q.1), q.2), fun q q' e => by
          simp only [Sum.inl.injEq, Prod.mk.injEq] at e; exact Prod.ext e.1.2 e.2⟩ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rcases p with ⟨⟨y, a⟩, c⟩ | c
    · constructor
      · intro hy
        have hy' : y = x := Option.some.inj hy
        exact ⟨(a, c), by rw [hy']; rfl⟩
      · rintro ⟨⟨a', c'⟩, e⟩
        have e' : Sum.inl ((x, a'), c') = (Sum.inl ((y, a), c) : WPt u k h) := e
        simp only [Sum.inl.injEq, Prod.mk.injEq] at e'
        rw [← e'.1.1]; rfl
    · constructor
      · intro hc; cases hc
      · rintro ⟨_, e⟩; cases e
  rw [this, card_map, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- The hole of `WPt u k h` has `h` points. -/
theorem wGroup_card_none :
    (univ.filter fun p : WPt u k h => wGroup u k h p = none).card = h := by
  have : (univ.filter fun p : WPt u k h => wGroup u k h p = none) =
      (univ : Finset (Fin h)).map Function.Embedding.inr := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    rcases p with z | c
    · constructor
      · intro hz; cases hz
      · rintro ⟨_, e⟩; cases e
    · exact ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩
  rw [this, card_map, card_univ, Fintype.card_fin]

end Sizes

/-- **Lemma W.** For `u ≡ 3 (mod 6)` and every even `h ≤ 8u` there is a 3-GDD of type `12^u h^1`:
a triangle decomposition of the complete multipartite graph on
`((ZMod u × ZMod 3) × Fin 4) ⊕ Fin h` whose parts are the `u` groups `{x} × ZMod 3 × Fin 4`
(12 points each, `wGroup_card`) and the hole `Fin h` (`wGroup_card_none`). -/
theorem lemmaW (u h : ℕ) (hu : u % 6 = 3) (hh : Even h) (hle : h ≤ 8 * u) :
    ∃ B : Finset (Finset (WPt u 4 h)), IsTriangleDecomposition (gdd (wGroup u 4 h)) B := by
  have : NeZero u := ⟨by omega⟩
  exact ⟨_, lemmaW_gen F4_ok hu h (Nat.even_iff.1 hh) (by omega)⟩

/-- **Lemma W2** (weight 2, octahedron fillings). For `u ≡ 3 (mod 6)` and every even `h ≤ 4u`
there is a 3-GDD of type `6^u h^1` on `((ZMod u × ZMod 3) × Fin 2) ⊕ Fin h`. -/
theorem lemmaW2 (u h : ℕ) (hu : u % 6 = 3) (hh : Even h) (hle : h ≤ 4 * u) :
    ∃ B : Finset (Finset (WPt u 2 h)), IsTriangleDecomposition (gdd (wGroup u 2 h)) B := by
  have : NeZero u := ⟨by omega⟩
  exact ⟨_, lemmaW_gen F2_ok hu h (Nat.even_iff.1 hh) (by omega)⟩

end Tuza32.Designs
