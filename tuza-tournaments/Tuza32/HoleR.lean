module

public import Tuza32.LemmaW
public import Tuza32.Check

@[expose] public section

/-!
# Hole trick, Lemma R and the checker bridge (Tuza Problem 32 design route)

On top of `Designs.lean` (lean4), `LemmaW.lean` (lean5) and `Check.lean` (lean3), all unchanged.

* `holeFill`: the hole trick on `IsTriangleDecomposition` / `gdd`: a GDD whose hole is filled by
  a decomposition of the regrouped hole is a GDD for the new grouping.
* `HasGDD12 t s`: a 3-GDD of type `12^t s^1` on `Fin (12t+s)` with groups `min t (x / 12)`
  (lean3's `group`). `holeTrick`: `HasGDD12 u (12r+s) → HasGDD12 r s → HasGDD12 (u+r) s`.
* `hasGDD12_lemmaW`: lean5's Lemma W in this canonical form.
* `lemmaR_gen` / `lemmaR`: any 3-GDD with `c` pairwise disjoint parallel classes, inflated by a
  weight-`k` filling (`k = 2`: the octahedron pieces of W2), gives a 3-GDD with every group
  scaled by `k` plus a hole of every even size `h ≤ 2kc` (`h ≤ 4c` for `k = 2`). This is
  `lemmaW_gen` with the Bose core replaced by a master given as data.
* `checkG g t s`: lean3's sliced checker for any group size `g` (lean3's `check` is `g = 12`);
  `designG_td`: a checked list of triples is a triangle decomposition of the `g^t s^1` GDD;
  `hasGDD12_of_design`: the bridge from lean3's `Design t s ts`.
* `master_hasGDD12`: a master `6^t` given as labelled triples, with `checkG 6 t 0` and the class
  check `parCheck`, gives `HasGDD12 t h` for every even `h ≤ 4c`.

Paper: tuza32-w11-opus-lower/RESULT.md §4 (Lemma R) with tuza32-w12-sol-read/REVIEW.md;
tuza32-w8-opus-gdd-route/RESULT.md §2E (hole trick) with tuza32-w9-sol-read/REVIEW.md.
-/

namespace Tuza32.Designs

set_option linter.unusedSectionVars false

open Finset

/-! ## Gluing and the hole trick -/

section Glue

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Two decompositions of edge-disjoint graphs decompose their union. -/
theorem IsTriangleDecomposition.union {G G1 G2 : SimpleGraph α} {B1 B2 : Finset (Finset α)}
    (h1 : IsTriangleDecomposition G1 B1) (h2 : IsTriangleDecomposition G2 B2)
    (hsup : ∀ x y, G.Adj x y ↔ G1.Adj x y ∨ G2.Adj x y)
    (hdisj : ∀ x y, G1.Adj x y → ¬ G2.Adj x y) :
    IsTriangleDecomposition G (B1 ∪ B2) := by
  refine ⟨fun b hb => ?_, fun x y hxy => ?_⟩
  · rcases mem_union.1 hb with hb | hb
    · obtain ⟨h3, hc⟩ := h1.1 b hb
      exact ⟨h3, fun x hx y hy hxy => (hsup x y).2 (Or.inl (hc x hx y hy hxy))⟩
    · obtain ⟨h3, hc⟩ := h2.1 b hb
      exact ⟨h3, fun x hx y hy hxy => (hsup x y).2 (Or.inr (hc x hx y hy hxy))⟩
  · rcases (hsup x y).1 hxy with h | h
    · obtain ⟨b, ⟨hb, hx, hy⟩, hu⟩ := h1.2 x y h
      refine ⟨b, ⟨mem_union_left _ hb, hx, hy⟩, ?_⟩
      rintro b' ⟨hb', hx', hy'⟩
      rcases mem_union.1 hb' with hb' | hb'
      · exact hu b' ⟨hb', hx', hy'⟩
      · exact absurd ((h2.1 b' hb').2 x hx' y hy' h.ne) (hdisj x y h)
    · obtain ⟨b, ⟨hb, hx, hy⟩, hu⟩ := h2.2 x y h
      refine ⟨b, ⟨mem_union_right _ hb, hx, hy⟩, ?_⟩
      rintro b' ⟨hb', hx', hy'⟩
      rcases mem_union.1 hb' with hb' | hb'
      · exact absurd h (hdisj x y ((h1.1 b' hb').2 x hx' y hy' h.ne))
      · exact hu b' ⟨hb', hx', hy'⟩

/-- The pairs inside the hole `g⁻¹ c` that the new grouping `g'` separates. -/
def holeG {ι κ : Type*} (g : α → ι) (c : ι) (g' : α → κ) : SimpleGraph α where
  Adj x y := g x = c ∧ g y = c ∧ g' x ≠ g' y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩

theorem holeG_adj {ι κ : Type*} (g : α → ι) (c : ι) (g' : α → κ) (x y : α) :
    (holeG g c g').Adj x y ↔ g x = c ∧ g y = c ∧ g' x ≠ g' y := Iff.rfl

/-- **Hole trick (general form).** `B₁` decomposes the GDD whose groups are the fibres of `g`;
`g⁻¹ c` is its hole. The grouping `g'` keeps different `g`-groups apart and keeps every group
other than the hole whole. If `B₂` decomposes the hole regrouped by `g'`, then `B₁ ∪ B₂`
decomposes the GDD whose groups are the fibres of `g'`. -/
theorem holeFill {ι κ : Type*} {g : α → ι} {c : ι} {g' : α → κ} {B1 B2 : Finset (Finset α)}
    (h1 : IsTriangleDecomposition (gdd g) B1) (h2 : IsTriangleDecomposition (holeG g c g') B2)
    (hsep : ∀ x y, g x ≠ g y → g' x ≠ g' y)
    (hkeep : ∀ x y, g x = g y → g x ≠ c → g' x = g' y) :
    IsTriangleDecomposition (gdd g') (B1 ∪ B2) := by
  refine h1.union h2 (fun x y => ?_) (fun x y h h' => h (h'.1.trans h'.2.1.symm))
  rw [gdd_adj, gdd_adj, holeG_adj]
  constructor
  · intro hne
    by_cases hg : g x = g y
    · by_cases hc : g x = c
      · exact Or.inr ⟨hc, hg.symm.trans hc, hne⟩
      · exact absurd (hkeep x y hg hc) hne
    · exact Or.inl hg
  · rintro (h | ⟨-, -, h⟩)
    · exact hsep x y h
    · exact h

/-- Relabel a GDD along a bijection that carries its grouping to another grouping. -/
theorem IsTriangleDecomposition.transfer {ι κ : Type*} {g : α → ι} {g' : β → κ}
    {B : Finset (Finset α)} (h : IsTriangleDecomposition (gdd g) B) (f : α → β)
    (hf : Function.Bijective f) (hg : ∀ x y, g' (f x) = g' (f y) ↔ g x = g y) :
    ∃ B' : Finset (Finset β), IsTriangleDecomposition (gdd g') B' := by
  refine ⟨relabel (Equiv.ofBijective f hf) B, ?_⟩
  have h' := h.equiv (Equiv.ofBijective f hf)
  have hG : (gdd g).comap (Equiv.ofBijective f hf).symm = gdd g' := by
    ext x y
    rw [SimpleGraph.comap_adj, gdd_adj, gdd_adj]
    have := hg ((Equiv.ofBijective f hf).symm x) ((Equiv.ofBijective f hf).symm y)
    rw [Equiv.ofBijective_apply_symm_apply f hf, Equiv.ofBijective_apply_symm_apply f hf] at this
    exact (not_congr this).symm
  rwa [hG] at h'

end Glue

/-! ## Canonical `12^t s^1` designs -/

/-- The canonical group of `x` in a `12^t s^1` design on `Fin (12t+s)`: `min t (x / 12)`, so
groups `0, …, t−1` have 12 points and group `t` is the hole (lean3's `Tuza32.group`). -/
def grp12 (t : ℕ) {n : ℕ} (x : Fin n) : ℕ := min t (x.val / 12)

/-- A 3-GDD of type `12^t s^1` exists: a triangle decomposition of the complete multipartite
graph on `Fin (12t+s)` with parts the fibres of `grp12 t`. -/
def HasGDD12 (t s : ℕ) : Prop :=
  ∃ B : Finset (Finset (Fin (12 * t + s))), IsTriangleDecomposition (gdd (grp12 t)) B

theorem hasGDD12_of {t s n : ℕ} (hn : n = 12 * t + s)
    (h : ∃ B : Finset (Finset (Fin n)), IsTriangleDecomposition (gdd (grp12 t)) B) :
    HasGDD12 t s := by
  subst hn; exact h

/-- **Hole trick.** If `12^u (12r+s)^1` and `12^r s^1` exist, so does `12^(u+r) s^1`: fill the
hole with the inner design. -/
theorem holeTrick {u r s : ℕ} (hout : HasGDD12 u (12 * r + s)) (hin : HasGDD12 r s) :
    HasGDD12 (u + r) s := by
  obtain ⟨B1, h1⟩ := hout
  obtain ⟨B2, h2⟩ := hin
  let f : Fin (12 * r + s) ↪ Fin (12 * u + (12 * r + s)) :=
    ⟨fun y => ⟨12 * u + y.val, by omega⟩, fun a b e => Fin.ext (by
      have := congrArg Fin.val e; simp only at this; omega)⟩
  have hfv : ∀ y, (f y).val = 12 * u + y.val := fun _ => rfl
  have hG : (gdd (grp12 r)).map f =
      holeG (grp12 (n := 12 * u + (12 * r + s)) u) u (grp12 (u + r)) := by
    ext x y
    rw [SimpleGraph.map_adj, holeG_adj]
    simp only [gdd_adj, grp12]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      have := a.isLt
      have := b.isLt
      simp only [hfv]
      omega
    · rintro ⟨hx, hy, hxy⟩
      have := x.isLt
      have := y.isLt
      refine ⟨⟨x.val - 12 * u, by omega⟩, ⟨y.val - 12 * u, by omega⟩, ?_, ?_, ?_⟩
      · simp only; omega
      · ext; rw [hfv]; simp only; omega
      · ext; rw [hfv]; simp only; omega
  have h2' := h2.map f
  rw [hG] at h2'
  refine hasGDD12_of (by ring) ⟨_, holeFill h1 h2' ?_ ?_⟩
  · intro x y hxy
    simp only [grp12] at hxy ⊢
    omega
  · intro x y hxy hu
    simp only [grp12] at hxy hu ⊢
    omega

/-- Lean5's **Lemma W** in canonical form: `12^u h^1` for `u ≡ 3 (mod 6)`, even `h ≤ 8u`. -/
theorem hasGDD12_lemmaW (u h : ℕ) (hu : u % 6 = 3) (hh : Even h) (hle : h ≤ 8 * u) :
    HasGDD12 u h := by
  have : NeZero u := ⟨by omega⟩
  obtain ⟨B, hB⟩ := lemmaW u h hu hh hle
  let f : WPt u 4 h → Fin (12 * u + h) := Sum.elim
    (fun z => ⟨12 * z.1.1.val + 4 * z.1.2.val + z.2.val, by
      have := z.1.1.val_lt; have := z.1.2.val_lt; have := z.2.isLt; omega⟩)
    (fun j => ⟨12 * u + j.val, by omega⟩)
  have hf : Function.Injective f := by
    rintro (⟨⟨x, a⟩, c⟩ | j) (⟨⟨y, b⟩, d⟩ | j') e <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at e
    · have := x.val_lt; have := y.val_lt; have := a.val_lt; have := b.val_lt
      have := c.isLt; have := d.isLt
      have e1 : x.val = y.val := by omega
      have e2 : a.val = b.val := by omega
      have e3 : c.val = d.val := by omega
      rw [ZMod.val_injective u e1, ZMod.val_injective 3 e2, Fin.ext e3]
    · have := x.val_lt; have := a.val_lt; have := c.isLt; omega
    · have := y.val_lt; have := b.val_lt; have := d.isLt; omega
    · rw [Fin.ext (by omega : j.val = j'.val)]
  refine hB.transfer f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩) ?_
  · simp [ZMod.card]; ring
  · rintro (⟨⟨x, a⟩, c⟩ | j) (⟨⟨y, b⟩, d⟩ | j') <;>
      simp only [f, wGroup, grp12, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, iff_false,
        Option.some.injEq]
    · have := x.val_lt; have := y.val_lt; have := a.val_lt; have := b.val_lt
      have := c.isLt; have := d.isLt
      rw [← (ZMod.val_injective u).eq_iff]
      omega
    · have := x.val_lt; have := a.val_lt; have := c.isLt; omega
    · have := y.val_lt; have := b.val_lt; have := d.isLt; omega
    · simp only [iff_true]; omega

/-! ## Lemma R: inflate any master with disjoint parallel classes -/

/-- A master: a 3-GDD (`td`) on `P` with groups the fibres of `g`, and a class number for each
block; for `n < c` the blocks of class `n` form a parallel class (`par`). Classes are disjoint
because `cls` is a function. -/
structure Master (P ι : Type*) [Fintype P] [DecidableEq P] where
  g : P → ι
  B : Finset (Finset P)
  td : IsTriangleDecomposition (gdd g) B
  c : ℕ
  cls : Finset P → ℕ
  par : ∀ n < c, ∀ p, ∃! b, b ∈ B ∧ cls b = n ∧ p ∈ b

/-- Points of the inflated master: `P × Fin k`, plus a hole of `h` points. -/
abbrev RPt (P : Type*) (k h : ℕ) := (P × Fin k) ⊕ Fin h

/-- Groups of the inflated master: `some (g p)` over each master group, `none` for the hole. -/
def rGroup {P ι : Type*} (g : P → ι) (k h : ℕ) : RPt P k h → Option ι :=
  Sum.elim (fun z => some (g z.1)) (fun _ => none)

namespace Master

variable {P ι : Type*} [Fintype P] [DecidableEq P] (M : Master P ι)

/-- Oriented master triangles: the blocks, each with a fixed numbering of its corners. -/
abbrev T := {b // b ∈ M.B}

/-- Corner `r` of a block. -/
noncomputable def pt (τ : M.T) (r : Fin 3) : P :=
  ((τ.1.equivFinOfCardEq (M.td.1 τ.1 τ.2).1).symm r).1

theorem pt_mem (τ : M.T) (r : Fin 3) : M.pt τ r ∈ τ.1 :=
  ((τ.1.equivFinOfCardEq (M.td.1 τ.1 τ.2).1).symm r).2

theorem pt_inj (τ : M.T) : Function.Injective (M.pt τ) := fun _ _ h =>
  (τ.1.equivFinOfCardEq (M.td.1 τ.1 τ.2).1).symm.injective (Subtype.ext h)

theorem mem_pt {τ : M.T} {p : P} (hp : p ∈ τ.1) : ∃ r, M.pt τ r = p :=
  ⟨τ.1.equivFinOfCardEq (M.td.1 τ.1 τ.2).1 ⟨p, hp⟩, by simp [pt]⟩

theorem pt_cross (τ : M.T) {r s : Fin 3} (h : r ≠ s) : M.g (M.pt τ r) ≠ M.g (M.pt τ s) :=
  (M.td.1 τ.1 τ.2).2 _ (M.pt_mem τ r) _ (M.pt_mem τ s) (fun e => h (M.pt_inj τ e))

theorem orient_exists {p q : P} (h : M.g p ≠ M.g q) :
    ∃ τ : M.T, ∃ r s, M.pt τ r = p ∧ M.pt τ s = q := by
  obtain ⟨b, ⟨hb, hp, hq⟩, -⟩ := M.td.2 p q h
  obtain ⟨r, hr⟩ := M.mem_pt (τ := ⟨b, hb⟩) hp
  obtain ⟨s, hs⟩ := M.mem_pt (τ := ⟨b, hb⟩) hq
  exact ⟨⟨b, hb⟩, r, s, hr, hs⟩

theorem orient_uniq {τ τ' : M.T} {r s r' s' : Fin 3} (hrs : r ≠ s)
    (h1 : M.pt τ r = M.pt τ' r') (h2 : M.pt τ s = M.pt τ' s') : τ = τ' := by
  obtain ⟨b, -, hu⟩ := M.td.2 _ _ (M.pt_cross τ hrs)
  have e1 := hu τ.1 ⟨τ.2, M.pt_mem τ r, M.pt_mem τ s⟩
  have e2 := hu τ'.1 ⟨τ'.2, by rw [h1]; exact M.pt_mem τ' r', by rw [h2]; exact M.pt_mem τ' s'⟩
  exact Subtype.ext (e1.trans e2.symm)

variable {k : ℕ} [NeZero k]

/-- Released classes: class `n < c` gets `I_j` with `2j = min (2k) (h − 2kn)` matchings; every
other block gets `I_0`. -/
def jT (k h : ℕ) (τ : M.T) : ℕ :=
  if M.cls τ.1 < M.c then min (2 * k) (h - 2 * k * M.cls τ.1) / 2 else 0

theorem jT_le (k h : ℕ) (τ : M.T) : M.jT k h τ ≤ k := by unfold jT; split_ifs <;> omega

/-- The inflated corner: local point `v` of the `K_{k,k,k}` over `τ`. -/
noncomputable def emb (τ : M.T) (v : Fin (3 * k)) : P × Fin k := (M.pt τ (rl v), cp v)

theorem emb_inj (τ : M.T) : Function.Injective (M.emb (k := k) τ) := by
  intro v v' e
  simp only [emb, Prod.mk.injEq] at e
  rw [← lv_rl_cp v, ← lv_rl_cp v', M.pt_inj τ e.1, e.2]

theorem cls_exists {n : ℕ} (hn : n < M.c) (z : P × Fin k) :
    ∃ τ v, M.cls τ.1 = n ∧ M.emb τ v = z := by
  obtain ⟨b, ⟨hb, hcl, hz⟩, -⟩ := M.par n hn z.1
  obtain ⟨r, hr⟩ := M.mem_pt (τ := ⟨b, hb⟩) hz
  exact ⟨⟨b, hb⟩, lv r z.2, hcl, by simp only [emb, rl_lv, cp_lv, hr]⟩

theorem cls_uniq {n : ℕ} (hn : n < M.c) {τ τ' : M.T} {v v' : Fin (3 * k)}
    (h : M.cls τ.1 = n) (h' : M.cls τ'.1 = n) (e : M.emb τ v = M.emb τ' v') :
    τ = τ' ∧ v = v' := by
  simp only [emb, Prod.mk.injEq] at e
  obtain ⟨b, -, hu⟩ := M.par n hn (M.pt τ (rl v))
  have e1 := hu τ.1 ⟨τ.2, h, M.pt_mem τ _⟩
  have e2 := hu τ'.1 ⟨τ'.2, h', by rw [e.1]; exact M.pt_mem τ' _⟩
  have ht : τ = τ' := Subtype.ext (e1.trans e2.symm)
  subst ht
  exact ⟨rfl, by rw [← lv_rl_cp v, ← lv_rl_cp v', M.pt_inj τ e.1, e.2]⟩

variable (F : Filling k)

/-- The perfect matching of hole point `η`: on class `η / 2k`, matching `η % 2k` of each block's
filling. -/
noncomputable def sig (h η : ℕ) (z : P × Fin k) : P × Fin k := by
  classical
  exact if hz : ∃ τv : M.T × Fin (3 * k), M.cls τv.1.1 = η / (2 * k) ∧ M.emb τv.1 τv.2 = z then
    M.emb hz.choose.1 (F.pm (M.jT k h hz.choose.1) (η % (2 * k)) hz.choose.2) else z

/-- The embedding of the `K_{k,k,k}` over `τ`. -/
noncomputable def embR (h : ℕ) (τ : M.T) : Fin (3 * k) ↪ RPt P k h :=
  ⟨fun v => Sum.inl (M.emb τ v), fun _ _ e => M.emb_inj τ (Sum.inl_injective e)⟩

/-- Pieces: for each block, what its filling covers by triangles; for each hole point, its cone
over its perfect matching. -/
noncomputable def pieceG (h : ℕ) : M.T ⊕ Fin h → SimpleGraph (RPt P k h) :=
  Sum.elim (fun τ => (F.locG (M.jT k h τ)).map (M.embR h τ)) (fun η => coneG η (M.sig F h η.val))

noncomputable def pieceB (h : ℕ) : M.T ⊕ Fin h → Finset (Finset (RPt P k h)) :=
  Sum.elim (fun τ => (F.tris (M.jT k h τ)).image (Finset.map (M.embR h τ)))
    (fun η => coneB η (M.sig F h η.val))

variable {F}

theorem sig_eq {h η : ℕ} (hn : η / (2 * k) < M.c) {τ : M.T} {v : Fin (3 * k)}
    (hτ : M.cls τ.1 = η / (2 * k)) :
    M.sig F h η (M.emb τ v) = M.emb τ (F.pm (M.jT k h τ) (η % (2 * k)) v) := by
  have hz : ∃ τv : M.T × Fin (3 * k), M.cls τv.1.1 = η / (2 * k) ∧ M.emb τv.1 τv.2 = M.emb τ v :=
    ⟨(τ, v), hτ, rfl⟩
  unfold sig
  rw [dif_pos hz]
  obtain ⟨h1, h2⟩ := hz.choose_spec
  obtain ⟨e1, e2⟩ := M.cls_uniq hn h1 hτ h2
  rw [e1, e2]

theorem q_lt {h η : ℕ} (hh : h % 2 = 0) (hη : η < h) (hn : η / (2 * k) < M.c) {τ : M.T}
    (hτ : M.cls τ.1 = η / (2 * k)) : η % (2 * k) < 2 * M.jT k h τ := by
  unfold jT; rw [if_pos (hτ ▸ hn), hτ]
  have e := Nat.div_add_mod η (2 * k)
  have hm := Nat.mod_lt η (two_k_pos (k := k))
  have ev : 2 * k * (η / (2 * k)) = 2 * (k * (η / (2 * k))) := by ring
  omega

theorem sig_spec {h η : ℕ} (hle : h ≤ 2 * k * M.c) (hη : η < h) (z : P × Fin k) :
    ∃ τ v, M.cls τ.1 = η / (2 * k) ∧ η / (2 * k) < M.c ∧ M.emb τ v = z ∧
      M.sig F h η z = M.emb τ (F.pm (M.jT k h τ) (η % (2 * k)) v) := by
  have hn : η / (2 * k) < M.c := by
    rw [Nat.div_lt_iff_lt_mul two_k_pos]
    exact lt_of_lt_of_le hη (hle.trans (le_of_eq (by ring)))
  obtain ⟨τ, v, hτ, rfl⟩ := M.cls_exists hn z
  exact ⟨τ, v, hτ, hn, rfl, M.sig_eq hn hτ⟩

variable (hF : F.OK)
include hF

theorem sig_inv {h η : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c) (hη : η < h)
    (z : P × Fin k) : M.sig F h η (M.sig F h η z) = z := by
  obtain ⟨τ, v, hτ, hn, rfl, e⟩ := M.sig_spec hle hη z
  rw [e, M.sig_eq hn hτ, (hF.lo4 _ (M.jT_le k h τ) _ (M.q_lt hh hη hn hτ) v).1]

theorem sig_ne {h η : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c) (hη : η < h)
    (z : P × Fin k) : M.sig F h η z ≠ z := by
  obtain ⟨τ, v, hτ, hn, rfl, e⟩ := M.sig_spec hle hη z
  rw [e]; intro e'
  have := M.emb_inj τ e'
  exact (hF.lo4 _ (M.jT_le k h τ) _ (M.q_lt hh hη hn hτ) v).2 (by rw [this])

theorem sig_cross {h η : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c) (hη : η < h)
    (z : P × Fin k) : M.g (M.sig F h η z).1 ≠ M.g z.1 := by
  obtain ⟨τ, v, hτ, hn, rfl, e⟩ := M.sig_spec hle hη z
  rw [e]
  exact M.pt_cross τ (rl_ne (hF.lo4 _ (M.jT_le k h τ) _ (M.q_lt hh hη hn hτ) v).2)

/-- Two hole points whose matchings share an edge are equal. -/
theorem sig_sig {h η η' : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c)
    (hη : η < h) (hη' : η' < h) {z z' : P × Fin k} (e : M.sig F h η z = z')
    (e' : M.sig F h η' z = z') : η = η' := by
  obtain ⟨τ1, v1, h1, hn1, rfl, s1⟩ := M.sig_spec hle hη z
  obtain ⟨τ2, v2, h2, hn2, e0, s2⟩ := M.sig_spec hle hη' (M.emb τ1 v1)
  rw [s1] at e
  rw [s2] at e'
  have hq1 := M.q_lt hh hη hn1 h1
  have hq2 := M.q_lt hh hη' hn2 h2
  have hrr : rl v2 ≠ rl (F.pm (M.jT k h τ2) (η' % (2 * k)) v2) :=
    (rl_ne (hF.lo4 _ (M.jT_le k h τ2) _ hq2 v2).2).symm
  have p1 : M.pt τ2 (rl v2) = M.pt τ1 (rl v1) := congrArg Prod.fst e0
  have p2 : M.pt τ2 (rl (F.pm (M.jT k h τ2) (η' % (2 * k)) v2)) =
      M.pt τ1 (rl (F.pm (M.jT k h τ1) (η % (2 * k)) v1)) :=
    congrArg Prod.fst (e'.trans e.symm)
  have ht := M.orient_uniq hrr p1 p2
  subst ht
  have hv := M.emb_inj τ2 e0
  subst hv
  have hpm := M.emb_inj τ2 (e'.trans e.symm)
  have hq := hF.lo5 _ (M.jT_le k h τ2) _ hq2 _ hq1 v2 hpm
  rw [← Nat.div_add_mod η (2 * k), ← Nat.div_add_mod η' (2 * k), ← h1, ← h2, hq]

theorem loc_adj {h : ℕ} {τ : M.T} {x y : RPt P k h} :
    (M.pieceG F h (Sum.inl τ)).Adj x y ↔
      ∃ v w, F.rem (M.jT k h τ) v w ∧ x = Sum.inl (M.emb τ v) ∧ y = Sum.inl (M.emb τ w) := by
  simp only [pieceG, Sum.elim_inl, SimpleGraph.map_adj, Filling.locG_adj hF (M.jT_le k h τ)]
  constructor
  · rintro ⟨v, w, hr, rfl, rfl⟩; exact ⟨v, w, hr, rfl, rfl⟩
  · rintro ⟨v, w, hr, rfl, rfl⟩; exact ⟨v, w, hr, rfl, rfl⟩

/-- An edge covered by a triangle of a filling is in no hole matching. -/
theorem loc_cone_excl {h : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c)
    {τ : M.T} {v w : Fin (3 * k)} (hr : F.rem (M.jT k h τ) v w) (η : Fin h) :
    ¬ (coneG η (M.sig F h η.val)).Adj (Sum.inl (M.emb τ v)) (Sum.inl (M.emb τ w)) := by
  have key : ∀ {v w : Fin (3 * k)}, F.rem (M.jT k h τ) v w →
      M.sig F h η.val (M.emb τ v) ≠ M.emb τ w := by
    intro v w hr e
    obtain ⟨τ'', v'', hτ'', hn'', e0, es⟩ := M.sig_spec hle η.isLt (M.emb τ v)
    rw [es] at e
    have hq := M.q_lt hh η.isLt hn'' hτ''
    have hrr : rl v'' ≠ rl (F.pm (M.jT k h τ'') (η.val % (2 * k)) v'') :=
      (rl_ne (hF.lo4 _ (M.jT_le k h τ'') _ hq v'').2).symm
    have p1 : M.pt τ'' (rl v'') = M.pt τ (rl v) := congrArg Prod.fst e0
    have p2 : M.pt τ'' (rl (F.pm (M.jT k h τ'') (η.val % (2 * k)) v'')) = M.pt τ (rl w) :=
      congrArg Prod.fst e
    have ht : τ'' = τ := M.orient_uniq hrr p1 p2
    subst ht
    have hv := M.emb_inj τ'' e0
    subst hv
    exact hr.2 _ hq (M.emb_inj τ'' e)
  rw [coneG_inl]
  rintro ⟨-, e | e⟩
  · exact key hr e
  · exact key (hF.lo3 _ (M.jT_le k h τ) _ _ hr) e

theorem cone_cone {h : ℕ} (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c) {η η' : Fin h}
    {x y : RPt P k h} (h1 : (coneG η (M.sig F h η.val)).Adj x y)
    (h2 : (coneG η' (M.sig F h η'.val)).Adj x y) : η = η' := by
  rcases x with z | c <;> rcases y with z' | c'
  · rw [coneG_inl] at h1 h2
    have n1 : M.sig F h η.val z = z' := by
      rcases h1.2 with e | e
      · exact e
      · rw [← e, M.sig_inv hF hh hle η.isLt]
    have n2 : M.sig F h η'.val z = z' := by
      rcases h2.2 with e | e
      · exact e
      · rw [← e, M.sig_inv hF hh hle η'.isLt]
    exact Fin.ext (M.sig_sig hF hh hle η.isLt η'.isLt n1 n2)
  · exact (coneG_inr h1.symm).1.symm.trans (coneG_inr h2.symm).1
  · exact (coneG_inr h1).1.symm.trans (coneG_inr h2).1
  · obtain ⟨-, z, hz⟩ := coneG_inr h1; cases hz

/-- **Lemma R, any weight (master form).** Inflate the master by `k`: fill each block with
`I_0`, or on the released classes with `I_j`, and cone the class matchings to `h` hole points.
For every even `h ≤ 2kc` this is a triangle decomposition of the GDD whose groups are the
master's groups times `Fin k`, plus the hole. -/
theorem lemmaR_gen (h : ℕ) (hh : h % 2 = 0) (hle : h ≤ 2 * k * M.c) :
    IsTriangleDecomposition (gdd (rGroup M.g k h)) (univ.biUnion (M.pieceB F h)) := by
  apply IsTriangleDecomposition.biUnion (M.pieceG F h)
  · rintro (τ | η)
    · exact (Filling.loc_isTD hF (M.jT_le k h τ)).map (M.embR h τ)
    · exact cone_isTD η (M.sig F h η.val) (M.sig_inv hF hh hle η.isLt)
        (M.sig_ne hF hh hle η.isLt)
  · rintro (τ | η) x y hadj <;> rw [gdd_adj]
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (M.loc_adj hF).1 hadj
      simp only [rGroup, Sum.elim_inl, ne_eq, Option.some.injEq]
      exact M.pt_cross τ (rl_ne hr.1)
    · change (coneG η (M.sig F h η.val)).Adj x y at hadj
      rcases x with z | c <;> rcases y with z' | c'
      · simp only [rGroup, Sum.elim_inl, ne_eq, Option.some.injEq]
        rcases ((coneG_inl).1 hadj).2 with e | e
        · rw [← e]; exact (M.sig_cross hF hh hle η.isLt z).symm
        · rw [← e]; exact M.sig_cross hF hh hle η.isLt z'
      · simp [rGroup]
      · simp [rGroup]
      · obtain ⟨-, z, hz⟩ := coneG_inr hadj; cases hz
  · intro x y hxy
    rw [gdd_adj] at hxy
    rcases x with z | c <;> rcases y with z' | c'
    · simp only [rGroup, Sum.elim_inl, ne_eq, Option.some.injEq] at hxy
      obtain ⟨τ, r, s, hr, hs⟩ := M.orient_exists hxy
      have hrs : r ≠ s := by rintro rfl; exact hxy (by rw [← hr, ← hs])
      have hv : M.emb τ (lv r z.2) = z := by simp only [emb, rl_lv, cp_lv, hr]
      have hw' : M.emb τ (lv s z'.2) = z' := by simp only [emb, rl_lv, cp_lv, hs]
      have hpart : kpart k (lv r z.2) ≠ kpart k (lv s z'.2) := by
        intro e; apply hrs
        rw [← rl_lv r z.2, ← rl_lv s z'.2]; exact Fin.ext e
      by_cases hR : F.rem (M.jT k h τ) (lv r z.2) (lv s z'.2)
      · exact ⟨Sum.inl τ, (M.loc_adj hF).2 ⟨_, _, hR, by rw [hv], by rw [hw']⟩⟩
      · have : ∃ q < 2 * M.jT k h τ, F.pm (M.jT k h τ) q (lv r z.2) = lv s z'.2 := by
          by_contra hc; push Not at hc; exact hR ⟨hpart, hc⟩
        obtain ⟨q, hq, hpm⟩ := this
        have hc : M.cls τ.1 < M.c := by
          by_contra hc; unfold jT at hq; rw [if_neg hc] at hq; omega
        have hq' : 2 * k * M.cls τ.1 + q < h := by
          unfold jT at hq; rw [if_pos hc] at hq; omega
        have hqk : q < 2 * k := by have := M.jT_le k h τ; omega
        have e1 : (2 * k * M.cls τ.1 + q) / (2 * k) = M.cls τ.1 := by
          rw [Nat.mul_add_div two_k_pos, Nat.div_eq_of_lt hqk, add_zero]
        have e2 : (2 * k * M.cls τ.1 + q) % (2 * k) = q := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hqk]
        refine ⟨Sum.inr ⟨2 * k * M.cls τ.1 + q, hq'⟩, ?_⟩
        change (coneG _ (M.sig F h (2 * k * M.cls τ.1 + q))).Adj (Sum.inl z) (Sum.inl z')
        rw [coneG_inl]
        refine ⟨?_, Or.inl ?_⟩
        · rintro rfl; exact hxy rfl
        · rw [← hv, ← hw', M.sig_eq (by rw [e1]; exact hc) e1.symm, e2, hpm]
    · exact ⟨Sum.inr c', (coneG_apex c' _ z).symm⟩
    · exact ⟨Sum.inr c, coneG_apex c _ z'⟩
    · exact absurd rfl hxy
  · rintro (τ | η) (τ' | η') x y h1 h2
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (M.loc_adj hF).1 h1
      obtain ⟨v', w', -, e1, e2⟩ := (M.loc_adj hF).1 h2
      have p1 : M.pt τ (rl v) = M.pt τ' (rl v') := congrArg Prod.fst (Sum.inl_injective e1)
      have p2 : M.pt τ (rl w) = M.pt τ' (rl w') := congrArg Prod.fst (Sum.inl_injective e2)
      rw [M.orient_uniq (rl_ne hr.1) p1 p2]
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (M.loc_adj hF).1 h1
      exact absurd h2 (M.loc_cone_excl hF hh hle hr η')
    · obtain ⟨v, w, hr, rfl, rfl⟩ := (M.loc_adj hF).1 h2
      exact absurd h1 (M.loc_cone_excl hF hh hle hr η)
    · rw [M.cone_cone hF hh hle h1 h2]

end Master

/-- **Lemma R, any weight.** Let `B` be a 3-GDD on `P` (groups the fibres of `g`) with `c`
pairwise disjoint parallel classes `C 0, …, C (c−1)`, and let `F` be a weight-`k` filling
family. For every even `h ≤ 2kc` there is a 3-GDD on `(P × Fin k) ⊕ Fin h` whose groups are
`{group} × Fin k` and the hole `Fin h`. -/
theorem lemmaR_gen {P ι : Type*} [Fintype P] [DecidableEq P] {k : ℕ} [NeZero k] {F : Filling k}
    (hF : F.OK) (g : P → ι) (B : Finset (Finset P)) (hB : IsTriangleDecomposition (gdd g) B)
    (c : ℕ) (C : ℕ → Finset (Finset P)) (hCB : ∀ n < c, C n ⊆ B)
    (hdisj : ∀ n < c, ∀ n' < c, n ≠ n' → Disjoint (C n) (C n'))
    (hpar : ∀ n < c, ∀ p, ∃! b, b ∈ C n ∧ p ∈ b) (h : ℕ) (hh : Even h) (hle : h ≤ 2 * k * c) :
    ∃ B' : Finset (Finset (RPt P k h)), IsTriangleDecomposition (gdd (rGroup g k h)) B' := by
  classical
  let cls : Finset P → ℕ := fun b => if hb : ∃ n, n < c ∧ b ∈ C n then Nat.find hb else c
  have hcls : ∀ n < c, ∀ b, b ∈ C n → cls b = n := by
    intro n hn b hb
    have hex : ∃ n, n < c ∧ b ∈ C n := ⟨n, hn, hb⟩
    have hs := Nat.find_spec hex
    show (if hb : ∃ n, n < c ∧ b ∈ C n then Nat.find hb else c) = n
    rw [dif_pos hex]
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj _ hs.1 n hn hne) hs.2 hb
  have hcls' : ∀ n < c, ∀ b, cls b = n → b ∈ C n := by
    intro n hn b hb
    change (if hb : ∃ n, n < c ∧ b ∈ C n then Nat.find hb else c) = n at hb
    by_cases hex : ∃ n, n < c ∧ b ∈ C n
    · rw [dif_pos hex] at hb
      have hs := Nat.find_spec hex
      rw [hb] at hs; exact hs.2
    · rw [dif_neg hex] at hb; omega
  have hpar' : ∀ n < c, ∀ p, ∃! b, b ∈ B ∧ cls b = n ∧ p ∈ b := by
    intro n hn p
    obtain ⟨b, ⟨hb, hp⟩, hu⟩ := hpar n hn p
    refine ⟨b, ⟨hCB n hn hb, hcls n hn b hb, hp⟩, ?_⟩
    rintro b' ⟨-, hb', hp'⟩
    exact hu b' ⟨hcls' n hn b' hb', hp'⟩
  exact ⟨_, (Master.mk g B hB c cls hpar').lemmaR_gen hF h (Nat.even_iff.1 hh) hle⟩

/-- **Lemma R** (w11 §4). A 3-GDD on `P` with `c` pairwise disjoint parallel classes, inflated
by 2 with the octahedron pieces (`F2`, the W2 ingredients), gives for every even `h ≤ 4c` a
3-GDD on `(P × Fin 2) ⊕ Fin h` with groups `{group} × Fin 2` and the hole. For a master of type
`6^t` this is type `12^t h^1` (`master_hasGDD12`). -/
theorem lemmaR {P ι : Type*} [Fintype P] [DecidableEq P] (g : P → ι) (B : Finset (Finset P))
    (hB : IsTriangleDecomposition (gdd g) B) (c : ℕ) (C : ℕ → Finset (Finset P))
    (hCB : ∀ n < c, C n ⊆ B) (hdisj : ∀ n < c, ∀ n' < c, n ≠ n' → Disjoint (C n) (C n'))
    (hpar : ∀ n < c, ∀ p, ∃! b, b ∈ C n ∧ p ∈ b) (h : ℕ) (hh : Even h) (hle : h ≤ 4 * c) :
    ∃ B' : Finset (Finset (RPt P 2 h)), IsTriangleDecomposition (gdd (rGroup g 2 h)) B' :=
  lemmaR_gen F2_ok g B hB c C hCB hdisj hpar h hh (by omega)

end Tuza32.Designs

/-! ## A sliced checker for `g^t s^1` designs and its bridge to `IsTriangleDecomposition`

`groupG`, `RequiredG`, `DesignG`, `checkG` are lean3's `group`, `Required`, `Design`, `check`
with the group size `12` replaced by `g`; the soundness proof is lean3's, generalised. -/

namespace Tuza32

set_option linter.unusedSectionVars false

/-- Group of point `x` in a `g^t s^1` design. `group t = groupG 12 t`. -/
def groupG (g t x : Nat) : Nat := min t (x / g)

def RequiredG (g t s : Nat) (p : Edge) : Prop :=
  p.1 < p.2 ∧ p.2 < g*t+s ∧ groupG g t p.1 ≠ groupG g t p.2

instance (g t s : Nat) (p : Edge) : Decidable (RequiredG g t s p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Every required pair occurs exactly once among the edges of `ts`, every other pair never. -/
def DesignG (g t s : Nat) (ts : List Triangle) : Prop :=
  ∀ p : Edge, (edges ts).count p = if RequiredG g t s p then 1 else 0

/-- lean3's `Design` is the case `g = 12`. -/
theorem design_iff_designG {t s : Nat} {ts : List Triangle} :
    Design t s ts ↔ DesignG 12 t s ts := Iff.rfl

def requiredEdgesG (g t s lo hi : Nat) : List Edge :=
  let n := g*t+s
  ((List.range n).filter fun a => rowTest n lo hi (a, 0)).flatMap fun a =>
    ((List.range n).filter fun b => decide (RequiredG g t s (a, b))).map (a, ·)

def scanG (g t s lo : Nat) : List Edge → Nat → Option Nat
  | [], mask => some mask
  | p :: ps, mask =>
    let k := key (g*t+s) lo p
    if decide (RequiredG g t s p) && !(mask.testBit k) then
      scanG g t s lo ps (mask ||| (2^k))
    else none

def checkRowsG (g t s lo hi : Nat) (ts : List Triangle) : Bool :=
  let n := g*t+s
  match scanG g t s lo ((edges ts).filter (rowTest n lo hi)) 0 with
  | none => false
  | some mask => mask == maskOf n lo (requiredEdgesG g t s lo hi)

def checkG (g t s : Nat) (ts : List Triangle) : Bool :=
  (List.range ((g*t+s)/16+1)).all fun i => checkRowsG g t s (16*i) (16*(i+1)) ts

theorem rowTest_iffG {n lo hi : Nat} {p : Edge} :
    rowTest n lo hi p = true ↔ InRows n lo hi p := by
  simp [rowTest, InRows]

theorem row_lowerG {n lo hi : Nat} {p : Edge} (h : InRows n lo hi p) :
    lo ≤ p.1 := Nat.le_trans h.1 (Nat.min_le_right _ _)

theorem key_injG {n lo : Nat} {p q : Edge} (hp : lo ≤ p.1 ∧ p.2 < n)
    (hq : lo ≤ q.1 ∧ q.2 < n) (h : key n lo p = key n lo q) : p = q := by
  have hn : 0 < n := Nat.zero_lt_of_lt hp.2
  have ha := congrArg (fun k => k / n) h
  have hb := congrArg (fun k => k % n) h
  simp only [key, Nat.mul_add_div hn, Nat.div_eq_of_lt hp.2, Nat.div_eq_of_lt hq.2,
    Nat.add_zero] at ha
  simp only [key, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.2] at hb
  have hp' := hp.1
  have hq' := hq.1
  exact Prod.ext (by omega) hb

theorem mem_requiredEdgesG {g t s lo hi : Nat} {p : Edge} :
    p ∈ requiredEdgesG g t s lo hi ↔ RequiredG g t s p ∧ InRows (g*t+s) lo hi p := by
  rcases p with ⟨a, b⟩
  simp only [requiredEdgesG, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, rowTest_iffG, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨_, hs⟩, y, ⟨_, hr⟩, rfl, rfl⟩
    exact ⟨hr, hs⟩
  · rintro ⟨hr, hs⟩
    exact ⟨a, ⟨Nat.lt_trans hr.1 hr.2.1, hs⟩, b, ⟨hr.2.1, hr⟩, rfl, rfl⟩

theorem fold_bitG (n lo k : Nat) (ps : List Edge) (start : Nat) :
    (ps.foldl (fun mask p => mask ||| (2^key n lo p)) start).testBit k =
      (start.testBit k || decide (k ∈ ps.map (key n lo))) := by
  induction ps generalizing start with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow, List.map_cons,
      List.mem_cons, Bool.or_assoc]
    by_cases heq : k = key n lo p
    · subst k
      simp
    · simp [heq, Ne.symm heq]

theorem count_keyG {n lo : Nat} {p : Edge} (hp : lo ≤ p.1 ∧ p.2 < n) (ps : List Edge)
    (valid : ∀ q ∈ ps, lo ≤ q.1 ∧ q.2 < n) :
    (ps.map (key n lo)).count (key n lo p) = ps.count p := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have hq := valid q (List.mem_cons_self ..)
    have heq : key n lo q = key n lo p ↔ q = p := ⟨key_injG hq hp, congrArg (key n lo)⟩
    simp only [List.map_cons, List.count_cons, beq_iff_eq, heq]
    rw [ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))]

theorem count_filterG (f : Edge → Bool) {p : Edge} (hp : f p = true) (ps : List Edge) :
    (ps.filter f).count p = ps.count p := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    by_cases hq : f q = true
    · simp [hq, List.count_cons, ih]
    · have hne : q ≠ p := fun h => hq (h ▸ hp)
      simp [hq, hne, ih]

theorem scanG_spec {g t s lo start last : Nat} {ps : List Edge}
    (h : scanG g t s lo ps start = some last) :
    (∀ p ∈ ps, RequiredG g t s p) ∧
    ∀ k, (last.testBit k).toNat =
      (start.testBit k).toNat + (ps.map (key (g*t+s) lo)).count k := by
  induction ps generalizing start with
  | nil =>
    simp only [scanG, Option.some.injEq] at h
    subst last
    simp
  | cons p ps ih =>
    simp only [scanG] at h
    split at h
    next htake =>
      have htake' : RequiredG g t s p ∧ start.testBit (key (g*t+s) lo p) = false := by
        simpa using htake
      obtain ⟨valid, count⟩ := ih h
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hin
        · exact htake'.1
        · exact valid q hin
      · intro k
        rw [count k, Nat.testBit_or, Nat.testBit_two_pow, List.map_cons, List.count_cons]
        by_cases heq : key (g*t+s) lo p = k
        · subst k
          simp [htake'.2, Nat.one_add]
        · simp [heq]
    next => contradiction

theorem checkRowsG_sound {g t s lo hi : Nat} {ts : List Triangle} {p : Edge}
    (h : checkRowsG g t s lo hi ts = true) (hp : InRows (g*t+s) lo hi p) :
    (edges ts).count p = if RequiredG g t s p then 1 else 0 := by
  let n := g*t+s
  let ps := (edges ts).filter (rowTest n lo hi)
  have hf : ps.count p = (edges ts).count p :=
    count_filterG _ (rowTest_iffG.mpr hp) _
  rw [← hf]
  change (match scanG g t s lo ps 0 with
    | none => false
    | some mask => mask == maskOf n lo (requiredEdgesG g t s lo hi)) = true at h
  split at h
  next => contradiction
  next seen hscan =>
    have hmask : seen = maskOf n lo (requiredEdgesG g t s lo hi) := eq_of_beq h
    obtain ⟨valid, count⟩ := scanG_spec hscan
    by_cases hr : RequiredG g t s p
    · have hm : key n lo p ∈ (requiredEdgesG g t s lo hi).map (key n lo) :=
        List.mem_map.mpr ⟨p, mem_requiredEdgesG.mpr ⟨hr, hp⟩, rfl⟩
      have hbounds (q : Edge) (hq : q ∈ ps) : lo ≤ q.1 ∧ q.2 < n :=
        ⟨row_lowerG (rowTest_iffG.mp (List.mem_filter.mp hq).2), (valid q hq).2.1⟩
      have hz := count (key n lo p)
      rw [hmask, maskOf, fold_bitG, count_keyG ⟨row_lowerG hp, hr.2.1⟩ ps hbounds] at hz
      simpa [hr, hm] using hz.symm
    · have hzero : ps.count p = 0 := List.count_eq_zero.mpr (fun hm => hr (valid p hm))
      simpa [hr] using hzero

theorem checkG_sound {g t s : Nat} {ts : List Triangle} (h : checkG g t s ts = true) :
    DesignG g t s ts := by
  intro p
  let n := g*t+s
  let i := min n p.1 / 16
  have hm := Nat.min_le_left n p.1
  have hidx : i < n/16+1 := by dsimp [i]; omega
  have hp : InRows n (16*i) (16*(i+1)) p := by
    dsimp [InRows, i]
    constructor <;> omega
  exact checkRowsG_sound (List.all_eq_true.mp h i (List.mem_range.mpr hidx)) hp

/-! ### From a checked list of triples to a triangle decomposition -/

/-- The three edges of a triple, as `edges` lists them. -/
def edgesOf (tr : Triangle) : List Edge :=
  [(min tr.1 tr.2.1, max tr.1 tr.2.1), (min tr.1 tr.2.2, max tr.1 tr.2.2),
    (min tr.2.1 tr.2.2, max tr.2.1 tr.2.2)]

theorem edges_eq (ts : List Triangle) : edges ts = ts.flatMap edgesOf := by
  unfold edges
  congr 1

/-- Two different list members that both contain `p` make `p` occur at least twice. -/
theorem count_flatMap_two {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → List β)
    (p : β) : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → x ≠ y → p ∈ f x → p ∈ f y →
      2 ≤ (l.flatMap f).count p
  | [], _, _, hx, _, _, _, _ => by simp at hx
  | z :: l, x, y, hx, hy, hxy, px, py => by
    rw [List.flatMap_cons, List.count_append]
    have c1 : ∀ w, w ∈ l → p ∈ f w → 0 < (l.flatMap f).count p := fun w hw pw =>
      List.count_pos_iff.2 (List.mem_flatMap.2 ⟨w, hw, pw⟩)
    rcases List.mem_cons.1 hx with rfl | hx'
    · have := c1 y ((List.mem_cons.1 hy).resolve_left (Ne.symm hxy)) py
      have := List.count_pos_iff.2 px
      omega
    · rcases List.mem_cons.1 hy with rfl | hy'
      · have := c1 x hx' px
        have := List.count_pos_iff.2 py
        omega
      · have := count_flatMap_two f p hx' hy' hxy px py
        omega

theorem req_of_mem {g t s : Nat} {ts : List Triangle} (hD : DesignG g t s ts) {p : Edge}
    (hp : p ∈ edges ts) : RequiredG g t s p := by
  by_contra h
  have := hD p
  rw [if_neg h] at this
  exact (List.count_pos_iff.2 hp).ne' this

theorem req_pair {g t s a b : Nat} (h : RequiredG g t s (min a b, max a b)) :
    a < g*t+s ∧ b < g*t+s ∧ groupG g t a ≠ groupG g t b := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab] at h3
    exact ⟨by omega, by omega, h3⟩
  · rw [min_eq_right hab, max_eq_left hab] at h3
    exact ⟨by omega, by omega, Ne.symm h3⟩

theorem pair_mem_edgesOf {a b c x y : Nat} (hx : x = a ∨ x = b ∨ x = c)
    (hy : y = a ∨ y = b ∨ y = c) (hxy : x ≠ y) : (min x y, max x y) ∈ edgesOf (a, b, c) := by
  simp only [edgesOf, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

theorem mem_of_edgesOf {a b c x y : Nat} (h : (min x y, max x y) ∈ edgesOf (a, b, c)) :
    (x = a ∨ x = b ∨ x = c) ∧ (y = a ∨ y = b ∨ y = c) := by
  simp only [edgesOf, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  omega

/-- The vertices of a triple in a design are in range and in three different groups. -/
theorem tri_facts {g t s : Nat} {ts : List Triangle} (hD : DesignG g t s ts) {a b c : Nat}
    (h : (a, b, c) ∈ ts) :
    a < g*t+s ∧ b < g*t+s ∧ c < g*t+s ∧ groupG g t a ≠ groupG g t b ∧
      groupG g t a ≠ groupG g t c ∧ groupG g t b ≠ groupG g t c := by
  have e : ∀ p ∈ edgesOf (a, b, c), RequiredG g t s p := fun p hp =>
    req_of_mem hD (by rw [edges_eq]; exact List.mem_flatMap.2 ⟨_, h, hp⟩)
  obtain ⟨ha, hb, gab⟩ := req_pair (e (min a b, max a b) (by simp [edgesOf]))
  obtain ⟨-, hc, gac⟩ := req_pair (e (min a c, max a c) (by simp [edgesOf]))
  obtain ⟨-, -, gbc⟩ := req_pair (e (min b c, max b c) (by simp [edgesOf]))
  exact ⟨ha, hb, hc, gab, gac, gbc⟩

/-- The block on `Fin n` of a triple of naturals. -/
def blk (n : Nat) (tr : Triangle) : Finset (Fin n) :=
  Finset.univ.filter fun x => x.val = tr.1 ∨ x.val = tr.2.1 ∨ x.val = tr.2.2

theorem mem_blk {n : Nat} {tr : Triangle} {x : Fin n} :
    x ∈ blk n tr ↔ x.val = tr.1 ∨ x.val = tr.2.1 ∨ x.val = tr.2.2 := by
  simp [blk]

/-- The blocks of a list of triples. -/
def blocks (n : Nat) (ts : List Triangle) : Finset (Finset (Fin n)) := ts.toFinset.image (blk n)

/-- **Bridge.** A list of triples passing `DesignG g t s` (e.g. via `checkG_sound`) is a
triangle decomposition of the `g^t s^1` GDD on `Fin (g*t+s)` (groups `min t (x / g)`). -/
theorem designG_td {g t s : Nat} {ts : List Triangle} (hD : DesignG g t s ts) :
    Designs.IsTriangleDecomposition (Designs.gdd fun x : Fin (g*t+s) => groupG g t x.val)
      (blocks (g*t+s) ts) := by
  refine ⟨fun b hb => ?_, fun x y hxy => ?_⟩
  · obtain ⟨⟨a, b', c⟩, htr, rfl⟩ := Finset.mem_image.1 hb
    rw [List.mem_toFinset] at htr
    obtain ⟨ha, hb, hc, gab, gac, gbc⟩ := tri_facts hD htr
    refine ⟨Finset.card_eq_three.2 ⟨⟨a, ha⟩, ⟨b', hb⟩, ⟨c, hc⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro e; exact gab (by rw [show a = b' from congrArg Fin.val e])
    · intro e; exact gac (by rw [show a = c from congrArg Fin.val e])
    · intro e; exact gbc (by rw [show b' = c from congrArg Fin.val e])
    · ext x; simp [mem_blk, Fin.ext_iff]
    · intro x hx y hy hxy
      rw [mem_blk] at hx hy
      show groupG g t x.val ≠ groupG g t y.val
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] <;>
        first
        | exact absurd (Fin.ext (hx.trans hy.symm)) hxy
        | exact gab | exact gac | exact gbc
        | exact Ne.symm gab | exact Ne.symm gac | exact Ne.symm gbc
  · have hxy' : groupG g t x.val ≠ groupG g t y.val := hxy
    have hne : x.val ≠ y.val := fun e => hxy' (by rw [e])
    have hreq : RequiredG g t s (min x.val y.val, max x.val y.val) := by
      have := x.isLt
      have := y.isLt
      refine ⟨by simp only; omega, by simp only; omega, ?_⟩
      simp only
      rcases le_total x.val y.val with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hxy'
      · rw [min_eq_right h, max_eq_left h]; exact Ne.symm hxy'
    have hc := hD (min x.val y.val, max x.val y.val)
    rw [if_pos hreq] at hc
    have hmem : (min x.val y.val, max x.val y.val) ∈ edges ts := List.count_pos_iff.1 (by omega)
    rw [edges_eq] at hmem
    obtain ⟨⟨a, b, c⟩, htr, hp⟩ := List.mem_flatMap.1 hmem
    obtain ⟨hx, hy⟩ := mem_of_edgesOf hp
    refine ⟨blk _ (a, b, c), ⟨Finset.mem_image.2 ⟨_, List.mem_toFinset.2 htr, rfl⟩,
      mem_blk.2 hx, mem_blk.2 hy⟩, ?_⟩
    rintro b' ⟨hb', hxb, hyb⟩
    obtain ⟨⟨a', b'', c'⟩, htr', rfl⟩ := Finset.mem_image.1 hb'
    rw [List.mem_toFinset] at htr'
    by_contra hne'
    have hdiff : (a', b'', c') ≠ (a, b, c) := fun e => hne' (by rw [e])
    have hp' := pair_mem_edgesOf (mem_blk.1 hxb) (mem_blk.1 hyb) hne
    have := count_flatMap_two edgesOf _ htr' htr hdiff hp' hp
    rw [← edges_eq] at this
    omega

/-- **Bridge from lean3.** A list of triples with lean3's `Design t s ts` (e.g. from
`check_sound`) gives a 3-GDD of type `12^t s^1`. -/
theorem hasGDD12_of_design {t s : Nat} {ts : List Triangle} (h : Design t s ts) :
    Designs.HasGDD12 t s :=
  ⟨_, designG_td (design_iff_designG.1 h)⟩

/-! ### Masters given as data -/

/-- The vertices of a triple. -/
def vertsOf (tr : Triangle) : List Nat := [tr.1, tr.2.1, tr.2.2]

/-- The class check: for each `i < c`, the vertices of the triples labelled `i` are a
permutation of `0, …, n−1`, i.e. those triples form a parallel class. -/
def parCheck (n c : Nat) (md : List (Triangle × Nat)) : Bool :=
  (List.range c).all fun i =>
    ((md.filter fun q => q.2 == i).flatMap fun q => vertsOf q.1).isPerm (List.range n)

theorem flatMap_map_fst (md : List (Triangle × Nat)) :
    (md.map Prod.fst).flatMap edgesOf = md.flatMap fun q => edgesOf q.1 := by
  induction md with
  | nil => rfl
  | cons q l ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]

/-- **Masters as data.** `md` lists the triples of a `6^t` master on `0, …, 6t−1` (groups
`x / 6`), each with a class label. If `checkG 6 t 0` accepts the triples and `parCheck` accepts
the labels `0, …, c−1` as parallel classes, then Lemma R gives `12^t h^1` for every even
`h ≤ 4c`. -/
theorem master_hasGDD12 {t c : Nat} {md : List (Triangle × Nat)}
    (hD : checkG 6 t 0 (md.map Prod.fst) = true) (hP : parCheck (6*t+0) c md = true)
    (h : Nat) (hh : Even h) (hle : h ≤ 4 * c) : Designs.HasGDD12 t h := by
  classical
  have hDes := checkG_sound hD
  have hTD := designG_td hDes
  let L : Nat → List (Triangle × Nat) := fun i => md.filter fun q => q.2 == i
  let C : Nat → Finset (Finset (Fin (6*t+0))) := fun i =>
    ((L i).map Prod.fst).toFinset.image (blk (6*t+0))
  have memC : ∀ i b, b ∈ C i ↔ ∃ q ∈ md, q.2 = i ∧ blk (6*t+0) q.1 = b := by
    intro i b
    simp only [C, L, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_filter,
      beq_iff_eq]
    constructor
    · rintro ⟨_, ⟨q, ⟨hq, hi⟩, rfl⟩, rfl⟩; exact ⟨q, hq, hi, rfl⟩
    · rintro ⟨q, hq, hi, rfl⟩; exact ⟨q.1, ⟨q, ⟨hq, hi⟩, rfl⟩, rfl⟩
  -- two labelled triples with the same block are the same entry
  have same : ∀ q1 ∈ md, ∀ q2 ∈ md, blk (6*t+0) q1.1 = blk (6*t+0) q2.1 → q1 = q2 := by
    rintro ⟨⟨a, b, c'⟩, i⟩ hq1 ⟨⟨a2, b2, c2⟩, i2⟩ hq2 hb
    by_contra hne
    have htr : ((a, b, c'), i).1 ∈ md.map Prod.fst := List.mem_map.2 ⟨_, hq1, rfl⟩
    obtain ⟨ha, hb', -, gab, -, -⟩ := tri_facts hDes htr
    have hab : a ≠ b := fun e => gab (by rw [e])
    have ma : (⟨a, ha⟩ : Fin (6*t+0)) ∈ blk _ (a2, b2, c2) := by
      rw [← hb]; exact mem_blk.2 (Or.inl rfl)
    have mb : (⟨b, hb'⟩ : Fin (6*t+0)) ∈ blk _ (a2, b2, c2) := by
      rw [← hb]; exact mem_blk.2 (Or.inr (Or.inl rfl))
    have e1 := pair_mem_edgesOf (a := a) (b := b) (c := c') (Or.inl rfl) (Or.inr (Or.inl rfl)) hab
    have e2 := pair_mem_edgesOf (mem_blk.1 ma) (mem_blk.1 mb) hab
    have := count_flatMap_two (fun q : Triangle × Nat => edgesOf q.1) _ hq1 hq2 hne e1 e2
    have hc := hDes (min a b, max a b)
    rw [edges_eq, flatMap_map_fst] at hc
    split_ifs at hc <;> omega
  have hsub : ∀ n < c, C n ⊆ blocks (6*t+0) (md.map Prod.fst) := by
    intro i _ b hb
    obtain ⟨q, hq, -, rfl⟩ := (memC i b).1 hb
    exact Finset.mem_image.2 ⟨q.1, List.mem_toFinset.2 (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
  have hdisj : ∀ n < c, ∀ n' < c, n ≠ n' → Disjoint (C n) (C n') := by
    intro i _ i' _ hii'
    refine Finset.disjoint_left.2 fun b hb hb' => ?_
    obtain ⟨q1, hq1, hi1, rfl⟩ := (memC i b).1 hb
    obtain ⟨q2, hq2, hi2, e⟩ := (memC i' _).1 hb'
    exact hii' (by rw [← hi1, ← hi2, same q2 hq2 q1 hq1 e])
  have hpar : ∀ n < c, ∀ p, ∃! b, b ∈ C n ∧ p ∈ b := by
    intro i hi p
    have hcnt : ((L i).flatMap fun q => vertsOf q.1).count p.val = 1 := by
      have h1 := List.all_eq_true.1 hP i (List.mem_range.2 hi)
      rw [(List.isPerm_iff.1 h1).count_eq,
        List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 p.isLt)]
    have hmem : p.val ∈ (L i).flatMap fun q => vertsOf q.1 := List.count_pos_iff.1 (by omega)
    obtain ⟨q, hq, hpq⟩ := List.mem_flatMap.1 hmem
    have hqL := List.mem_filter.1 hq
    have hpb : p ∈ blk (6*t+0) q.1 := by
      rw [mem_blk]; simpa [vertsOf] using hpq
    refine ⟨blk _ q.1, ⟨(memC i _).2 ⟨q, hqL.1, beq_iff_eq.1 hqL.2, rfl⟩, hpb⟩, ?_⟩
    rintro b ⟨hb, hpb'⟩
    obtain ⟨q', hq', hi', rfl⟩ := (memC i b).1 hb
    by_contra hne
    have hqq : q' ≠ q := fun e => hne (by rw [e])
    have hq'L : q' ∈ L i := List.mem_filter.2 ⟨hq', beq_iff_eq.2 hi'⟩
    have hp' : p.val ∈ vertsOf q'.1 := by
      have := mem_blk.1 hpb'; simp [vertsOf]; tauto
    have := count_flatMap_two (fun q : Triangle × Nat => vertsOf q.1) _ hq'L hq hqq hp' hpq
    omega
  obtain ⟨B', hB'⟩ := Designs.lemmaR (fun x : Fin (6*t+0) => groupG 6 t x.val)
    (blocks (6*t+0) (md.map Prod.fst)) hTD c C hsub hdisj hpar h hh hle
  -- relabel `(Fin (6t) × Fin 2) ⊕ Fin h` as `Fin (12t+h)`
  let f : Designs.RPt (Fin (6*t+0)) 2 h → Fin (12 * t + h) := Sum.elim
    (fun z => ⟨2 * z.1.val + z.2.val, by have := z.1.isLt; have := z.2.isLt; omega⟩)
    (fun j => ⟨12 * t + j.val, by omega⟩)
  have hf : Function.Injective f := by
    rintro (⟨x, a⟩ | j) (⟨y, b⟩ | j') e <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at e
    · have := a.isLt; have := b.isLt
      rw [Fin.ext (by omega : x.val = y.val), Fin.ext (by omega : a.val = b.val)]
    · have := x.isLt; have := a.isLt; omega
    · have := y.isLt; have := b.isLt; omega
    · rw [Fin.ext (by omega : j.val = j'.val)]
  refine hB'.transfer f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩) ?_
  · simp; ring
  · rintro (⟨x, a⟩ | j) (⟨y, b⟩ | j') <;>
      simp only [f, Designs.rGroup, Designs.grp12, groupG, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, iff_false, Option.some.injEq]
    · have := x.isLt; have := y.isLt; have := a.isLt; have := b.isLt; omega
    · have := x.isLt; have := a.isLt; omega
    · have := y.isLt; have := b.isLt; omega
    · simp only [iff_true]; omega

end Tuza32
