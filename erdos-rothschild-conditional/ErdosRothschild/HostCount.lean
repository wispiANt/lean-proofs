module

public import Mathlib
public import ErdosRothschild.Statement
public import ErdosRothschild.Normalisation

@[expose] public section

/-!
# Counting good colourings of the canonical host

Host `ErdosRothschild.host L m`: small part `none` of size `L`, large parts `some i` of sizes `m i`.
Colour `0` is red. A labelling of the actual undirected edges is *good* if every small vertex has a large
part `i` to which all its edges are red. `N L m` counts good labellings (no `Valid` imposed).

* `N_eq`: `N = 2^E · A^L` with `A` the one-star count (`labEquiv`: labellings ≃ cross-edge bits × `L` stars;
  each cross edge is oriented once, from the smaller to the larger part index).
* `A_add_prod`: `A + Π (2^mᵢ − 1) = 2^M` (exact one-star count).
* `N_le_h`: `N ≤ h`; `hStar_le_N`: `h* ≤ N` when `0 ≤ S − P`; `hStar_le_N_mbal`: eventually along
  `Normalisation.mbal`.
* `good_valid`, `N_le_F`: good ⇒ `ErdosRothschild.Valid (r+1)`, so `N ≤ F (r+1) (host L m)`. No claim `F ≤ h`.
-/

namespace ErdosRothschild.HostCount

open SimpleGraph Finset Filter

variable {r : ℕ}

/-- Vertices of the host. -/
abbrev Vx (L : ℕ) (m : Fin r → ℕ) := Σ o : Option (Fin r), Fin (ErdosRothschild.sz L m o)

/-- The large vertices: one star's leaves. -/
abbrev Star (m : Fin r → ℕ) := Σ i : Fin r, Fin (m i)

/-- Cross edges between large parts, oriented once (smaller part index first). -/
abbrev Cross (m : Fin r → ℕ) := {p : Star m × Star m // p.1.1 < p.2.1}

/-- Good: every small vertex sends only red (`0`) edges to some whole large part. -/
def Good {L : ℕ} {m : Fin r → ℕ} (χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2)) : Prop :=
  ∀ x : Vx L m, x.1 = none → ∃ i : Fin r,
    ∀ (y : Vx L m) (_ : y.1 = some i) (hxy : (ErdosRothschild.host L m).Adj x y), χ ⟨s(x, y), hxy⟩ = 0

/-- The number of good labellings (actual edge labels; `Valid` not imposed). -/
noncomputable def N (L : ℕ) (m : Fin r → ℕ) : ℕ :=
  Nat.card {χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2) // Good χ}

/-- One star is good if it is all red on some whole block. -/
def StarGood {m : Fin r → ℕ} (f : Star m → Fin 2) : Prop := ∃ i, ∀ y : Fin (m i), f ⟨i, y⟩ = 0

/-- The one-star count. -/
noncomputable def A (m : Fin r → ℕ) : ℕ := Nat.card {f : Star m → Fin 2 // StarGood f}

/-! ## The decomposition of labellings -/

section Decomp

variable {L : ℕ} {m : Fin r → ℕ}

theorem adj_iff (a b : Vx L m) : (ErdosRothschild.host L m).Adj a b ↔ a.1 ≠ b.1 := Iff.rfl

/-- The oriented value: nonzero only from a small to a large vertex, or from part `i` to part `t > i`. -/
def ori (g : Cross m → Fin 2) (s : Fin L → Star m → Fin 2) (u v : Vx L m) : Fin 2 :=
  match u, v with
  | ⟨none, a⟩, ⟨some t, y⟩ => s a ⟨t, y⟩
  | ⟨some i, x⟩, ⟨some t, y⟩ => if h : i < t then g ⟨(⟨i, x⟩, ⟨t, y⟩), h⟩ else 0
  | ⟨_, _⟩, ⟨_, _⟩ => 0

/-- The labelling with given cross bits and stars (symmetrised orientation). -/
def lab (g : Cross m → Fin 2) (s : Fin L → Star m → Fin 2) : (ErdosRothschild.host L m).EdgeLabeling (Fin 2) :=
  fun e => Sym2.lift ⟨fun u v => ori g s u v + ori g s v u, fun _ _ => add_comm _ _⟩ e.1

theorem lab_mk (g : Cross m → Fin 2) (s : Fin L → Star m → Fin 2) (u v : Vx L m)
    (h : (ErdosRothschild.host L m).Adj u v) : lab g s ⟨s(u, v), h⟩ = ori g s u v + ori g s v u := rfl

/-- Read off cross bits and stars. -/
def toPair (χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2)) :
    (Cross m → Fin 2) × (Fin L → Star m → Fin 2) :=
  (fun p => χ ⟨s((⟨some p.1.1.1, p.1.1.2⟩ : Vx L m), ⟨some p.1.2.1, p.1.2.2⟩),
      fun h => p.2.ne (Option.some.inj h)⟩,
   fun a y => χ ⟨s((⟨none, a⟩ : Vx L m), ⟨some y.1, y.2⟩), fun h => nomatch h⟩)

theorem swap_eq {G : SimpleGraph (Vx L m)} (χ : G.EdgeLabeling (Fin 2)) {u v : Vx L m}
    (h : G.Adj u v) (h' : G.Adj v u) : χ ⟨s(u, v), h⟩ = χ ⟨s(v, u), h'⟩ :=
  congrArg χ (Subtype.ext Sym2.eq_swap)

theorem lab_toPair (χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2)) : lab (toPair χ).1 (toPair χ).2 = χ := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨ou, x⟩ := u
    obtain ⟨ov, y⟩ := v
    have hne : ou ≠ ov := he
    change ori (toPair χ).1 (toPair χ).2 ⟨ou, x⟩ ⟨ov, y⟩ + ori (toPair χ).1 (toPair χ).2 ⟨ov, y⟩ ⟨ou, x⟩ = _
    cases ou with
    | none =>
      cases ov with
      | none => exact absurd rfl hne
      | some t => exact add_zero _
    | some i =>
      cases ov with
      | none => exact (zero_add _).trans (swap_eq χ _ _)
      | some t =>
        rcases lt_trichotomy i t with hit | rfl | hti
        · simp only [ori, dif_pos hit, dif_neg (not_lt.2 hit.le), add_zero]; rfl
        · exact absurd rfl hne
        · simp only [ori, dif_pos hti, dif_neg (not_lt.2 hti.le), zero_add]
          exact swap_eq χ _ _

theorem toPair_lab (g : Cross m → Fin 2) (s : Fin L → Star m → Fin 2) : toPair (lab g s) = (g, s) := by
  refine Prod.ext ?_ ?_
  · funext ⟨⟨⟨i, x⟩, ⟨t, y⟩⟩, hit⟩
    change ori g s ⟨some i, x⟩ ⟨some t, y⟩ + ori g s ⟨some t, y⟩ ⟨some i, x⟩ = g ⟨(⟨i, x⟩, ⟨t, y⟩), hit⟩
    simp only [ori, dif_pos hit, dif_neg (not_lt.2 (le_of_lt hit)), add_zero]
  · funext a ⟨t, y⟩
    change ori g s ⟨none, a⟩ ⟨some t, y⟩ + ori g s ⟨some t, y⟩ ⟨none, a⟩ = s a ⟨t, y⟩
    exact add_zero _

/-- **Labellings ≃ cross-edge bits × `L` stars.** -/
def labEquiv : (ErdosRothschild.host L m).EdgeLabeling (Fin 2) ≃ (Cross m → Fin 2) × (Fin L → Star m → Fin 2) where
  toFun := toPair
  invFun p := lab p.1 p.2
  left_inv := lab_toPair
  right_inv p := toPair_lab p.1 p.2

theorem good_iff (χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2)) :
    Good χ ↔ ∀ a : Fin L, StarGood ((toPair χ).2 a) := by
  constructor
  · intro H a
    obtain ⟨i, hi⟩ := H ⟨none, a⟩ rfl
    refine ⟨i, fun y => ?_⟩
    have := hi ⟨some i, y⟩ rfl (fun h => nomatch h)
    simpa only [toPair] using this
  · intro H x hx
    obtain ⟨o, a⟩ := x
    cases hx
    obtain ⟨i, hi⟩ := H a
    refine ⟨i, fun y hy hxy => ?_⟩
    obtain ⟨o', z⟩ := y
    cases hy
    have := hi z
    simpa only [toPair] using this

/-- Good labellings ≃ cross bits × `L` good stars. -/
def goodEquiv : {χ : (ErdosRothschild.host L m).EdgeLabeling (Fin 2) // Good χ} ≃
    (Cross m → Fin 2) × (Fin L → {f : Star m → Fin 2 // StarGood f}) :=
  (labEquiv.subtypeEquiv (q := fun p => ∀ a, StarGood (p.2 a)) fun χ => good_iff χ).trans
    { toFun := fun p => (p.1.1, fun a => ⟨p.1.2 a, p.2 a⟩)
      invFun := fun q => ⟨(q.1, fun a => (q.2 a).1), fun a => (q.2 a).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Decomp

/-! ## Counting -/

theorem card_cross (m : Fin r → ℕ) : Fintype.card (Cross m) = Normalisation.E m := by
  have h1 : Fintype.card (Cross m) =
      ∑ i, ∑ _x : Fin (m i), ∑ t, ∑ _y : Fin (m t), if i < t then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_sigma]
  rw [h1]
  unfold Normalisation.E
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

/-- **Factorisation.** `N = 2^E · A^L`. -/
theorem N_eq (L : ℕ) (m : Fin r → ℕ) : N L m = 2 ^ Normalisation.E m * A m ^ L := by
  unfold N A
  rw [Nat.card_congr goodEquiv, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Cross m),
    card_cross]
  simp

end ErdosRothschild.HostCount
