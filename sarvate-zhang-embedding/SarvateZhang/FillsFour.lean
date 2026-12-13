module

public import SarvateZhang.GlueAlloc
public import SarvateZhang.GlueLocal
import all SarvateZhang.GlueLocal
import all SarvateZhang.G6

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-!
# Local fills for s ≡ 4 (mod 6)

* `starFill`: the index-1 local fill whose quota is the canonical star shape
  (`Shape.star`: K₁,₃ on positions 0..3 with centre 0, then a perfect matching from 4),
  for every s ≡ 4 (mod 6), s ≥ 10, n + s ≡ 1, 3 (mod 6), n ≥ s + 1.
  The proof builds a prefill using `prefillLocalFactor_three` (including `s=10` via
  `twoFourGDD_three`), embeds it by Bryant–Horsley, and deletes its blocks.
* `oddStarFill`: the same quota at every odd index, from `starFill` plus copies of an empty
  index-2 layer. The empty layer (`EmptyLayer`) is taken here as a hypothesis.
-/

namespace SarvateZhang

open scoped Classical

/-- The one-hole GDD of type `2^t 4^1` for every t ≥ 3 divisible by 3. -/
theorem twoFourGDD_ge_three {t : ℕ} (ht : 3 ≤ t) (hd : 3 ∣ t) :
    ∃ B, IsTwoFourGDD (t := t) B := by
  rcases Nat.lt_or_ge t 6 with h | h
  · obtain rfl : t = 3 := by omega
    exact ⟨_, twoFourGDD_three⟩
  · exact twoFourGDD_exists h hd

/-- `prefillLocalFactor` from t = 3 on. -/
theorem prefillLocalFactor_three {t : ℕ} {V : Type*} [DecidableEq V] (ht : 3 ≤ t) (hd : 3 ∣ t)
    (e : ((Fin t × Fin 2) ⊕ Fin 4) ≃ V) :
    ∃ D : Blocks V, IsTripleSystem D ∧ ∀ x y, x ≠ y →
      pairMultiplicity D x y = if LocalFactorEdge (e.symm x) (e.symm y) then 0 else 1 := by
  obtain ⟨B,hB⟩ := twoFourGDD_ge_three ht hd
  let L : Blocks (LocalPoints t) := {leafTriangle}
  have hL : IsTripleSystem L := by
    apply isTripleSystem_iff_mem.mpr
    intro b hb
    have he : b = leafTriangle := Multiset.mem_singleton.mp hb
    subst b
    rw [leafTriangle, Finset.card_map]
    decide +kernel
  refine ⟨(B+L).map (Finset.map e.toEmbedding), (isTripleSystem_map _ _).2 (hB.1.add hL), ?_⟩
  intro x y hxy
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  have hn : x ≠ y := fun h => hxy (congrArg e h)
  change pairMultiplicity ((B+L).map (Finset.map e.toEmbedding)) (e.toEmbedding x) (e.toEmbedding y) = _
  rw [pairMultiplicity_map, e.symm_apply_apply, e.symm_apply_apply, pairMultiplicity_add, hB.2 _ _ hn]
  have hleft (p : Fin t × Fin 2) : (Sum.inl p : LocalPoints t) ∉ leafTriangle := by
    simp [leafTriangle]
  rcases x with p | p <;> rcases y with q | q
  · have hne : p ≠ q := fun h => hn (congrArg Sum.inl h)
    simp [L, pairMultiplicity, hleft, LocalFactorEdge, hne]
  · simp [L, pairMultiplicity, hleft, LocalFactorEdge]
  · simp [L, pairMultiplicity, hleft, LocalFactorEdge]
  · have hne : p ≠ q := fun h => hn (congrArg Sum.inr h)
    simp only [L, pairMultiplicity, Multiset.filter_singleton, leaf_mem, LocalFactorEdge, zero_add]
    by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [hp, hq]
    · exact hne (hp.trans hq.symm)
    · exact Ne.symm hq

/-- `fillLocalFactor` from t = 3 on (s = 2t + 4 ≥ 10). -/
theorem fillLocalFactor_three {n t s : ℕ} (ht : 3 ≤ t) (hd : 3 ∣ t)
    (hv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3) (hsize : 2*s+1 ≤ n+s)
    (e : ((Fin t × Fin 2) ⊕ Fin 4) ≃ Fin s) :
    ∃ A, IsLocalFill (n := n) 1
      (fun x y => if LocalFactorEdge (e.symm x) (e.symm y) then 1 else 0) A := by
  obtain ⟨D, hD, hp⟩ := prefillLocalFactor_three ht hd e
  exact fillFromPrefill hv hsize _ hD hp

/-- The edges of the canonical star shape on positions. -/
def StarEdge (x y : ℕ) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3)) ∨ (y = 0 ∧ (x = 1 ∨ x = 2 ∨ x = 3)) ∨
    (4 ≤ x ∧ 4 ≤ y ∧ x ≠ y ∧ x / 2 = y / 2)

theorem star_mult (x y : ℕ) : Shape.star.mult x y = if StarEdge x y then 1 else 0 := by
  -- Reduce the shape and its decidability instances together before splitting the edge tests.
  change ([(0, 1), (0, 2), (0, 3)] : List (ℕ × ℕ)).countP
      (fun e => decide ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))) +
      (if 4 ≤ x ∧ 4 ≤ y ∧ x ≠ y ∧ x / 2 = y / 2 then 1 else 0) = _
  by_cases h : StarEdge x y <;>
    simp only [h, ite_true, ite_false, List.countP_cons, List.countP_nil, decide_eq_true_eq] <;>
    unfold StarEdge at h <;>
    repeat' first | omega | split

/-- Star positions: the four-point group on 0..3, matching edge i on 4+2i, 5+2i. -/
def starLabel (t : ℕ) : ((Fin t × Fin 2) ⊕ Fin 4) ≃ Fin (4 + t * 2) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin 4))).trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv)

theorem starLabel_inl {t : ℕ} (p : Fin t × Fin 2) :
    (starLabel t (.inl p)).val = 4 + (p.2.val + 2 * p.1.val) := rfl

theorem starLabel_inr {t : ℕ} (j : Fin 4) : (starLabel t (.inr j)).val = j.val := rfl

theorem localFactorEdge_iff {t : ℕ} (a b : (Fin t × Fin 2) ⊕ Fin 4) :
    LocalFactorEdge a b ↔ StarEdge (starLabel t a).val (starLabel t b).val := by
  have hz : ∀ r : Fin 4, r = 0 ↔ r.val = 0 := fun r => Fin.ext_iff
  unfold StarEdge
  rcases a with p | p <;> rcases b with q | q
  · rw [starLabel_inl, starLabel_inl]
    show p.1 = q.1 ∧ p ≠ q ↔ _
    have := p.2.isLt
    have := q.2.isLt
    simp only [ne_eq, Prod.ext_iff, Fin.ext_iff]
    constructor <;> intro h <;> omega
  · rw [starLabel_inl, starLabel_inr]
    have := q.isLt
    exact ⟨fun h => (h : False).elim, fun h => by omega⟩
  · rw [starLabel_inr, starLabel_inl]
    have := p.isLt
    exact ⟨fun h => (h : False).elim, fun h => by omega⟩
  · rw [starLabel_inr, starLabel_inr]
    show (p = 0 ∨ q = 0) ∧ p ≠ q ↔ _
    have := p.isLt
    have := q.isLt
    rw [hz p, hz q, ne_eq, Fin.ext_iff]
    constructor <;> intro h <;> omega

/-- Index one: the local fill whose quota is the canonical star shape, s ≡ 4 (mod 6),
s ≥ 10. -/
theorem starFill {n s : ℕ} (hs : s % 6 = 4) (hs10 : 10 ≤ s)
    (hv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3) (hn : s+1 ≤ n) :
    ∃ B : Blocks (Fin n ⊕ Fin s),
      IsLocalFill 1 (fun x y : Fin s => Shape.star.mult x.val y.val) B := by
  obtain ⟨t, rfl⟩ : ∃ t, s = 4 + t * 2 := ⟨(s-4)/2, by omega⟩
  obtain ⟨A, hA⟩ := fillLocalFactor_three (n := n) (by omega : 3 ≤ t) (by omega : 3 ∣ t) hv
    (by omega) (starLabel t)
  refine ⟨A, hA.1, fun x y hxy => ?_⟩
  rw [hA.2 x y hxy]
  cases x with
  | inl a => cases y <;> rfl
  | inr a =>
    cases y with
    | inl b => rfl
    | inr b =>
      change (if LocalFactorEdge ((starLabel t).symm a) ((starLabel t).symm b) then 1 else 0) =
        Shape.star.mult a.val b.val
      obtain ⟨a, rfl⟩ := (starLabel t).surjective a
      obtain ⟨b, rfl⟩ := (starLabel t).surjective b
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, star_mult]
      by_cases h : LocalFactorEdge a b
      · rw [if_pos h, if_pos ((localFactorEdge_iff a b).1 h)]
      · rw [if_neg h, if_neg (fun h' => h ((localFactorEdge_iff a b).2 h'))]

/-- Any odd index: the star fill plus (lam-1)/2 empty index-2 layers. -/
theorem oddStarFill {n s lam : ℕ} (hs : s % 6 = 4) (hs10 : 10 ≤ s)
    (hv : (n+s) % 6 = 1 ∨ (n+s) % 6 = 3) (hn : s+1 ≤ n) (hlam : lam % 2 = 1)
    (hE : ∃ E : Blocks (Fin n ⊕ Fin s), IsLocalFill 2 (fun _ _ => 0) E) :
    ∃ B : Blocks (Fin n ⊕ Fin s),
      IsLocalFill lam (fun x y : Fin s => Shape.star.mult x.val y.val) B := by
  obtain ⟨A, hA⟩ := starFill hs hs10 hv hn
  obtain ⟨E, hE⟩ := hE
  exact ⟨A + (lam/2) • E, hA.add (hE.nsmul (lam/2)) (by omega) (fun x y => by simp)⟩

#print axioms twoFourGDD_ge_three
#print axioms prefillLocalFactor_three
#print axioms fillLocalFactor_three
#print axioms star_mult
#print axioms localFactorEdge_iff
#print axioms starFill
#print axioms oddStarFill

end SarvateZhang
