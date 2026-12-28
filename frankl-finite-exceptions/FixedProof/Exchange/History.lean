module

public import FixedProof.Exchange.Model
public import Mathlib.Algebra.Group.Action.Opposite

@[expose] public section

/-! The downward history fixes the deleted inside positions and the filled
outside positions. The two remaining pools can still be permuted freely. -/

open Finset
open scoped BigOperators Classical
open MulOpposite

namespace Exchange

abbrev PositionGroup (m N : ℕ) := (Orders m N)ᵐᵒᵖ

noncomputable instance positionGroupFintype (m N : ℕ) : Fintype (PositionGroup m N) :=
  Fintype.ofEquiv (Orders m N) MulOpposite.opEquiv

/-- The subgroup fixing all positions outside the two unrevealed pools. -/
def fixing {m N : ℕ} (P : Finset (Fin m)) (Q : Finset (Fin N)) :
    Subgroup (PositionGroup m N) where
  carrier := {g | (∀ x ∉ P, g.unop.1 x = x) ∧ (∀ y ∉ Q, g.unop.2 y = y)}
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨fun x hx => by
      change h.unop.1 (g.unop.1 x) = x
      rw [hg.1 x hx, hh.1 x hx],
      fun y hy => by
        change h.unop.2 (g.unop.2 y) = y
        rw [hg.2 y hy, hh.2 y hy]⟩
  inv_mem' := by
    intro g hg
    exact ⟨fun x hx => g.unop.1.injective (by
      change g.unop.1 (g.unop.1.symm x) = g.unop.1 x
      rw [g.unop.1.apply_symm_apply, hg.1 x hx]),
      fun y hy => g.unop.2.injective (by
        change g.unop.2 (g.unop.2.symm y) = g.unop.2 y
        rw [g.unop.2.apply_symm_apply, hg.2 y hy])⟩

theorem fixing_mono {m N : ℕ} {P P' : Finset (Fin m)} {Q Q' : Finset (Fin N)}
    (hP : P ⊆ P') (hQ : Q ⊆ Q') : fixing P Q ≤ fixing P' Q' :=
  fun _ hg => ⟨fun x hx => hg.1 x fun h => hx (hP h), fun y hy => hg.2 y fun h => hy (hQ h)⟩

private theorem perm_mem_iff {α : Type*} [DecidableEq α] {P : Finset α}
    {s : Equiv.Perm α} (h : ∀ x ∉ P, s x = x) (x : α) :
    s x ∈ P ↔ x ∈ P := by
  by_cases hx : x ∈ P
  · simp only [hx, iff_true]
    by_contra hn
    have e : s x = x := s.injective (h (s x) hn)
    exact hn (e.symm ▸ hx)
  · simp [h x hx, hx]

def insidePool (m : ℕ) (K j : ℤ) : Finset (Fin m) :=
  univ.filter fun x => (x.val : ℤ) < K + j

def outsidePool (N : ℕ) (E j : ℤ) : Finset (Fin N) :=
  univ.filter fun y => E - j ≤ (y.val : ℤ)

def history {m N : ℕ} (L : ℕ) (K E : ℤ) (i : ℕ) : Subgroup (PositionGroup m N) :=
  fixing (insidePool m K ((L : ℤ) - i)) (outsidePool N E ((L : ℤ) - i))

theorem history_anti {m N : ℕ} (L : ℕ) (K E : ℤ) (i : ℕ) :
    history (m := m) (N := N) L K E (i + 1) ≤ history L K E i := by
  apply fixing_mono
  · intro x
    simp only [insidePool, mem_filter, mem_univ, true_and]
    omega
  · intro y
    simp only [outsidePool, mem_filter, mem_univ, true_and]
    omega

private theorem image_perm_of_mem_iff {α : Type*} [DecidableEq α] (P : Finset α)
    (s : Equiv.Perm α) (h : ∀ x, s x ∈ P ↔ x ∈ P) : P.image s = P := by
  ext x
  rw [mem_image]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ (h y).2 hy,
    fun hx => ⟨s.symm x, (h (s.symm x)).1 (by simpa using hx), s.apply_symm_apply x⟩⟩

/-- Both the original row and any fixed relabelling of it are determined by
the history at the current rank. The relabelling acts on labels on the left. -/
theorem history_sees {m N : ℕ} (L : ℕ) (K E : ℤ) (i : ℕ)
    {s : PositionGroup m N} (hs : s ∈ history L K E i) (u w : Orders m N) :
    inside K ((L : ℤ) - i) (u * (s • w)) = inside K ((L : ℤ) - i) (u * w) ∧
    outside E ((L : ℤ) - i) (u * (s • w)) = outside E ((L : ℤ) - i) (u * w) := by
  let j : ℤ := (L : ℤ) - i
  have hi : (insidePool m K j).image s.unop.1 = insidePool m K j :=
    image_perm_of_mem_iff _ _ (perm_mem_iff hs.1)
  have ho : (insidePool N E (-j)).image s.unop.2 = insidePool N E (-j) := by
    apply image_perm_of_mem_iff
    intro y
    have h := perm_mem_iff hs.2 y
    simp only [insidePool, mem_filter, mem_univ, true_and]
    simp only [outsidePool, mem_filter, mem_univ, true_and] at h
    omega
  constructor
  · change (insidePool m K j).image ((↑(u.1 * w.1) : Fin m → Fin m) ∘ s.unop.1) = _
    rw [← image_image, hi]
    rfl
  · change (insidePool N E (-j)).image ((↑(u.2 * w.2) : Fin N → Fin N) ∘ s.unop.2) = _
    rw [← image_image, ho]
    simp [outside, orderPrefix, insidePool, j, sub_eq_add_neg]

theorem both_cutoffs_stop {m N r L : ℕ} {K E : ℤ} {h : ℝ} {f : Test m N}
    (geom : Geometry r m N L K E h) (u : Orders m N) (nest : Nested ((r - 1) * L) L f) :
    Last.Sc.Stop (history (m := m) (N := N) L K E)
      (fun w => ((L : ℤ) - cutoff ((r - 1) * L) L K E f (u * w)).toNat) :=
  cutoff_stopping (history (m := m) (N := N) L K E) (fun w => u * w) nest
    (fun _ hj hl => geom.valid (by omega) hl) (fun i _ hs w => history_sees L K E i hs u w)

set_option maxHeartbeats 500000 in
/-- Under the uniform history subgroup, a chosen pair of positions is
uniform on the product of the two unrevealed pools. -/
theorem uniform_pools {m N : ℕ} {P : Finset (Fin m)} {Q : Finset (Fin N)}
    {a : Fin m} {b : Fin N} (ha : a ∈ P) (hb : b ∈ Q) (f : Fin m → Fin N → ℝ) :
    (𝔼 s : fixing P Q, f (s.val.unop.1 a) (s.val.unop.2 b)) =
      𝔼 x ∈ P, 𝔼 y ∈ Q, f x y := by
  let avg := fun x y => 𝔼 s : fixing P Q, f (s.val.unop.1 x) (s.val.unop.2 y)
  have same (x : Fin m) (hx : x ∈ P) (y : Fin N) (hy : y ∈ Q) : avg a b = avg x y := by
    let t : fixing P Q :=
      ⟨op (Equiv.swap a x, Equiv.swap b y),
        ⟨fun v hv => Equiv.swap_apply_of_ne_of_ne (fun e => hv (e.symm ▸ ha)) (fun e => hv (e.symm ▸ hx)),
         fun v hv => Equiv.swap_apply_of_ne_of_ne (fun e => hv (e.symm ▸ hb)) (fun e => hv (e.symm ▸ hy))⟩⟩
    symm
    apply Fintype.expect_equiv (Equiv.mulLeft t)
    intro s
    change f (s.val.unop.1 x) (s.val.unop.2 y) =
      f (s.val.unop.1 (Equiv.swap a x a)) (s.val.unop.2 (Equiv.swap b y b))
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  have invariant (s : fixing P Q) :
      (𝔼 x ∈ P, 𝔼 y ∈ Q, f (s.val.unop.1 x) (s.val.unop.2 y)) =
        𝔼 x ∈ P, 𝔼 y ∈ Q, f x y := by
    have p : P.image s.val.unop.1 = P := image_perm_of_mem_iff _ _ (perm_mem_iff s.property.1)
    have q : Q.image s.val.unop.2 = Q := image_perm_of_mem_iff _ _ (perm_mem_iff s.property.2)
    have inner (x : Fin m) :
        (𝔼 y ∈ Q, f x (s.val.unop.2 y)) = 𝔼 y ∈ Q, f x y :=
      (expect_image s.val.unop.2.injective.injOn).symm.trans
        (congrArg (fun R => 𝔼 y ∈ R, f x y) q)
    calc
      _ = 𝔼 x ∈ P, 𝔼 y ∈ Q, f (s.val.unop.1 x) y :=
        expect_congr rfl fun x _ => inner (s.val.unop.1 x)
      _ = _ := (expect_image s.val.unop.1.injective.injOn).symm.trans
        (congrArg (fun R => 𝔼 x ∈ R, 𝔼 y ∈ Q, f x y) p)
  change avg a b = _
  calc
    _ = 𝔼 x ∈ P, 𝔼 y ∈ Q, avg a b := by
      rw [expect_const ⟨b, hb⟩ _, expect_const ⟨a, ha⟩ _]
    _ = 𝔼 x ∈ P, 𝔼 y ∈ Q, avg x y :=
      expect_congr rfl fun x hx => expect_congr rfl fun y hy => same x hx y hy
    _ = 𝔼 s : fixing P Q, 𝔼 x ∈ P, 𝔼 y ∈ Q, f (s.val.unop.1 x) (s.val.unop.2 y) := by
      unfold avg
      simp_rw [show ∀ x : Fin m, (𝔼 y ∈ Q, 𝔼 s : fixing P Q, f (s.val.unop.1 x) (s.val.unop.2 y)) =
        𝔼 s : fixing P Q, 𝔼 y ∈ Q, f (s.val.unop.1 x) (s.val.unop.2 y) from fun _ => expect_comm _ _ _]
      exact expect_comm _ _ _
    _ = _ := (expect_congr rfl fun s _ => invariant s).trans (Fintype.expect_const _)

set_option maxHeartbeats 500000 in
/-- Conditional moments in the downward history equal the raw exchange
moments of the current row. -/
theorem history_moment {m N : ℕ} (L : ℕ) (K E : ℤ) (i p : ℕ) (w : Orders m N)
    (F : Finset (Fin m) → Finset (Fin N) → ℝ)
    (a : Fin m) (b : Fin N)
    (ha : (a.val : ℤ) = K + ((L : ℤ) - i) - 1)
    (hb : (b.val : ℤ) = E - ((L : ℤ) - i)) :
    let j : ℤ := (L : ℤ) - i
    let value := fun v : Orders m N => F (inside K j v) (outside E j v)
    let next := fun v : Orders m N => F (inside K (j - 1) v) (outside E (j - 1) v)
    Last.Sc.ce (history (m := m) (N := N) L K E i)
      (fun v => (next v - value v) ^ p) w =
      𝔼 x ∈ inside K j w, 𝔼 y ∈ (outside E j w)ᶜ,
        (F ((inside K j w).erase x) (insert y (outside E j w)) - value w) ^ p := by
  let j : ℤ := (L : ℤ) - i
  let P := insidePool m K j
  let Q := outsidePool N E j
  let X := inside K j w
  let Y := outside E j w
  let g := fun x y => (F (X.erase (w.1 x)) (insert (w.2 y) Y) - F X Y) ^ p
  have hP : a ∈ P := by
    change a ∈ insidePool m K j
    simp only [insidePool, mem_filter, mem_univ, true_and]
    omega
  have hQ : b ∈ Q := by
    change b ∈ outsidePool N E j
    simp only [outsidePool, mem_filter, mem_univ, true_and, hb]
    rfl
  have eqs (v : Orders m N) :
      inside K (j - 1) v = (inside K j v).erase (v.1 a) ∧
      outside E (j - 1) v = insert (v.2 b) (outside E j v) := by
    have hins : inside K j v = insert (v.1 a) (inside K (j - 1) v) := by
      unfold inside
      rw [show K + j = (a.val : ℤ) + 1 by omega,
        show K + (j - 1) = (a.val : ℤ) by omega, orderPrefix_insert]
    have hout : outside E (j - 1) v = insert (v.2 b) (outside E j v) := by
      unfold outside
      rw [show E - (j - 1) = (b.val : ℤ) + 1 by omega,
        show E - j = (b.val : ℤ) by omega, orderPrefix_insert]
    have ni : v.1 a ∉ inside K (j - 1) v := by
      unfold inside
      rw [show K + (j - 1) = (a.val : ℤ) by omega]
      exact orderPrefix_notMem _ _
    exact ⟨by rw [hins, erase_insert ni], hout⟩
  have pImg : P.image w.1 = X := rfl
  have qImg : Q.image w.2 = Yᶜ := by
    ext y
    simp only [Q, Y, outsidePool, outside, orderPrefix, mem_image, mem_filter, mem_univ,
      true_and, mem_compl]
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      have e := w.2.injective he
      omega
    · intro hn
      refine ⟨w.2.symm y, ?_, w.2.apply_symm_apply y⟩
      apply le_of_not_gt
      intro h
      exact hn ⟨w.2.symm y, h, w.2.apply_symm_apply y⟩
  change (𝔼 s : fixing P Q, _) = 𝔼 x ∈ X, 𝔼 y ∈ Yᶜ, _
  calc
    _ = 𝔼 s : fixing P Q, g (s.val.unop.1 a) (s.val.unop.2 b) := by
      apply expect_congr rfl
      intro s _
      have held := history_sees L K E i s.property (1 : Orders m N) w
      simp only [one_mul] at held
      let v : Orders m N := (s : PositionGroup m N) • w
      have step := eqs v
      change inside K j v = X ∧ outside E j v = Y at held
      change (F (inside K (j - 1) v) (outside E (j - 1) v) -
        F (inside K j v) (outside E j v)) ^ p = _
      rw [step.1, step.2, held.1, held.2]
      rfl
    _ = 𝔼 x ∈ P, 𝔼 y ∈ Q, g x y := uniform_pools hP hQ g
    _ = _ := by
      rw [← pImg, ← qImg, expect_image w.1.injective.injOn]
      apply expect_congr rfl
      intro x _
      exact (expect_image (t := Q) (m := w.2)
        (f := fun y => (F (X.erase (w.1 x)) (insert y Y) - F X Y) ^ p)
        w.2.injective.injOn).symm

end Exchange
