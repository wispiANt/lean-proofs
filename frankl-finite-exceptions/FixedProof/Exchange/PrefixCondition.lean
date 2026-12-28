module

public import FixedProof.Exchange.History
public import FixedProof.Exchange.InsidePartner
public import FixedProof.Exchange.PrefixGeometry

@[expose] public section

/-! Conditional expectation for the two increasing ordered prefixes. -/

open Finset
open scoped BigOperators Classical
open MulOpposite
open Last.Sc

namespace Exchange
variable {m N : ℕ}

def prefixH (m N : ℕ) (a b : ℤ) : Subgroup (PositionGroup m N) :=
  fixing (orderPrefix (1 : Equiv.Perm (Fin m)) a)ᶜ (orderPrefix (1 : Equiv.Perm (Fin N)) b)ᶜ

theorem orderPrefix_mono {M : ℕ} (w : Equiv.Perm (Fin M)) {a b : ℤ} (h : a ≤ b) :
    orderPrefix w a ⊆ orderPrefix w b := by
  apply image_mono
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.trans_le h

theorem prefixH_anti {a a' b b' : ℤ} (ha : a ≤ a') (hb : b ≤ b') :
    prefixH m N a' b' ≤ prefixH m N a b :=
  fixing_mono (compl_subset_compl.2 (orderPrefix_mono _ ha))
    (compl_subset_compl.2 (orderPrefix_mono _ hb))

theorem orderPrefix_image {M : ℕ} (w : Equiv.Perm (Fin M)) (a : ℤ) :
    orderPrefix w a = (orderPrefix (1 : Equiv.Perm (Fin M)) a).image w := by
  simp [orderPrefix]

theorem prefixH_holds {a b : ℤ} {s : PositionGroup m N} (hs : s ∈ prefixH m N a b)
    (w : Orders m N) :
    orderPrefix (s • w).1 a = orderPrefix w.1 a ∧
      orderPrefix (s • w).2 b = orderPrefix w.2 b := by
  have holds {M : ℕ} (q : Equiv.Perm (Fin M)) (c : ℤ)
      (hh : ∀ x ∉ (orderPrefix (1 : Equiv.Perm (Fin M)) c)ᶜ, q x = x) :
      (orderPrefix (1 : Equiv.Perm (Fin M)) c).image q =
        orderPrefix (1 : Equiv.Perm (Fin M)) c :=
    image_congr (fun x hx => hh x (by simpa using hx)) |>.trans image_id
  have h₁ := holds s.unop.1 a hs.1
  have h₂ := holds s.unop.2 b hs.2
  constructor
  · rw [orderPrefix_image (s • w).1, orderPrefix_image w.1]
    change (orderPrefix (1 : Equiv.Perm (Fin m)) a).image (⇑w.1 ∘ s.unop.1) = _
    rw [← image_image, h₁]
  · rw [orderPrefix_image (s • w).2, orderPrefix_image w.2]
    change (orderPrefix (1 : Equiv.Perm (Fin N)) b).image (⇑w.2 ∘ s.unop.2) = _
    rw [← image_image, h₂]

theorem prefix_meas (a b : ℤ) (F : Finset (Fin m) → Finset (Fin N) → ℝ) :
    Meas (prefixH m N a b) (fun w : Orders m N => F (orderPrefix w.1 a) (orderPrefix w.2 b)) := by
  intro s hs w
  obtain ⟨h₁, h₂⟩ := prefixH_holds hs w
  dsimp only
  rw [h₁, h₂]

theorem image_prefix_compl {M : ℕ} (w : Equiv.Perm (Fin M)) (a : ℤ) :
    ((orderPrefix (1 : Equiv.Perm (Fin M)) a)ᶜ).image w = (orderPrefix w a)ᶜ := by
  rw [orderPrefix_image w]
  ext x
  simp only [mem_image, mem_compl]
  constructor
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact hy (w.injective he ▸ hz)
  · intro hx
    refine ⟨w.symm x, ?_, w.apply_symm_apply x⟩
    exact fun hy => hx ⟨_, hy, w.apply_symm_apply x⟩

/-- Average the next inside label under the rectangular prefix history. -/
theorem prefix_next_inside (a b : ℤ) (w : Orders m N) (i : Fin m) (j : Fin N)
    (hi : (i.val : ℤ) = a) (hj : j ∉ orderPrefix (1 : Equiv.Perm (Fin N)) b)
    (F : Finset (Fin m) → Finset (Fin N) → ℝ) :
    ce (prefixH m N a b) (fun v => F (orderPrefix v.1 (a + 1)) (orderPrefix v.2 b)) w =
      𝔼 x ∈ (orderPrefix w.1 a)ᶜ, F (insert x (orderPrefix w.1 a)) (orderPrefix w.2 b) := by
  let P := (orderPrefix (1 : Equiv.Perm (Fin m)) a)ᶜ
  let Q := (orderPrefix (1 : Equiv.Perm (Fin N)) b)ᶜ
  have ip : i ∈ P := mem_compl.2 (by rw [← hi]; exact orderPrefix_notMem _ _)
  have jq : j ∈ Q := mem_compl.2 hj
  let g := fun x (_ : Fin N) => F (insert (w.1 x) (orderPrefix w.1 a)) (orderPrefix w.2 b)
  calc
    _ = 𝔼 s : fixing P Q, g (s.val.unop.1 i) (s.val.unop.2 j) := by
      apply expect_congr rfl
      intro s _
      let v := (s : PositionGroup m N) • w
      have h := prefixH_holds s.property w
      have e : orderPrefix v.1 (a + 1) = insert (v.1 i) (orderPrefix v.1 a) := by
        rw [← hi, orderPrefix_insert]
      change F (orderPrefix v.1 (a + 1)) (orderPrefix v.2 b) = _
      rw [e, h.1, h.2]
      rfl
    _ = 𝔼 x ∈ P, 𝔼 y ∈ Q, g x y := uniform_pools ip jq g
    _ = _ := by
      have hn : Q.Nonempty := ⟨j, jq⟩
      simp only [g, expect_const hn]
      rw [← image_prefix_compl, expect_image w.1.injective.injOn]

/-- Average the next outside label under the rectangular prefix history. -/
theorem prefix_next_outside (a b : ℤ) (w : Orders m N) (i : Fin m) (j : Fin N)
    (hi : i ∉ orderPrefix (1 : Equiv.Perm (Fin m)) a) (hj : (j.val : ℤ) = b)
    (F : Finset (Fin m) → Finset (Fin N) → ℝ) :
    ce (prefixH m N a b) (fun v => F (orderPrefix v.1 a) (orderPrefix v.2 (b + 1))) w =
      𝔼 y ∈ (orderPrefix w.2 b)ᶜ, F (orderPrefix w.1 a) (insert y (orderPrefix w.2 b)) := by
  let P := (orderPrefix (1 : Equiv.Perm (Fin m)) a)ᶜ
  let Q := (orderPrefix (1 : Equiv.Perm (Fin N)) b)ᶜ
  have ip : i ∈ P := mem_compl.2 hi
  have jq : j ∈ Q := mem_compl.2 (by rw [← hj]; exact orderPrefix_notMem _ _)
  let g := fun (_ : Fin m) y => F (orderPrefix w.1 a) (insert (w.2 y) (orderPrefix w.2 b))
  calc
    _ = 𝔼 s : fixing P Q, g (s.val.unop.1 i) (s.val.unop.2 j) := by
      apply expect_congr rfl
      intro s _
      let v := (s : PositionGroup m N) • w
      have h := prefixH_holds s.property w
      have e : orderPrefix v.2 (b + 1) = insert (v.2 j) (orderPrefix v.2 b) := by
        rw [← hj, orderPrefix_insert]
      change F (orderPrefix v.1 a) (orderPrefix v.2 (b + 1)) = _
      rw [e, h.1, h.2]
      rfl
    _ = 𝔼 x ∈ P, 𝔼 y ∈ Q, g x y := uniform_pools ip jq g
    _ = _ := by
      have hn : P.Nonempty := ⟨i, ip⟩
      simp only [g, expect_const hn]
      rw [← image_prefix_compl, expect_image w.2.injective.injOn]

end Exchange
