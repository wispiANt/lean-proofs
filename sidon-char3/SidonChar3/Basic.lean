module

public import Mathlib
public import SidonChar3.Defs

@[expose] public section


/-!
# Missing differences of a maximum Sidon set in characteristic 3

For a finite abelian group `G` of odd order `n²` and a Sidon set `S` of size `n`, the set of
non-differences `T = G ∖ D` (where `D = {a - b : a ≠ b ∈ S}`) is a subgroup as soon as every
midpoint count `#{s ∈ S : 2s - x ∈ S}` (for `x ∉ S`) is even.
In an `𝔽₃`-vector space the midpoint counts are even (`s ↦ 2s - x` is a fixed-point-free
involution on them), which gives the characteristic-3 theorem `missing_add_subgroup`.
-/

namespace SidonChar3.Proof

open SidonChar3

open Finset Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The nonzero differences `D = {a - b : a, b ∈ S, a ≠ b}`. -/
def diffs (S : Finset G) : Finset G := S.offDiag.image (fun p => p.1 - p.2)

lemma mem_diffs {S : Finset G} {v : G} :
    v ∈ diffs S ↔ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a - b = v := by
  constructor
  · rintro h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 h
    rw [mem_offDiag] at hab
    exact ⟨a, hab.1, b, hab.2.1, hab.2.2, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    exact mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩, rfl⟩

lemma zero_notMem_diffs (S : Finset G) : (0 : G) ∉ diffs S := by
  rw [mem_diffs]
  rintro ⟨a, _, b, _, hab, h⟩
  exact hab (sub_eq_zero.1 h)

lemma neg_mem_diffs {S : Finset G} {v : G} (h : v ∈ diffs S) : -v ∈ diffs S := by
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_diffs.1 h
  exact mem_diffs.2 ⟨b, hb, a, ha, Ne.symm hab, by abel⟩

lemma card_diffs {S : Finset G} (hsid : IsSidon S) :
    (diffs S).card = S.card * S.card - S.card := by
  rw [diffs, card_image_of_injOn, offDiag_card]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  rw [coe_offDiag] at hab hcd
  obtain ⟨h1, h2⟩ := hsid a hab.1 b hab.2.1 c hcd.1 d hcd.2.1 hab.2.2 h
  rw [h1, h2]

/-- Parity of an involution: `#A ≡ #(fixed points) (mod 2)`. -/
lemma card_mod_two_of_invol {α : Type*} [DecidableEq α] (σ : α → α) (A : Finset α)
    (hmap : ∀ a ∈ A, σ a ∈ A) (hinv : ∀ a ∈ A, σ (σ a) = a) :
    A.card % 2 = (A.filter (fun a => σ a = a)).card % 2 := by
  suffices H : ∀ k, ∀ A : Finset α, A.card = k → (∀ a ∈ A, σ a ∈ A) →
      (∀ a ∈ A, σ (σ a) = a) → A.card % 2 = (A.filter (fun a => σ a = a)).card % 2 from
    H _ A rfl hmap hinv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk hmap hinv
  by_cases hall : ∀ a ∈ A, σ a = a
  · rw [filter_true_of_mem hall]
  · push Not at hall
    obtain ⟨a, ha, hne⟩ := hall
    have hσa : σ a ∈ A.erase a := mem_erase.2 ⟨hne, hmap a ha⟩
    set A' := (A.erase a).erase (σ a) with hA'
    have hc1 := card_erase_of_mem ha
    have hc2 : A'.card = (A.erase a).card - 1 := card_erase_of_mem hσa
    have hpos := card_pos.2 ⟨σ a, hσa⟩
    have hmap' : ∀ b ∈ A', σ b ∈ A' := by
      intro b hb
      rw [hA', mem_erase, mem_erase] at hb ⊢
      obtain ⟨hb1, hb2, hb3⟩ := hb
      refine ⟨?_, ?_, hmap b hb3⟩
      · intro h
        exact hb2 (by rw [← hinv b hb3, h, hinv a ha])
      · intro h
        exact hb1 (by rw [← hinv b hb3, h])
    have hinv' : ∀ b ∈ A', σ (σ b) = b :=
      fun b hb => hinv b (mem_of_mem_erase (mem_of_mem_erase hb))
    have hfil : A'.filter (fun a => σ a = a) = A.filter (fun a => σ a = a) := by
      ext b
      rw [mem_filter, mem_filter, hA', mem_erase, mem_erase]
      constructor
      · rintro ⟨⟨_, _, hb⟩, hfix⟩
        exact ⟨hb, hfix⟩
      · rintro ⟨hb, hfix⟩
        refine ⟨⟨?_, ?_, hb⟩, hfix⟩
        · rintro rfl
          exact hne ((hinv a ha).symm.trans hfix).symm
        · rintro rfl
          exact hne hfix
    have := ih A'.card (by omega) A' rfl hmap' hinv'
    rw [hfil] at this
    omega

section OddOrder

variable [Fintype G]

/-- **Odd-order reduction.** In an abelian group of odd order `n²`, if `S` is Sidon of
size `n` and every `x ∉ S` has an even midpoint count `#{s ∈ S : 2s - x ∈ S}`, then the
non-differences are closed under subtraction. -/
theorem sub_notMem_diffs_of_parity {n : ℕ} (hn : n % 2 = 1) (hG : Fintype.card G = n ^ 2)
    {S : Finset G} (hS : S.card = n) (hsid : IsSidon S)
    (hpar : ∀ x, x ∉ S → (S.filter (fun s => s + s - x ∈ S)).card % 2 = 0) :
    ∀ u v, u ∉ diffs S → v ∉ diffs S → u - v ∉ diffs S := by
  classical
  set D := diffs S with hD
  -- the fibre count of `(s, t) ↦ s + t` on `S × T`
  let c : G → ℕ := fun x => (S.filter (fun s => x - s ∉ D)).card
  have hT : (univ \ D).card = n := by
    rw [card_univ_sdiff, hG, hD, card_diffs hsid, hS, sq]
    have := Nat.le_mul_self n
    omega
  have hsum : ∑ x, c x = n ^ 2 := by
    calc ∑ x, c x = ∑ x, ∑ s ∈ S, (if x - s ∉ D then 1 else 0) := by
          simp only [c, card_filter]
      _ = ∑ s ∈ S, ∑ x, (if x - s ∉ D then 1 else 0) := sum_comm
      _ = ∑ s ∈ S, n := by
          refine sum_congr rfl (fun s _ => ?_)
          have := Fintype.sum_equiv (Equiv.subRight s) (fun x => if x - s ∉ D then 1 else 0)
            (fun y => if y ∉ D then 1 else 0) (fun x => rfl)
          rw [this, ← card_filter, ← sdiff_eq_filter, hT]
      _ = n ^ 2 := by rw [sum_const, hS, smul_eq_mul, sq]
  -- the auxiliary facts at a point `x ∉ S`
  have hne : ∀ x, x ∉ S → ∀ s ∈ S, ∀ a : G, a ≠ s + a - x := by
    intro x hx s hs a h
    apply hx
    have h' : a + x = a + s := by
      calc a + x = (s + a - x) + x := by rw [← h]
        _ = a + s := by abel
    rw [add_left_cancel h']
    exact hs
  have key : ∀ x, x ∉ S → ∀ s ∈ S, (x - s ∈ D ↔ ∃ s' ∈ S, s + s' - x ∈ S) := by
    intro x hx s hs
    rw [hD, mem_diffs]
    constructor
    · rintro ⟨a, ha, b, hb, _, h⟩
      refine ⟨a, ha, ?_⟩
      have hx' : x = a - b + s := by rw [h]; abel
      have : s + a - x = b := by rw [hx']; abel
      rw [this]; exact hb
    · rintro ⟨a, ha, h⟩
      exact ⟨a, ha, s + a - x, h, hne x hx s hs a, by abel⟩
  have hodd : ∀ x, c x % 2 = 1 := by
    intro x
    by_cases hx : x ∈ S
    · have : c x = 1 := by
        refine card_eq_one.2 ⟨x, ?_⟩
        ext s
        rw [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hs, hxs⟩
          by_contra hsx
          exact hxs (hD ▸ mem_diffs.2 ⟨x, hx, s, hs, Ne.symm hsx, rfl⟩)
        · rintro rfl
          refine ⟨hx, ?_⟩
          rw [sub_self]
          exact zero_notMem_diffs S
      rw [this]
    · -- the matching `s ~ s'` iff `s + s' - x ∈ S`
      have uniq : ∀ s ∈ S, ∀ a ∈ S, ∀ b ∈ S, s + a - x ∈ S → s + b - x ∈ S → a = b := by
        intro s hs a ha b hb h1 h2
        exact (hsid a ha (s + a - x) h1 b hb (s + b - x) h2 (hne x hx s hs a) (by abel)).1
      set A := S.filter (fun s => ∃ s' ∈ S, s + s' - x ∈ S) with hA
      let σ : G → G := fun s => if h : ∃ s' ∈ S, s + s' - x ∈ S then Classical.choose h else s
      have hσ : ∀ s ∈ A, σ s ∈ S ∧ s + σ s - x ∈ S := by
        intro s hsA
        have h := (mem_filter.1 hsA).2
        simp only [σ, dif_pos h]
        exact Classical.choose_spec h
      have hmap : ∀ s ∈ A, σ s ∈ A := by
        intro s hsA
        refine mem_filter.2 ⟨(hσ s hsA).1, s, (mem_filter.1 hsA).1, ?_⟩
        rw [add_comm (σ s) s]
        exact (hσ s hsA).2
      have hinv : ∀ s ∈ A, σ (σ s) = s := by
        intro s hsA
        have ht := hmap s hsA
        refine uniq (σ s) (hσ s hsA).1 _ (hσ _ ht).1 s (mem_filter.1 hsA).1 (hσ _ ht).2 ?_
        rw [add_comm (σ s) s]
        exact (hσ s hsA).2
      have hfix : A.filter (fun s => σ s = s) = S.filter (fun s => s + s - x ∈ S) := by
        ext s
        constructor
        · intro hmem
          obtain ⟨hsA, hs⟩ := mem_filter.1 hmem
          have := (hσ s hsA).2
          rw [hs] at this
          exact mem_filter.2 ⟨(mem_filter.1 hsA).1, this⟩
        · intro hmem
          obtain ⟨hs, h2⟩ := mem_filter.1 hmem
          have hsA : s ∈ A := mem_filter.2 ⟨hs, s, hs, h2⟩
          exact mem_filter.2 ⟨hsA, uniq s hs _ (hσ s hsA).1 s hs (hσ s hsA).2 h2⟩
      have hpA := card_mod_two_of_invol σ A hmap hinv
      rw [hfix, hpar x hx] at hpA
      have hcA : S.filter (fun s => x - s ∉ D) =
          S.filter (fun s => ¬ ∃ s' ∈ S, s + s' - x ∈ S) :=
        filter_congr (fun s hs => not_congr (key x hx s hs))
      have hsplit := card_filter_add_card_filter_not (s := S)
        (fun s => ∃ s' ∈ S, s + s' - x ∈ S)
      rw [← hcA, ← hA, hS] at hsplit
      show (S.filter (fun s => x - s ∉ D)).card % 2 = 1
      omega
  -- every fibre has exactly one point
  have hone : ∀ x, c x = 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := hcon
    have hge : ∀ x, 1 ≤ c x := fun x => by have := hodd x; omega
    have hlt : ∑ _x : G, 1 < ∑ x, c x :=
      sum_lt_sum (fun x _ => hge x) ⟨y, mem_univ _, lt_of_le_of_ne (hge y) (Ne.symm hy)⟩
    rw [hsum, sum_const, card_univ, hG, smul_eq_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  intro u v hu hv huv
  rw [hD] at huv
  obtain ⟨a, ha, b, hb, hab, h⟩ := mem_diffs.1 huv
  have e1 : b + u - b = u := by abel
  have e2 : b + u - a = v := by
    have : u = a - b + v := by rw [h]; abel
    rw [this]; abel
  have hb' : b ∈ S.filter (fun s => b + u - s ∉ D) := mem_filter.2 ⟨hb, by rw [e1]; exact hu⟩
  have ha' : a ∈ S.filter (fun s => b + u - s ∉ D) := mem_filter.2 ⟨ha, by rw [e2]; exact hv⟩
  exact hab ((card_le_one.1 (hone (b + u)).le b hb' a ha').symm)

end OddOrder

section Char3

variable {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [DecidableEq V]

omit [DecidableEq V] in
lemma three_add (v : V) : v + v + v = 0 := by
  have h : ((3 : ℕ) : ZMod 3) • v = 0 := by
    have : ((3 : ℕ) : ZMod 3) = 0 := rfl
    rw [this, zero_smul]
  rw [Nat.cast_smul_eq_nsmul] at h
  rw [← h]
  abel

/-- In characteristic 3 every midpoint count is even: `s ↦ 2s - x` is a fixed-point-free
involution on `{s ∈ S : 2s - x ∈ S}` when `x ∉ S`. -/
lemma midpoint_even (S : Finset V) (x : V) (hx : x ∉ S) :
    (S.filter (fun s => s + s - x ∈ S)).card % 2 = 0 := by
  set L := S.filter (fun s => s + s - x ∈ S) with hL
  have hτ : ∀ s : V, (s + s - x) + (s + s - x) - x = s := by
    intro s
    have : (s + s - x) + (s + s - x) - x = s + (s + s + s) - (x + x + x) := by abel
    rw [this, three_add, three_add]
    abel
  have hmap : ∀ s ∈ L, s + s - x ∈ L := by
    intro s hs
    refine mem_filter.2 ⟨(mem_filter.1 hs).2, ?_⟩
    rw [hτ]
    exact (mem_filter.1 hs).1
  have := card_mod_two_of_invol (fun s => s + s - x) L hmap (fun s _ => hτ s)
  rw [this, filter_false_of_mem]
  · rfl
  · intro s hs h
    apply hx
    have h' : s + s = s + x := by
      calc s + s = (s + s - x) + x := by abel
        _ = s + x := by rw [h]
    rw [← add_left_cancel h']
    exact (mem_filter.1 hs).1

omit [DecidableEq V] in
lemma card_odd [Fintype V] : Fintype.card V % 2 = 1 := by
  by_contra h
  have h2 : 2 ∣ Fintype.card V := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv⟩ := exists_prime_addOrderOf_dvd_card 2 h2
  have h3 : (3 : ℕ) • v = 0 := by
    rw [← three_add v]
    abel
  have := addOrderOf_dvd_of_nsmul_eq_zero h3
  rw [hv] at this
  omega

/-- **Characteristic-3 theorem.** Let `V` be a finite `𝔽₃`-vector space with `|V| = n²` and
`S ⊆ V` a Sidon set with `|S| = n`. Then the missing differences together with `0`,
`{0} ∪ {v ≠ 0 : v ∉ S - S}`, form an additive subgroup of `V`. -/
theorem missing_add_subgroup [Fintype V] (n : ℕ) (hV : Fintype.card V = n ^ 2)
    (S : Finset V) (hS : S.card = n) (hsid : IsSidon S) :
    ∃ H : AddSubgroup V, (H : Set V) = {v | v = 0 ∨ v ∉ (S : Set V) - (S : Set V)} := by
  have hn : n % 2 = 1 := by
    have h1 := card_odd (V := V)
    rw [hV] at h1
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := Nat.pow_mod n 2 2
      rw [h] at this
      omega
    · exact h
  have hsub := sub_notMem_diffs_of_parity hn hV hS hsid (midpoint_even S)
  let H : AddSubgroup V :=
    { carrier := {v | v ∉ diffs S}
      add_mem' := by
        intro u v hu hv
        have hv' : -v ∉ diffs S := fun h => hv (by simpa using neg_mem_diffs h)
        have := hsub u (-v) hu hv'
        rwa [sub_neg_eq_add] at this
      zero_mem' := zero_notMem_diffs S
      neg_mem' := by
        intro v hv h
        exact hv (by simpa using neg_mem_diffs h) }
  refine ⟨H, ?_⟩
  ext v
  show v ∉ diffs S ↔ _
  rw [Set.mem_ofPred_eq, Set.mem_sub]
  constructor
  · intro hv
    by_cases h0 : v = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      rintro ⟨a, ha, b, hb, hab⟩
      refine hv (mem_diffs.2 ⟨a, ha, b, hb, ?_, hab⟩)
      rintro rfl
      exact h0 (by rw [← hab, sub_self])
  · rintro (rfl | hv)
    · exact zero_notMem_diffs S
    · intro h
      obtain ⟨a, ha, b, hb, _, hab⟩ := mem_diffs.1 h
      exact hv ⟨a, ha, b, hb, hab⟩

end Char3

end SidonChar3.Proof

