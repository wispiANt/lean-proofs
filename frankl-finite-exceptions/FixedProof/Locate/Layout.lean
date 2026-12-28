module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# The layout of a design

`R` rows of `d` positions out of `n`, with `h` holes (in no row) and `g` repeats (in two rows), `R d = n - h + g`. Tokens
`0, …, R a - 1`, token `j` in row `j mod R`. Repeat `q` has the tokens `2 q, 2 q + 1`, the other tokens are fewer than `R` singles. The other
positions form packets of `R`.
-/

open Finset

namespace Locate

/-- positions of a design with rows of size `d` -/
structure Layout (R n d h g : ℕ) where
  /-- number of packets -/
  k : ℕ
  /-- positions of the packets -/
  pk : Fin k × Fin R ↪ Fin n
  hol : Finset (Fin n)
  rep : Finset (Fin n)
  /-- the fixed positions of a row -/
  S : Fin R → Finset (Fin n)
  pk_hol : ∀ z, pk z ∉ hol
  pk_rep : ∀ z, pk z ∉ rep
  pk_S : ∀ z i, pk z ∉ S i
  hol_S : ∀ i, ∀ x ∈ hol, x ∉ S i
  hol_rep : Disjoint hol rep
  cover : ∀ x, x ∉ hol → (∀ z, pk z ≠ x) → ∃ i, x ∈ S i
  hol_card : hol.card = h
  rep_card : rep.card = g
  rep_two : ∀ x ∈ rep, (univ.filter fun i => x ∈ S i).card = 2
  card : ∀ i, (S i).card + k = d
  few : n < R * k + h + g + R

private lemma tok_inj {R g h j m m' : ℕ} (hR : 2 ≤ R) (he : (if j + R * m < 2 * g then h + (j + R * m) / 2 else h + g + (j + R * m - 2 * g)) =
    if j + R * m' < 2 * g then h + (j + R * m') / 2 else h + g + (j + R * m' - 2 * g)) : m = m' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have h1 : R * m + 2 ≤ R * m' := by have := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hl); rw [Nat.mul_succ] at this; omega
    split at he <;> split at he <;> omega
  · have h1 : R * m' + 2 ≤ R * m := by have := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hl); rw [Nat.mul_succ] at this; omega
    split at he <;> split at he <;> omega

theorem exists_layout {R n d h g : ℕ} (hR : 2 ≤ R) (hd : R * d + h = n + g) (hg : 2 * g + R ≤ R * d) : Nonempty (Layout R n d h g) := by
  -- `a` slots in every row
  obtain ⟨a, ha1, ha2⟩ : ∃ a, 2 * g ≤ R * a ∧ R * a < 2 * g + R := by
    refine ⟨(2 * g + R - 1) / R, ?_, ?_⟩
    · have := Nat.div_add_mod (2 * g + R - 1) R
      have := Nat.mod_lt (2 * g + R - 1) (by omega : R > 0); omega
    · have := Nat.mul_div_le (2 * g + R - 1) R; omega
  have had : a ≤ d := by
    by_contra hc
    have := Nat.mul_le_mul_left R (Nat.le_of_lt (not_le.1 hc)); omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le had
  rw [Nat.mul_add] at hd hg
  -- `n = h + g + (R a - 2 g) + R k`
  let τ : ℕ → ℕ := fun i => if i < 2 * g then h + i / 2 else h + g + (i - 2 * g)
  have τlt : ∀ i, i < R * a → τ i < h + g + (R * a - 2 * g) := fun i hi => by simp only [τ]; split <;> omega
  have τh : ∀ i, h ≤ τ i := fun i => by simp only [τ]; split <;> omega
  have tk : ∀ (j : Fin R) m, m < a → j.val + R * m < R * a := fun j m hm => by
    have := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hm); rw [Nat.mul_succ] at this; omega
  have hpk : ∀ z : Fin k × Fin R, h + g + (R * a - 2 * g) + (R * z.1.val + z.2.val) < n := fun z => by
    have := Nat.mul_le_mul_left R (Nat.succ_le_of_lt z.1.2); rw [Nat.mul_succ] at this
    have := z.2.2; omega
  let S : Fin R → Finset (Fin n) := fun j => (univ : Finset (Fin a)).image fun m => ⟨τ (j.val + R * m.val), by have := τlt _ (tk j m m.2); omega⟩
  have mS : ∀ j x, x ∈ S j ↔ ∃ m < a, τ (j.val + R * m) = x.val := fun j x => by
    simp only [S, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨m, m.2, rfl⟩
    · rintro ⟨m, hm, e⟩; exact ⟨⟨m, hm⟩, Fin.ext e⟩
  have mS' : ∀ j x, x ∈ S j ↔ ∃ i < R * a, i % R = j.val ∧ τ i = x.val := fun j x => by
    rw [mS]
    constructor
    · rintro ⟨m, hm, e⟩
      exact ⟨_, tk j m hm, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2], e⟩
    · rintro ⟨i, hi, e1, e2⟩
      refine ⟨i / R, Nat.div_lt_of_lt_mul hi, ?_⟩
      rw [← e1, Nat.mod_add_div]; exact e2
  have cF : ∀ m, m ≤ n → (univ.filter fun x : Fin n => x.val < m).card = m := fun m hm => by rw [Fin.card_filter_val_lt]; omega
  refine ⟨{
    k := k
    pk := ⟨fun z => ⟨h + g + (R * a - 2 * g) + (R * z.1.val + z.2.val), hpk z⟩, ?inj⟩
    hol := univ.filter fun x => x.val < h
    rep := univ.filter fun x => h ≤ x.val ∧ x.val < h + g
    S := S
    pk_hol := fun z hc => by
      have hc := (mem_filter.1 hc).2
      change h + g + (R * a - 2 * g) + (R * z.1.val + z.2.val) < h at hc; omega
    pk_rep := fun z hc => by
      have hc := (mem_filter.1 hc).2.2
      change h + g + (R * a - 2 * g) + (R * z.1.val + z.2.val) < h + g at hc; omega
    pk_S := ?pkS
    hol_S := ?holS
    hol_rep := by rw [disjoint_left]; intro x; simp only [mem_filter, mem_univ, true_and]; omega
    cover := ?cov
    hol_card := cF h (by omega)
    rep_card := ?rc
    rep_two := ?rt
    card := ?cd
    few := by omega }⟩
  case inj =>
    intro z z' he
    have e : R * z.1.val + z.2.val = R * z'.1.val + z'.2.val := by have := Fin.mk.inj_iff.1 he; omega
    have e1 : z.1.val = z'.1.val := by
      have h1 := congrArg (· / R) e
      simpa [Nat.mul_add_div (by omega : R > 0), Nat.div_eq_of_lt z.2.2, Nat.div_eq_of_lt z'.2.2] using h1
    have e2 : z.2.val = z'.2.val := by rw [e1] at e; omega
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  case pkS =>
    intro z i hz
    obtain ⟨m, hm, e⟩ := (mS _ _).1 hz
    have := τlt _ (tk i m hm)
    change τ (i.val + R * m) = h + g + (R * a - 2 * g) + (R * z.1.val + z.2.val) at e; omega
  case holS =>
    intro i x hx hz
    obtain ⟨m, hm, e⟩ := (mS _ _).1 hz
    simp only [mem_filter, mem_univ, true_and] at hx
    have := τh (i.val + R * m); omega
  case cov =>
    intro x hx hz
    simp only [mem_filter, mem_univ, true_and, not_lt] at hx
    have hx2 : x.val < h + g + (R * a - 2 * g) := by
      by_contra hc
      set y := x.val - (h + g + (R * a - 2 * g)) with hy
      have y1 : y < R * k := by have := x.2; omega
      refine hz (⟨y / R, Nat.div_lt_of_lt_mul y1⟩, ⟨y % R, Nat.mod_lt _ (by omega)⟩) (Fin.ext ?_)
      change h + g + (R * a - 2 * g) + (R * (y / R) + y % R) = x.val
      have := Nat.div_add_mod y R; omega
    obtain ⟨i, hi, e⟩ : ∃ i < R * a, τ i = x.val := by
      by_cases hxg : x.val < h + g
      · refine ⟨2 * (x.val - h), by omega, ?_⟩
        simp only [τ]; rw [if_pos (by omega)]; omega
      · refine ⟨x.val - h - g + 2 * g, by omega, ?_⟩
        simp only [τ]; rw [if_neg (by omega)]; omega
    exact ⟨⟨i % R, Nat.mod_lt _ (by omega)⟩, (mS' _ _).2 ⟨i, hi, rfl, e⟩⟩
  case rc =>
    have e : (univ.filter fun x : Fin n => h ≤ x.val ∧ x.val < h + g) = (univ.filter fun x : Fin n => x.val < h + g) \ univ.filter fun x : Fin n => x.val < h := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; omega
    rw [e, card_sdiff_of_subset (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega), cF _ (by omega), cF _ (by omega)]; omega
  case rt =>
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    set q := x.val - h with hq
    have m1 : 2 * q % R < R := Nat.mod_lt _ (by omega)
    have m2 : (2 * q + 1) % R < R := Nat.mod_lt _ (by omega)
    have ne : 2 * q % R ≠ (2 * q + 1) % R := fun hc => by
      have h1 := Nat.div_add_mod (2 * q) R
      have h2 := Nat.div_add_mod (2 * q + 1) R
      rw [← hc] at h2
      have h3 : R * ((2 * q + 1) / R) = R * (2 * q / R) + 1 := by omega
      have h4 : R ∣ 1 := (Nat.dvd_add_right (Dvd.intro _ rfl : R ∣ R * (2 * q / R))).1 (h3 ▸ Dvd.intro _ rfl)
      have := Nat.le_of_dvd one_pos h4; omega
    have e : (univ.filter fun i => x ∈ S i) = {⟨2 * q % R, m1⟩, ⟨(2 * q + 1) % R, m2⟩} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mS', Fin.ext_iff]
      constructor
      · rintro ⟨l, hl, e1, e2⟩
        have : l = 2 * q ∨ l = 2 * q + 1 := by simp only [τ] at e2; split at e2 <;> omega
        rcases this with rfl | rfl
        · exact Or.inl e1.symm
        · exact Or.inr e1.symm
      · rintro (e1 | e1)
        · exact ⟨2 * q, by omega, e1.symm, by simp only [τ]; rw [if_pos (by omega)]; omega⟩
        · exact ⟨2 * q + 1, by omega, e1.symm, by simp only [τ]; rw [if_pos (by omega)]; omega⟩
    rw [e, card_pair (fun hc => ne (Fin.mk.inj_iff.1 hc))]
  case cd =>
    intro i
    have : (S i).card = a := by
      simp only [S]
      rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro m m' he
      exact Fin.ext (tok_inj hR (Fin.mk.inj_iff.1 he))
    rw [this]

end Locate
