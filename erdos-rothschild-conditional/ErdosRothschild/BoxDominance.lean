module

public import Mathlib
public import ErdosRothschild.Optimisation
public import ErdosRothschild.LengthMove
public import ErdosRothschild.StrictMove

@[expose] public section

/-!
# Box dominance and the multiplicative gap

Uses `Optimisation.H`, `Optimisation.f`, `Optimisation.bal` as they are.
-/

namespace ErdosRothschild.BoxDominance

open Finset ErdosRothschild.Optimisation

/-- The box: length `2 ≤ L ≤ 2r`, total `Σ b + L = j`, spread at most `2r`. Not sorted. -/
def Box (r j L : ℕ) (b : Fin r → ℤ) : Prop :=
  2 ≤ L ∧ L ≤ 2 * r ∧ (∑ i, b i) + (L : ℤ) = (j : ℤ) ∧ ∀ i h, b i - b h ≤ 2 * (r : ℤ)

/-! ## The balanced tuple -/

theorem bal_sum {r j L : ℕ} (hj : j ≤ r) (hL : L ≤ r) :
    ∑ i, bal r j L i = (j : ℤ) - L := by
  by_cases h : L ≤ j
  · have : ∑ i, bal r j L i = ∑ i : Fin r, (if (i : ℕ) < j - L then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl (fun i _ => by simp only [bal, if_pos h])
    rw [this, sum_ind r _ (by omega)]
    simp [Nat.cast_sub h]
  · have : ∑ i, bal r j L i = ∑ i : Fin r, (if (i : ℕ) < L - j then (-1 : ℤ) else 0) :=
      Finset.sum_congr rfl (fun i _ => by simp only [bal, if_neg h])
    rw [this, sum_ind r _ (by omega)]
    simp [Nat.cast_sub (by omega : j ≤ L)]

theorem bal_spread (r j L : ℕ) (i h : Fin r) : bal r j L i - bal r j L h ≤ 1 := by
  unfold bal; split_ifs <;> omega

theorem bal_box {r j L : ℕ} (hj : j ≤ r) (hL2 : 2 ≤ L) (hL : L ≤ r) : Box r j L (bal r j L) := by
  refine ⟨hL2, by omega, by rw [bal_sum hj hL]; ring, fun i h => ?_⟩
  have := bal_spread r j L i h
  have : (1 : ℤ) ≤ 2 * (r : ℤ) := by omega
  omega

/-! ## Permutation invariance and balanced uniqueness -/

theorem H_perm {r : ℕ} (L : ℕ) (y : Fin r → ℤ) (σ : Equiv.Perm (Fin r)) :
    H r L (fun i => y (σ i)) = H r L y := by
  unfold H
  rw [Equiv.sum_comp σ (fun i => C (y i)), Equiv.sum_comp σ (fun i => (2 : ℚ) ^ (-y i))]

/-- Fibre sizes of a tuple with values in `{c, c+1}`. -/
theorem fiber_card {r : ℕ} (x : Fin r → ℤ) (c : ℤ) (hc : ∀ i, x i = c ∨ x i = c + 1) (v : ℤ) :
    (univ.filter (fun i => x i = v)).card =
      if v = c + 1 then (univ.filter (fun i => x i = c + 1)).card
      else if v = c then r - (univ.filter (fun i => x i = c + 1)).card else 0 := by
  split_ifs with h1 h2
  · rw [h1]
  · have e : univ.filter (fun i => x i = v) = univ.filter (fun i => ¬ x i = c + 1) :=
      Finset.filter_congr (fun i _ => by rcases hc i with h | h <;> constructor <;> intro <;> omega)
    rw [e]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
      (fun i => x i = c + 1)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rcases hc i with h | h <;> omega

/-- A tuple of spread at most one: its minimum and the number of top entries are `s / r`, `s % r`. -/
theorem spread_one_struct {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℤ) (hx : ∀ i h, x i - x h ≤ 1) :
    ∃ c : ℤ, (∀ i, x i = c ∨ x i = c + 1) ∧ c = (∑ i, x i) / r ∧
      ((univ.filter (fun i => x i = c + 1)).card : ℤ) = (∑ i, x i) % r := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image univ x ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hc : ∀ i, x i = x m ∨ x i = x m + 1 := by
    intro i; have := hm i (Finset.mem_univ _); have := hx i m; omega
  refine ⟨x m, hc, ?_⟩
  set K := (univ.filter (fun i => x i = x m + 1)).card with hK
  have hsum : ∑ i, x i = (r : ℤ) * x m + K := by
    have e : ∀ i, x i = x m + (if x i = x m + 1 then 1 else 0) := by
      intro i; rcases hc i with h | h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_boole]
    simp [hK]
  have hKr : K < r := by
    have hsub : univ.filter (fun i => x i = x m + 1) ⊂ (univ : Finset (Fin r)) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : m ∈ univ.filter (fun i => x i = x m + 1) := by rw [h]; exact Finset.mem_univ _
      simp at this
    have := Finset.card_lt_card hsub
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hr0 : (0 : ℤ) < r := by exact_mod_cast hr
  have key := (Int.ediv_emod_unique (a := ∑ i, x i) (b := (r : ℤ)) (r := (K : ℤ)) (q := x m) hr0).mpr
    ⟨by rw [hsum]; ring, by positivity, by exact_mod_cast hKr⟩
  exact ⟨key.1.symm, key.2.symm⟩

/-- Two tuples of spread at most one with equal sums differ by a permutation. -/
theorem perm_of_spread_one {r : ℕ} (hr : 1 ≤ r) (x y : Fin r → ℤ) (hx : ∀ i h, x i - x h ≤ 1)
    (hy : ∀ i h, y i - y h ≤ 1) (hs : ∑ i, x i = ∑ i, y i) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, x i = y (σ i) := by
  classical
  obtain ⟨c, hc, hc1, hk⟩ := spread_one_struct hr x hx
  obtain ⟨d, hd, hd1, hl⟩ := spread_one_struct hr y hy
  have hcd : c = d := by rw [hc1, hd1, hs]
  subst hcd
  have hkl : (univ.filter (fun i => x i = c + 1)).card = (univ.filter (fun i => y i = c + 1)).card := by
    have h' : ((univ.filter (fun i => x i = c + 1)).card : ℤ) = (univ.filter (fun i => y i = c + 1)).card := by
      rw [hk, hs, hl]
    exact_mod_cast h'
  have hfib : ∀ v, Fintype.card {i // x i = v} = Fintype.card {i // y i = v} := by
    intro v
    rw [Fintype.card_subtype, Fintype.card_subtype, fiber_card x c hc v, fiber_card y c hd v, hkl]
  refine ⟨Equiv.ofFiberEquiv (fun v => Fintype.equivOfCardEq (hfib v)), fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-! ## Finiteness of the box -/

theorem box_coord {r j L : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) {b : Fin r → ℤ} (hb : Box r j L b) (i : Fin r) :
    -2 - 2 * (r : ℤ) ≤ b i ∧ b i ≤ 1 + 2 * (r : ℤ) := by
  obtain ⟨hL2, hL, hs, hsp⟩ := hb
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hj' : (j : ℤ) ≤ r := by exact_mod_cast hj
  have hL' : (L : ℤ) ≤ 2 * r := by exact_mod_cast hL
  have hL2' : (2 : ℤ) ≤ L := by exact_mod_cast hL2
  have hlo : ∃ a, -2 ≤ b a := by
    by_contra hc; push_neg at hc
    have := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin r))) => (show b a ≤ -3 by
      have := hc a; omega))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    nlinarith
  have hhi : ∃ a, b a ≤ 1 := by
    by_contra hc; push_neg at hc
    have := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset (Fin r))) => (show (2 : ℤ) ≤ b a by
      have := hc a; omega))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    nlinarith
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨a', ha'⟩ := hhi
  have h1 := hsp a i
  have h2 := hsp i a'
  constructor <;> linarith

/-- A finite superset of the box at fixed `r`. -/
def boxSet (r : ℕ) : Finset (ℕ × (Fin r → ℤ)) :=
  (Finset.Icc 2 (2 * r)) ×ˢ (Fintype.piFinset fun _ => Finset.Icc (-2 - 2 * (r : ℤ)) (1 + 2 * r))

theorem mem_boxSet {r j L : ℕ} (hr : 1 ≤ r) (hj : j ≤ r) {b : Fin r → ℤ} (hb : Box r j L b) :
    (L, b) ∈ boxSet r := by
  unfold boxSet
  rw [Finset.mem_product, Finset.mem_Icc, Fintype.mem_piFinset]
  exact ⟨⟨hb.1, hb.2.1⟩, fun i => Finset.mem_Icc.mpr (box_coord hr hj hb i)⟩

/-! ## Descent: a box maximiser has `L ≤ r` and spread at most one -/

theorem share_lt_one {r : ℕ} (hr : 2 ≤ r) (b : Fin r → ℤ) (m : Fin r) :
    (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) < 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin r, i ≠ m := by
    by_cases h : (m : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  have hsub : ({m, i} : Finset (Fin r)) ⊆ univ := Finset.subset_univ _
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (-b k)))
  rw [Finset.sum_pair (Ne.symm hi)] at h2
  have hp : (0 : ℚ) < (2 : ℚ) ^ (-b i) := by positivity
  have hS : (0 : ℚ) < ∑ k, (2 : ℚ) ^ (-b k) := by linarith [(by positivity : (0 : ℚ) < (2 : ℚ) ^ (-b m))]
  rw [div_lt_one hS]
  linarith

theorem share_ge {r : ℕ} (b : Fin r → ℤ) (m : Fin r) (hm : ∀ i, b m ≤ b i) :
    1 ≤ (r : ℚ) * ((2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i))) := by
  have hS : (0 : ℚ) < ∑ k, (2 : ℚ) ^ (-b k) :=
    Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩
  have hle : ∑ k, (2 : ℚ) ^ (-b k) ≤ ∑ _k : Fin r, (2 : ℚ) ^ (-b m) :=
    Finset.sum_le_sum (fun k _ => zpow_le_zpow_right₀ (by norm_num) (by have := hm k; omega))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [← mul_div_assoc, le_div_iff₀ hS, one_mul]
  exact hle

theorem maximiser_shape {r j L : ℕ} (hr : 2 ≤ r) {b : Fin r → ℤ} (hb : Box r j L b)
    (hmax : ∀ L' b', Box r j L' b' → H r L' b' ≤ H r L b) :
    L ≤ r ∧ ∀ i h, b i - b h ≤ 1 := by
  obtain ⟨hL2, hL, hs, hsp⟩ := hb
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image univ b ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨M, -, hM⟩ := Finset.exists_max_image univ b ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hm' : ∀ i, b m ≤ b i := fun i => hm i (Finset.mem_univ _)
  have hM' : ∀ i, b i ≤ b M := fun i => hM i (Finset.mem_univ _)
  have hp1 := share_lt_one hr b m
  have hrp := share_ge b m hm'
  have hp0 : (0 : ℚ) < (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) :=
    div_pos (by positivity) (Finset.sum_pos (fun i _ => by positivity) ⟨m, Finset.mem_univ m⟩)
  generalize hpdef : (2 : ℚ) ^ (-b m) / (∑ i, (2 : ℚ) ^ (-b i)) = p at hp1 hrp hp0
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  by_cases hcase : 1 ≤ ((L : ℚ) - 1) * p
  · -- length move: contradiction with maximality
    exfalso
    have hL3 : 3 ≤ L := by
      by_contra hc
      have : (L : ℚ) ≤ 2 := by exact_mod_cast (by omega : L ≤ 2)
      nlinarith
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hgain := H_length_gain L' b m (by rw [hpdef]; exact hp1)
      (by rw [hpdef]; push_cast at hcase; linarith)
    have hbox : Box r j L' (Function.update b m (b m + 1)) := by
      refine ⟨by omega, by omega, ?_, fun i h => ?_⟩
      · have e := sum_upd b m (b m + 1) (fun x : ℤ => x); beta_reduce at e
        rw [e]; push_cast at hs; linarith
      · simp only [Function.update_apply]
        have := hsp i h; have := hm' i; have := hm' h; have := hsp i m
        split_ifs <;> omega
    exact absurd (hmax _ _ hbox) (not_le.mpr hgain)
  · push_neg at hcase
    refine ⟨?_, ?_⟩
    · by_contra hc
      have : (r : ℚ) ≤ (L : ℚ) - 1 := by
        have : r + 1 ≤ L := by omega
        have : ((r + 1 : ℕ) : ℚ) ≤ L := by exact_mod_cast this
        push_cast at this; linarith
      nlinarith
    · by_contra hc
      push_neg at hc
      obtain ⟨i0, h0, hi0⟩ := hc
      have hDge : 2 ≤ b M - b m := by have := hM' i0; have := hm' h0; omega
      obtain ⟨D, hD⟩ : ∃ D : ℕ, (D : ℤ) = b M - b m := ⟨(b M - b m).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hne : m ≠ M := fun e => by rw [e] at hDge; omega
      have hgain := H_smooth_gain (L := L) (D := D) b M m hne (by omega) hL2 (by omega)
        (by rw [hpdef]; exact hp1) (by rw [hpdef]; exact hcase)
      have hbox : Box r j L (Function.update (Function.update b M (b M - 1)) m (b m + 1)) := by
        refine ⟨hL2, hL, ?_, fun i h => ?_⟩
        · have e1 := sum_upd (Function.update b M (b M - 1)) m (b m + 1) (fun x : ℤ => x)
          have e2 := sum_upd b M (b M - 1) (fun x : ℤ => x)
          beta_reduce at e1 e2
          rw [e1, e2, Function.update_of_ne hne]
          linarith
        · simp only [Function.update_apply]
          have := hm' i; have := hm' h; have := hM' i; have := hM' h; have := hsp M m
          split_ifs <;> omega
      exact absurd (hmax _ _ hbox) (not_le.mpr hgain)

/-! ## The combined theorem -/

/-- Winning orbit: length `Ls` and a permutation of `bal r j Ls`. -/
def Win (r j Ls L : ℕ) (b : Fin r → ℤ) : Prop :=
  L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, b i = bal r j Ls (σ i)

/-- A box tuple that dominates the whole box is in the winning orbit of the `f` peak. -/
theorem maximiser_win {r j Ls L : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) (hLs2 : 2 ≤ Ls) (hLsr : Ls ≤ r)
    (hpeak : ∀ L, L ≤ r → L ≠ Ls → f r j L < f r j Ls) {b : Fin r → ℤ} (hb : Box r j L b)
    (hmax : ∀ L' b', Box r j L' b' → H r L' b' ≤ H r L b) :
    Win r j Ls L b ∧ H r L b = f r j Ls := by
  obtain ⟨hLr, hsp⟩ := maximiser_shape hr hb hmax
  obtain ⟨σ, hσ⟩ := perm_of_spread_one (by omega) b (bal r j L) hsp (bal_spread r j L)
    (by rw [bal_sum hj hLr]; have := hb.2.2.1; linarith)
  have hHb : H r L b = f r j L := by
    rw [show b = fun i => bal r j L (σ i) from funext hσ, H_perm, H_bal hj hLr]
  have hge : f r j Ls ≤ f r j L := by
    rw [← hHb, ← H_bal hj hLsr]; exact hmax _ _ (bal_box hj hLs2 hLsr)
  have hLeq : L = Ls := by
    by_contra hne; exact absurd hge (not_le.mpr (hpeak L hLr hne))
  subst hLeq
  exact ⟨⟨rfl, σ, hσ⟩, hHb⟩

/-- **Box theorem.** For every `r ≥ 2` and `j < r`: the unique `f` peak `Ls`, its balanced witness,
box dominance with equality exactly on the winning orbit, and a multiplicative gap `γ` off that orbit. -/
theorem box_main {r j : ℕ} (hr : 2 ≤ r) (hj : j < r) :
    ∃ Ls : ℕ, ∃ γ : ℚ, 2 ≤ Ls ∧ Ls ≤ r ∧ 0 < γ ∧ γ < 1 ∧
      (∀ L, L ≤ r → L ≠ Ls → f r j L < f r j Ls) ∧
      (Box r j Ls (bal r j Ls) ∧ (∀ i h, bal r j Ls i - bal r j Ls h ≤ 1) ∧
        H r Ls (bal r j Ls) = f r j Ls) ∧
      (∀ L b, Box r j L b → H r L b ≤ f r j Ls) ∧
      (∀ L b, Box r j L b →
        (H r L b = f r j Ls ↔ L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, b i = bal r j Ls (σ i))) ∧
      (∀ L b, Box r j L b → ¬ (L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, b i = bal r j Ls (σ i)) →
        H r L b ≤ (1 - γ) * f r j Ls) := by
  classical
  have hj' : j ≤ r := hj.le
  obtain ⟨Ls, hLs2, hLsr, hpeak⟩ := f_peak hr hj'
  have hr1 : 1 ≤ r := by omega
  -- the maximum over the finite box
  set T := (boxSet r).filter (fun x => Box r j x.1 x.2) with hT
  have hTne : T.Nonempty := ⟨(Ls, bal r j Ls), by
    rw [hT, Finset.mem_filter]; exact ⟨mem_boxSet hr1 hj' (bal_box hj' hLs2 hLsr), bal_box hj' hLs2 hLsr⟩⟩
  obtain ⟨⟨L0, b0⟩, h0T, h0max⟩ := Finset.exists_max_image T (fun x => H r x.1 x.2) hTne
  have h0box : Box r j L0 b0 := (Finset.mem_filter.mp h0T).2
  have hmax0 : ∀ L' b', Box r j L' b' → H r L' b' ≤ H r L0 b0 := fun L' b' hb' =>
    h0max (L', b') (Finset.mem_filter.mpr ⟨mem_boxSet hr1 hj' hb', hb'⟩)
  have hval : H r L0 b0 = f r j Ls := (maximiser_win hr hj' hLs2 hLsr hpeak h0box hmax0).2
  have hdom : ∀ L b, Box r j L b → H r L b ≤ f r j Ls := fun L b hb => (hmax0 L b hb).trans_eq hval
  have hiff : ∀ L b, Box r j L b →
      (H r L b = f r j Ls ↔ L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, b i = bal r j Ls (σ i)) := by
    intro L b hb
    constructor
    · intro he
      exact (maximiser_win hr hj' hLs2 hLsr hpeak hb (fun L' b' hb' => (hdom L' b' hb').trans_eq he.symm)).1
    · rintro ⟨rfl, σ, hσ⟩
      rw [show b = fun i => bal r j L (σ i) from funext hσ, H_perm, H_bal hj' hLsr]
  have hfpos : 0 < f r j Ls := f_pos hr1 hj' Ls
  -- the gap
  set W := T.filter (fun x => ¬ (x.1 = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, x.2 i = bal r j Ls (σ i)))
    with hW
  have hmemW : ∀ L b, Box r j L b →
      ¬ (L = Ls ∧ ∃ σ : Equiv.Perm (Fin r), ∀ i, b i = bal r j Ls (σ i)) → (L, b) ∈ W := by
    intro L b hb hn
    rw [hW, Finset.mem_filter, hT, Finset.mem_filter]
    exact ⟨⟨mem_boxSet hr1 hj' hb, hb⟩, hn⟩
  have hbase : 2 ≤ Ls ∧ Ls ≤ r ∧ (∀ L, L ≤ r → L ≠ Ls → f r j L < f r j Ls) ∧
      (Box r j Ls (bal r j Ls) ∧ (∀ i h, bal r j Ls i - bal r j Ls h ≤ 1) ∧
        H r Ls (bal r j Ls) = f r j Ls) :=
    ⟨hLs2, hLsr, hpeak, bal_box hj' hLs2 hLsr, bal_spread r j Ls, H_bal hj' hLsr⟩
  rcases W.eq_empty_or_nonempty with hWe | hWne
  · refine ⟨Ls, 1 / 2, hLs2, hLsr, by norm_num, by norm_num, hpeak, hbase.2.2.2, hdom, hiff, ?_⟩
    intro L b hb hn
    have := hmemW L b hb hn
    rw [hWe] at this
    simp at this
  · obtain ⟨⟨L1, b1⟩, h1W, h1max⟩ := Finset.exists_max_image W (fun x => H r x.1 x.2) hWne
    have h1 := Finset.mem_filter.mp h1W
    have h1box : Box r j L1 b1 := (Finset.mem_filter.mp h1.1).2
    have hlt : H r L1 b1 < f r j Ls :=
      lt_of_le_of_ne (hdom L1 b1 h1box) (fun he => h1.2 ((hiff L1 b1 h1box).mp he))
    have hpos : 0 < H r L1 b1 := H_pos L1 b1 ⟨0, by omega⟩
    refine ⟨Ls, 1 - H r L1 b1 / f r j Ls, hLs2, hLsr, ?_, ?_, hpeak, hbase.2.2.2, hdom, hiff, ?_⟩
    · rw [sub_pos, div_lt_one hfpos]; exact hlt
    · have : 0 < H r L1 b1 / f r j Ls := div_pos hpos hfpos
      linarith
    · intro L b hb hn
      rw [sub_sub_cancel, div_mul_cancel₀ _ (ne_of_gt hfpos)]
      exact h1max (L, b) (hmemW L b hb hn)

end ErdosRothschild.BoxDominance
