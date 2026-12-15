module

public import Mathlib
public import ErdosRothschild.Colourings
public import ErdosRothschild.Optimisation
public import ErdosRothschild.BoxDominance

@[expose] public section

/-!
# Complete multipartite hosts and the three conjecture goals

This file proves existence and uniqueness up to isomorphism for the winning shape, proves
existence and uniqueness of the peak, and reduces the endpoint residue `j = r` to `j = 0`.
The published inputs are defined in `ErdosRothschild.Defs`.
-/

namespace ErdosRothschild

open SimpleGraph Filter Topology

universe u v

variable {V : Type u} {W : Type v}

theorem card_host {r : ℕ} (L : ℕ) (m : Fin r → ℕ) :
    Fintype.card (Σ o : Option (Fin r), Fin (sz L m o)) = L + ∑ i, m i := by
  rw [Fintype.card_sigma, Fintype.sum_option]
  show Fintype.card (Fin L) + ∑ i, Fintype.card (Fin (m i)) = _
  simp

theorem card_of_iso [Fintype V] {G : SimpleGraph V} {r L : ℕ} {m : Fin r → ℕ}
    (e : G ≃g host L m) : L + ∑ i, m i = Fintype.card V := by
  rw [← card_host]; exact (Fintype.card_congr e.toEquiv).symm

theorem not_winShape_of_card_lt [Fintype V] {G : SimpleGraph V} {r L : ℕ}
    (h : Fintype.card V < L) : ¬ WinShape r L G := by
  rintro ⟨m, -, ⟨e⟩⟩
  have := card_of_iso e
  omega

theorem winShape_iso {r L : ℕ} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    WinShape r L G ↔ WinShape r L G' := by
  constructor
  · rintro ⟨m, hm, ⟨φ⟩⟩; exact ⟨m, hm, ⟨e.symm.trans φ⟩⟩
  · rintro ⟨m, hm, ⟨φ⟩⟩; exact ⟨m, hm, ⟨e.trans φ⟩⟩

/-- Two graphs pulled back from `⊤` along part maps are isomorphic when the fibre sizes match
after relabelling the parts by `σ`. -/
theorem comap_iso_of_fibres {ι : Type*} [DecidableEq ι] [Fintype V] [Fintype W]
    (p : V → ι) (q : W → ι) (σ : ι ≃ ι)
    (h : ∀ c, Fintype.card {x // p x = c} = Fintype.card {y // q y = σ c}) :
    Nonempty ((⊤ : SimpleGraph ι).comap p ≃g (⊤ : SimpleGraph ι).comap q) := by
  have hf : ∀ c, Fintype.card {x // σ (p x) = c} = Fintype.card {y // q y = c} := by
    intro c
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun x => σ.eq_symm_apply.symm), h]
    simp
  let E : V ≃ W := Equiv.ofFiberEquiv (f := fun x => σ (p x)) (g := q)
    (fun c => Fintype.equivOfCardEq (hf c))
  have hE : ∀ x, q (E x) = σ (p x) := fun x => Equiv.ofFiberEquiv_map _ x
  refine ⟨⟨E, ?_⟩⟩
  intro a b
  change q (E a) ≠ q (E b) ↔ p a ≠ p b
  rw [hE, hE]
  exact σ.injective.ne_iff

theorem card_fibre {r : ℕ} (L : ℕ) (m : Fin r → ℕ) (o : Option (Fin r)) :
    Fintype.card {x : Σ o : Option (Fin r), Fin (sz L m o) // x.1 = o} = sz L m o := by
  rw [Fintype.card_congr (Equiv.sigmaSubtype o), Fintype.card_fin]

/-- Hosts of the winning shape with the same `r`, `L` and total are isomorphic
(uses `perm_of_spread_one`). -/
theorem host_iso {r L : ℕ} (hr : 1 ≤ r) (m m' : Fin r → ℕ) (hm : ∀ i h, m i ≤ m h + 1)
    (hm' : ∀ i h, m' i ≤ m' h + 1) (hs : ∑ i, m i = ∑ i, m' i) :
    Nonempty (host L m ≃g host L m') := by
  obtain ⟨σ, hσ⟩ := BoxDominance.perm_of_spread_one hr (fun i => (m i : ℤ)) (fun i => (m' i : ℤ))
    (by intro i h; have := hm i h; omega)
    (by intro i h; have := hm' i h; omega) (by exact_mod_cast hs)
  have hσ' : ∀ i, m i = m' (σ i) := fun i => by exact_mod_cast hσ i
  refine comap_iso_of_fibres Sigma.fst Sigma.fst (Equiv.optionCongr σ) ?_
  intro o
  rw [card_fibre, card_fibre]
  cases o with
  | none => rfl
  | some i => simp [sz, hσ']

/-- **Uniqueness of the winning shape** up to isomorphism, for a fixed number of vertices. -/
theorem winShape_unique {r L : ℕ} (hr : 1 ≤ r) [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (hcard : Fintype.card V = Fintype.card W) (h : WinShape r L G)
    (h' : WinShape r L G') : Nonempty (G ≃g G') := by
  obtain ⟨m, hm, ⟨e⟩⟩ := h
  obtain ⟨m', hm', ⟨e'⟩⟩ := h'
  have h1 := card_of_iso e
  have h2 := card_of_iso e'
  obtain ⟨φ⟩ := host_iso hr m m' hm hm' (by omega)
  exact ⟨e.trans (φ.trans e'.symm)⟩

/-- Balanced sizes for `n - L` vertices in `r` parts. -/
def balSizes (r L n : ℕ) : Fin r → ℕ := fun i =>
  (n - L) / r + if (i : ℕ) < (n - L) % r then 1 else 0

theorem balSizes_sum {r L n : ℕ} (hr : 1 ≤ r) (hn : L ≤ n) : L + ∑ i, balSizes r L n i = n := by
  unfold balSizes
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Optimisation.sum_ind r ((n - L) % r) (Nat.mod_lt _ (by omega)).le (1 : ℕ) 0]
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  have := Nat.div_add_mod (n - L) r
  omega

/-- A host of the winning shape exists on `Fin n` for every `n ≥ L` (so the shape side of the
target is never vacuous). -/
theorem winShape_exists {r L n : ℕ} (hr : 1 ≤ r) (hn : L ≤ n) :
    ∃ G : SimpleGraph (Fin n), WinShape r L G := by
  have hc : Fintype.card (Σ o : Option (Fin r), Fin (sz L (balSizes r L n) o)) = n := by
    rw [card_host, balSizes_sum hr hn]
  let σ := (Fintype.equivFin _).trans (finCongr hc)
  refine ⟨(host L (balSizes r L n)).map σ.toEmbedding, balSizes r L n, ?_, ⟨(Iso.map σ _).symm⟩⟩
  intro i h
  unfold balSizes
  split_ifs <;> omega

/-! ## The exact target -/

/-- First assertion (the unique peak), from `f_peak`. -/
theorem peak_exists {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) : ∃ Ls, Peak r j Ls :=
  Optimisation.f_peak hr hj

theorem peak_unique {r j a b : ℕ} (ha : Peak r j a) (hb : Peak r j b) : a = b := by
  by_contra hne
  have h1 := ha.2.2 b hb.2.1 (Ne.symm hne)
  have h2 := hb.2.2 a ha.2.1 hne
  exact lt_asymm h1 h2

/-- The conjecture is exactly the two goals at the (unique) peak. -/
theorem conj_iff : Conj114 ↔ ∀ r j Ls : ℕ, 2 ≤ r → j ≤ r → Peak r j Ls →
    GoalExt r j Ls ∧ GoalLim r j Ls := by
  constructor
  · intro h r j Ls hr hj hp
    obtain ⟨Ls', hp', he, hl⟩ := h r hr j hj
    rw [peak_unique hp hp']
    exact ⟨he, hl⟩
  · intro h r hr j hj
    obtain ⟨Ls, hp⟩ := peak_exists hr hj
    exact ⟨Ls, hp, h r j Ls hr hj hp⟩

/-! ## Printed `j = r` is residue `0` with `d` shifted by one -/

theorem peak_r_iff {r Ls : ℕ} : Peak r r Ls ↔ Peak r 0 Ls := by
  unfold Peak
  constructor
  · rintro ⟨h2, hle, h⟩
    refine ⟨h2, hle, fun L hL hne => ?_⟩
    rw [← Optimisation.f_r_eq_f_zero hL, ← Optimisation.f_r_eq_f_zero hle]; exact h L hL hne
  · rintro ⟨h2, hle, h⟩
    refine ⟨h2, hle, fun L hL hne => ?_⟩
    rw [Optimisation.f_r_eq_f_zero hL, Optimisation.f_r_eq_f_zero hle]; exact h L hL hne

theorem goalExt_r_iff {r Ls : ℕ} : GoalExt r r Ls ↔ GoalExt r 0 Ls := by
  have : ∀ n, n ≡ r [MOD r] ↔ n ≡ 0 [MOD r] := fun n => by
    unfold Nat.ModEq; simp [Nat.mod_self]
  simp only [GoalExt, this]

theorem goalLim_r_iff {r Ls : ℕ} (hLs : Ls ≤ r) : GoalLim r r Ls ↔ GoalLim r 0 Ls := by
  unfold GoalLim
  rw [Optimisation.f_r_eq_f_zero hLs]
  have hfun : (fun d : ℕ => (Fmax (r + 1) (r * d + r) : ℝ) / 2 ^ turanNumber (r * d + r) r) =
      fun d : ℕ => (fun d : ℕ => (Fmax (r + 1) (r * d + 0) : ℝ) / 2 ^ turanNumber (r * d + 0) r)
        (d + 1) := by
    funext d
    have e : r * d + r = r * (d + 1) + 0 := by ring
    simp only [e]
  rw [hfun]
  exact Filter.tendsto_add_atTop_iff_nat
    (f := fun d : ℕ => (Fmax (r + 1) (r * d + 0) : ℝ) / 2 ^ turanNumber (r * d + 0) r) 1

end ErdosRothschild
