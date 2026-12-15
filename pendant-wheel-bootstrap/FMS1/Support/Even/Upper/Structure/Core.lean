module

public import FMS1.Support.Even.Upper.Structure.Bip
import all FMS1.Support.Even.Upper.Structure.Bip
public import FMS1.Support.Even.Upper.Structure.CliqueHalf
import all FMS1.Support.Even.Upper.Structure.CliqueHalf
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Structure/Core.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evs.core`: Lemma 3.5 (even `k`) for a stable graph

`S` connected, `C_k`-stable, even `k ≥ 4`, at least `k+1` vertices, with an injective `k`-cycle `c`.
Any two distinct vertices joined by an odd walk are adjacent.
Proof: `evs.bip` gives sides `s`. If every edge crosses, `s` is a `Bool`-colouring and an odd walk has ends
on different sides (`Coloring.odd_length_iff_not_congr`), which are adjacent. Otherwise some edge lies in
side `b`; `evs.clique_half` makes side `!b` a clique, which has an edge (`≥ k/2 ≥ 2` vertices), so
`evs.clique_half` again makes side `b` a clique: `S` is complete.
-/

namespace Cycbp

universe u

theorem stable_adj_of_oddWalk {V : Type u} [Fintype V] {k : ℕ} (hk : 0 < k) (hk4 : 4 ≤ k)
    (heven : Even k) {S : SimpleGraph V} (hst : step k S = S) (hconn : S.Connected)
    (hcard : k + 1 ≤ Fintype.card V) {c : Fin k → V} (hc : Function.Injective c)
    (hcyc : CycOf hk c S) {x y : V} (hxy : x ≠ y) (w : S.Walk x y) (hw : Odd w.length) :
    S.Adj x y := by
  classical
  obtain ⟨s, hcross, hsz⟩ := stable_bip hk hk4 heven hst hconn hcard hc hcyc
  by_cases hall : ∀ u v, S.Adj u v → s u ≠ s v
  · let C : S.Coloring Bool := SimpleGraph.Coloring.mk s (fun {u v} h => hall u v h)
    have h1 := (C.odd_length_iff_not_congr w).mp hw
    have hne : s x ≠ s y := by
      intro e
      have : C x = s x := rfl
      have : C y = s y := rfl
      simp_all
    exact hcross x y hxy hne
  · push Not at hall
    obtain ⟨z, z', hzz, hs⟩ := hall
    set b := s z with hb
    -- side `!b` is a clique
    have hcl1 : ∀ y y', s y = !b → s y' = !b → y ≠ y' → S.Adj y y' := fun y y' hy hy' hyy =>
      stable_clique_half hk4 heven hst s hcross hsz rfl hs.symm hzz hy hy' hyy
    -- side `!b` has two distinct vertices
    have h2 : 2 ≤ (Finset.univ.filter (fun v => s v = !b)).card := by
      have := hsz (!b); omega
    obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter (fun v => s v = !b)).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    have hadj12 := hcl1 y1 y2 hy1 hy2 hy12
    have hcl2 : ∀ y y', s y = b → s y' = b → y ≠ y' → S.Adj y y' := fun y y' hy hy' hyy =>
      stable_clique_half hk4 heven hst s hcross hsz hy1 hy2 hadj12
        (by rw [hy, Bool.not_not]) (by rw [hy', Bool.not_not]) hyy
    by_cases hsxy : s x = s y
    · cases hbx : s x <;> cases hbb : b
      · exact hcl2 x y (by rw [hbx, hbb]) (by rw [← hsxy, hbx, hbb]) hxy
      · exact hcl1 x y (by rw [hbx, hbb]; rfl) (by rw [← hsxy, hbx, hbb]; rfl) hxy
      · exact hcl1 x y (by rw [hbx, hbb]; rfl) (by rw [← hsxy, hbx, hbb]; rfl) hxy
      · exact hcl2 x y (by rw [hbx, hbb]) (by rw [← hsxy, hbx, hbb]) hxy
    · exact hcross x y hxy hsxy

end Cycbp
