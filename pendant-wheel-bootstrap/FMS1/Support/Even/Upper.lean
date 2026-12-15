module

public import FMS1.Cycbp.Basic
import all FMS1.Cycbp.Basic
public import FMS1.Cycbp.Upper
import all FMS1.Cycbp.Upper
public import FMS1.Cycbp.Embed
import all FMS1.Cycbp.Embed
public import FMS1.Cycbp.ChordBase
import all FMS1.Cycbp.ChordBase
public import FMS1.Support.Even.RE
import all FMS1.Support.Even.RE
public import FMS1.Support.Even.Upper.FarBip
import all FMS1.Support.Even.Upper.FarBip
public import FMS1.Support.Even.Upper.NonBip
import all FMS1.Support.Even.Upper.NonBip
public import FMS1.Support.Even.Upper.BipPres
import all FMS1.Support.Even.Upper.BipPres
public import FMS1.Support.Even.Upper.Small
import all FMS1.Support.Even.Upper.Small

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `ev.upper`: upper bound of the even case of Theorem 1.2

For even `k ≥ 4` and `n` large, every graph on `Fin n` has running time at most `rE n k`
(paper: Theorem 4.2(ii),(iii), Lemma 3.2, Obs. 3.1/(3.1); Section 6).
-/

namespace Cycbp

open SimpleGraph

theorem runTime_le_rE (k : ℕ) (hk : 4 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n), runTime k G ≤ rE n k := by
  classical
  obtain ⟨N2, hN2⟩ := adj_rE_bip k hk heven
  obtain ⟨N3, hN3⟩ := adj_rE_nonbip k hk heven
  refine ⟨max ((k - 1) ^ (k.choose 2) + 5) (max N2 N3), ?_⟩
  intro n hn G
  have hn0 : (k - 1) ^ (k.choose 2) + 5 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set R := rE n k with hRdef
  -- the crude bound C(k,2) < R
  have hT0 : k.choose 2 < R := by
    rw [hRdef, rE, Nat.lt_clog_iff_pow_lt (by omega)]
    have h1 : 5 * k ≤ k ^ 2 + 4 := by nlinarith
    omega
  apply runTime_le
  apply le_antisymm (proc_mono k G (Nat.le_succ R))
  intro x y h
  have hR1 := h
  rw [proc_succ] at h
  rcases h with h | ⟨hxy, hp⟩
  · exact h
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  set S := Finset.univ.filter (G.Reachable x) with hSdef
  have hreachf := pathFn_reach (reach_proc (k := k) G R) hf
  have hfS : ∀ t, t < k → f t ∈ S := fun t ht => by
    rw [hSdef, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hreachf t ht⟩
  have hSk : k ≤ S.card := by
    rw [← pset_card hf]
    exact Finset.card_le_card (fun z hz => by obtain ⟨t, ht, rfl⟩ := mem_pset.mp hz; exact hfS t ht)
  have hxS : x ∈ S := by rw [← hf.start]; exact hfS 0 hf.pos
  have hyS : y ∈ S := by rw [← hf.stop]; exact hfS _ (by have := hf.pos; omega)
  have hSclosed : ∀ a b, a ∈ S → G.Reachable a b → b ∈ S := fun a b ha hab => by
    rw [hSdef, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2.trans hab⟩
  let e := Function.Embedding.subtype (fun z => z ∈ S)
  set H := G.comap e with hHdef
  have back : ∀ i (a b : {z // z ∈ S}), (proc k H i).Adj a b → (proc k G i).Adj a b := by
    intro i a b hab
    have hle := proc_le_proc (k := k) (map_comap_le e G) i
    rw [proc_map] at hle
    exact hle ((SimpleGraph.map_adj e _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
  have h1 : (proc k H (R + 1)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ :=
    comp_lift G (fun z => z ∈ S) hSclosed (R + 1) ⟨x, hxS⟩ ⟨y, hyS⟩ hR1
  suffices hH : (proc k H R).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from back R _ _ hH
  by_contra hno
  have hne : proc k H R ≠ proc k H (R + 1) := fun heq => hno (by rw [heq]; exact h1)
  have hlt : R < runTime k H := lt_runTime hne
  have hcard : Fintype.card {z // z ∈ S} = S.card := Fintype.card_coe S
  have hcardn : Fintype.card {z // z ∈ S} ≤ n := by
    rw [hcard]
    have := Finset.card_le_univ S
    simpa using this
  rcases (by omega : S.card ≤ k ∨ k + 1 ≤ S.card) with hS | hS
  · -- small component: crude bound
    have hsm := runTime_le_choose k H
    rw [hcard] at hsm
    have := Nat.choose_le_choose 2 hS
    omega
  · -- large component
    have hS' : k + 1 ≤ Fintype.card {z // z ∈ S} := by rw [hcard]; exact hS
    have lift : ∀ (a b : Fin n) (w : G.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
        H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | nil => intro ha hb; exact Reachable.refl _
      | cons hadj w ih =>
        intro ha hb
        have hc := hSclosed _ _ ha hadj.reachable
        exact (Adj.reachable (show H.Adj ⟨_, ha⟩ ⟨_, hc⟩ from hadj)).trans (ih hc hb)
    have hconn : H.Connected := by
      haveI : Nonempty {z // z ∈ S} := ⟨⟨x, hxS⟩⟩
      refine ⟨fun u v => ?_⟩
      have hu : G.Reachable x u.1 := (Finset.mem_filter.mp u.2).2
      have hv : G.Reachable x v.1 := (Finset.mem_filter.mp v.2).2
      obtain ⟨wu⟩ := hu
      obtain ⟨wv⟩ := hv
      exact (lift _ _ wu hxS u.2).symm.trans (lift _ _ wv hxS v.2)
    have hpos : 0 < runTime k H := by omega
    by_cases hcol : H.Colorable 2
    · obtain ⟨c2⟩ := hcol
      let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv c2
      have hc := proc_coloring heven c (R + 1) _ _ h1
      exact hno (hN2 n hn2 {z // z ∈ S} H hcardn hconn hS' hpos c _ _ hc)
    · exact hno (hN3 n hn3 {z // z ∈ S} H hcardn hconn hS' hpos hcol _ _
        (fun heq => hxy (congrArg Subtype.val heq)))

end Cycbp
