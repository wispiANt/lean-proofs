module

public import Papers.arxiv_2604_25829.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

@[expose] public section

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Hilal Hama Karim, "Induced
   planar Turán numbers", arXiv:2604.25829, https://arxiv.org/abs/2604.25829. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Adapted from Google DeepMind formal-papers-2026 (704d409),
   P5TriangulationDegrees.lean, Apache-2.0. Count exceptional darts
   for arbitrary two-connected graphs and localize triangularity. -/

open Equiv Equiv.Perm SimpleGraph TauCeti
namespace PlanarTuran
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def bad (P : G.PlanarRotation) : Finset G.Dart := by
  classical
  exact Finset.univ.filter fun d => Function.minimalPeriod P.facePerm d ≠ 3

theorem rotation (hpl : G.IsTopologicallyPlanar) (h2 : G.IsVertexConnected 2)
    (hdeg3 : ∀ v, 3 ≤ G.degree v) :
    ∃ P : G.PlanarRotation, (bad P).card + 4 * G.edgeSet.ncard + 24 ≤ 12 * Nat.card V := by
  classical
  have hW : G.IsWagnerPlanar := (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hpl
  obtain ⟨P⟩ := hW.hasPlanarRotation_of_isVertexConnected_two h2
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg3 v; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  have htwo_nbr : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ := fun v ↦ by
    have hlt : 1 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]; have := hdeg3 v; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hlt
    exact ⟨w₁, w₂, hne, (G.mem_neighborFinset v w₁).mp hw₁, (G.mem_neighborFinset v w₂).mp hw₂⟩
  have hmin3 : ∀ d : G.Dart, 3 ≤ Function.minimalPeriod P.facePerm d := by
    intro d
    set m := Function.minimalPeriod P.facePerm d
    have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
      (P.facePerm.injective.mem_periodicPts d)
    have hfix : (P.facePerm ^ m) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
    by_contra hlt
    push Not at hlt
    have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with hm | hm
    · rw [hm] at hfix
      simp only [pow_one, PlanarRotation.facePerm_apply] at hfix
      have h1 : (P.rot d).snd = d.fst := by
        have := congrArg (fun x : G.Dart ↦ x.fst) hfix; simpa using this
      have hadj := (P.rot d).adj
      rw [P.fst_rot d, h1] at hadj
      exact G.loopless.irrefl d.fst hadj
    · rw [hm] at hfix
      simp only [pow_two, Perm.mul_apply, PlanarRotation.facePerm_apply] at hfix
      have hrot2 : P.rot (P.rot d).symm = d.symm := by
        have := congrArg Dart.symm hfix; simpa using this
      have hfst_eq : (P.rot d).snd = d.snd := by
        have h1 := congrArg (fun x : G.Dart ↦ x.fst) hrot2
        rw [P.fst_rot] at h1
        simpa using h1
      have hrotd : P.rot d = d := by
        apply Dart.ext; apply Prod.ext
        · exact P.fst_rot d
        · exact hfst_eq
      obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := htwo_nbr d.fst
      let d₁ : G.Dart := ⟨(d.fst, w₁), hw₁⟩
      let d₂ : G.Dart := ⟨(d.fst, w₂), hw₂⟩
      have hinvd : P.rot⁻¹ d = d :=
        P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hrotd])
      have hfix_pow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
        induction k using Int.induction_on with
        | zero => simp
        | succ k ih => rw [zpow_add_one, Perm.mul_apply, hrotd, ih]
        | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinvd, ih]
      obtain ⟨k₁, hk₁⟩ := P.sameCycle_of_fst_eq d d₁ rfl
      obtain ⟨k₂, hk₂⟩ := P.sameCycle_of_fst_eq d d₂ rfl
      rw [hfix_pow k₁] at hk₁
      rw [hfix_pow k₂] at hk₂
      exact hne (congrArg (fun x : G.Dart ↦ x.snd) (hk₁.symm.trans hk₂))
  have heu := P.euler_formula hnoiso
  rw [← Nat.card_eq_fintype_card] at heu
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  have hfiber_ge : ∀ d : G.Dart,
      Function.minimalPeriod P.facePerm d ≤
        (Finset.univ.filter fun x : G.Dart ↦
          Quotient.mk (SameCycle.setoid P.facePerm) x = ⟦d⟧).card := by
    intro d
    set m := Function.minimalPeriod P.facePerm d
    have hinj : Function.Injective (fun i : Fin m ↦ (P.facePerm ^ i.1) d) := by
      intro i j hij
      apply Fin.ext
      exact Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
        (by simpa only [Perm.coe_pow] using hij)
    let img : Finset G.Dart := Finset.univ.image (fun i : Fin m ↦ (P.facePerm ^ i.1) d)
    have hsub : img ⊆ Finset.univ.filter (fun x : G.Dart ↦
        Quotient.mk (SameCycle.setoid P.facePerm) x = ⟦d⟧) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound ?_⟩
      exact Perm.SameCycle.symm ⟨i.1, by rw [zpow_natCast]⟩
    have hcard_img : img.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (SameCycle.setoid P.facePerm)) (s := Finset.univ) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have hforb : orbitCount P.facePerm =
      Fintype.card (Quotient (SameCycle.setoid P.facePerm)) := by
    rw [orbitCount_def, Nat.card_eq_fintype_card]
  have hdart_card : Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  let f := Quotient.mk (SameCycle.setoid P.facePerm)
  have hb := Finset.card_eq_sum_card_fiberwise (f := f) (s := bad P) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _
  have key : ∑ q, (((bad P).filter fun x => f x = q).card + 12) ≤
      ∑ q, 4 * (Finset.univ.filter fun x => f x = q).card := by
    refine Finset.sum_le_sum fun q _ => ?_
    have sub := Finset.card_le_card (Finset.filter_subset_filter
      (fun x => f x = q) (Finset.subset_univ (bad P)))
    by_cases h : ((bad P).filter fun x => f x = q).Nonempty
    · obtain ⟨d,hd⟩ := h
      obtain ⟨hdd,rfl⟩ := Finset.mem_filter.mp hd
      have hne : Function.minimalPeriod P.facePerm d ≠ 3 := (Finset.mem_filter.mp hdd).2
      have hl : 4 ≤ (Finset.univ.filter fun x => f x = f d).card :=
        (show 4 ≤ Function.minimalPeriod P.facePerm d by have := hmin3 d; omega).trans (hfiber_ge d)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      obtain ⟨d,rfl⟩ := Quotient.exists_rep q
      exact show 12 ≤ 4 * _ from Nat.mul_le_mul_left 4 ((hmin3 d).trans (hfiber_ge d))
  rw [Finset.sum_add_distrib, ← hb, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.mul_sum] at key
  rw [Finset.card_univ,hdart_card] at hsum
  rw [← hsum] at key
  exact ⟨P,by omega⟩

theorem localOrder {P : G.PlanarRotation}
    {u : V} (hu : 1 ≤ G.degree u) :
    ∃ v : Fin (G.degree u) → V, Function.Injective v ∧ G.neighborSet u = Set.range v ∧
      ∀ i : Fin (G.degree u), G.Adj (v i) (v ⟨(i.1 + 1) % G.degree u, Nat.mod_lt _ hu⟩) ∨
        ∃ d ∈ bad P, d.fst = u ∧ d.snd = v i := by
  classical
  have hpos_deg : 0 < (G.neighborFinset u).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos_deg
  let d₀ : G.Dart := ⟨(u, w₀), (G.mem_neighborFinset u w₀).mp hw₀⟩
  let m := Function.minimalPeriod P.rot d₀
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.rot.injective.mem_periodicPts d₀)
  have hrot_fst : ∀ r : ℕ, ((P.rot ^ r) d₀).fst = u := fun r ↦ by
    simpa [zpow_natCast] using P.fst_rot_zpow (r : ℤ) d₀
  let φ : Fin m → G.neighborFinset u := fun i ↦
    ⟨((P.rot ^ i.1) d₀).snd,
      (G.mem_neighborFinset u _).mpr ((hrot_fst i.1) ▸ ((P.rot ^ i.1) d₀).adj)⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have hsnd : ((P.rot ^ i.1) d₀).snd = ((P.rot ^ j.1) d₀).snd := congrArg Subtype.val hij
    have hd : (P.rot ^ i.1) d₀ = (P.rot ^ j.1) d₀ := by
      apply Dart.ext; apply Prod.ext
      · exact (hrot_fst i.1).trans (hrot_fst j.1).symm
      · exact hsnd
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2
      (by simpa only [Perm.coe_pow] using hd))
  have hφ_surj : Function.Surjective φ := by
    intro ⟨w, hw⟩
    let d : G.Dart := ⟨(u, w), (G.mem_neighborFinset u w).mp hw⟩
    obtain ⟨r, hr⟩ := (P.sameCycle_of_fst_eq d₀ d rfl).exists_nat_pow_eq
    refine ⟨⟨r % m, Nat.mod_lt r hm_pos⟩, Subtype.ext ?_⟩
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₀) (n := r)
    simp only [← Perm.coe_pow] at hmod
    exact congrArg (fun x : G.Dart ↦ x.snd) (hmod.trans hr)
  have hm_eq : m = G.degree u := by
    rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe,
      ← Fintype.card_of_bijective ⟨hφ_inj, hφ_surj⟩, Fintype.card_fin]
  let v : Fin (G.degree u) → V := fun i ↦ (φ ⟨i.1, hm_eq.symm ▸ i.2⟩).1
  have hv_inj : Function.Injective v := fun i j hij ↦
    Fin.ext (congrArg (fun x : Fin m ↦ x.1) (hφ_inj (Subtype.ext hij)))
  have hv_range : G.neighborSet u = Set.range v := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := hφ_surj ⟨t, (G.mem_neighborFinset u t).mpr ((mem_neighborSet _ _ _).mp ht)⟩
      exact ⟨⟨i.1, hm_eq ▸ i.2⟩, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (mem_neighborSet _ _ _).mpr ((G.mem_neighborFinset u _).mp (φ _).2)
  refine ⟨v, hv_inj, hv_range, fun i ↦ ?_⟩
  let d : G.Dart := (P.rot ^ i.1) d₀
  by_cases htri : Function.minimalPeriod P.facePerm d = 3
  case neg => exact .inr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,htri⟩,hrot_fst _,rfl⟩
  left
  have hnext : (P.rot ^ ((i.1 + 1) % G.degree u)) d₀ = P.rot d := by
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₀) (n := i.1 + 1)
    simp only [← Perm.coe_pow] at hmod
    have hidx : (i.1 + 1) % G.degree u = (i.1 + 1) % m := congrArg ((i.1 + 1) % ·) hm_eq.symm
    change (P.rot ^ ((i.1 + 1) % G.degree u)) d₀ = P.rot ((P.rot ^ i.1) d₀)
    rw [hidx, hmod, pow_succ', Perm.mul_apply]
  change G.Adj d.snd ((P.rot ^ ((i.1 + 1) % G.degree u)) d₀).snd
  rw [hnext]
  set d₁ := P.facePerm d
  set d₂ := P.facePerm d₁
  have h3 : (P.facePerm ^ 3) d = d := by
    have := Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
    rw [htri] at this
    simpa only [Perm.coe_pow] using this
  have hd₃ : P.facePerm d₂ = d := by
    simpa [d₁, d₂, pow_succ, Perm.mul_apply] using h3
  have hfst₂ : d₂.fst = d.snd := by
    have h := P.facePerm_snd d₂
    rw [hd₃] at h
    exact h.symm
  have hsnd₂ : d₂.snd = (P.rot d).snd := by
    have h := P.facePerm_snd d₁
    rw [PlanarRotation.facePerm_apply] at h
    exact h
  rw [← hfst₂, ← hsnd₂]
  exact d₂.adj
end PlanarTuran
