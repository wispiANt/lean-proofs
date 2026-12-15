module

public import FMS1.Cycbp.Close
import all FMS1.Cycbp.Close

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Cycbp/Upper.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-
# The upper bound (stage 6): τ_k(G) ≤ max((k+1)/2, r(n,k)) for every graph on n ≥ k vertices

Paper: `sec_proof.tex`, Proposition "upper bound", with (Comp) of `sec_prelim.tex`. We show that
`G_R = G_{R+1}` for `R = max((k+1)/2, r(n,k))`: an edge `xy` added in round `R+1` has a `k`-path in
`G_R`, which lies in the component `S` of `x` (edges of the process join vertices of one component).
* `|S| = k`: the process on `G[S]` is the process on `G` restricted to `S` (Comp, `comp_lift`), and
  `τ(G[S]) ≤ (k+1)/2 ≤ R` by Proposition "orderk"; so `xy` is already in `G_R`.
* `|S| ≥ k+1`: `G` has a `k`-path in `S` (otherwise nothing is ever added inside `S`), and every
  non-adjacent pair of `S` is joined by round `R` — by Theorem "close pairs" if its distance is
  at most `k-2`, by Theorem "far pairs" otherwise.

Status: see the end of the file.
-/

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false

universe u

variable {V : Type u} {k : ℕ}

/-- A walk of `H` whose edges join `G`-reachable vertices joins `G`-reachable vertices. -/
theorem reach_of_walk {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {a b : V}
    (w : H.Walk a b) : G.Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | cons h w ih => exact (hH _ _ h).trans ih

/-- **(Comp), part 1.** The process never joins two components. -/
theorem reach_proc (G : SimpleGraph V) : ∀ i a b, (proc k G i).Adj a b → G.Reachable a b := by
  intro i
  induction i with
  | zero => intro a b h; exact (show G.Adj a b from h).reachable
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h
    rcases h with h | ⟨-, w, -, -⟩
    · exact ih a b h
    · exact reach_of_walk ih w

theorem pathFn_reach {G H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Reachable a b) {n : ℕ}
    {f : ℕ → V} {x y : V} (hf : IsPathFn H n f x y) : ∀ t, t < n → G.Reachable x (f t) := by
  intro t
  induction t with
  | zero => intro _; rw [hf.start]
  | succ t ih => intro ht; exact (ih (by omega)).trans (hH _ _ (hf.adj t (by omega)))

/-- **(Comp), part 2.** For a set `S` closed under reachability, the process on `G` restricted to
`S` is contained in the process on `G[S]`. -/
theorem comp_lift (G : SimpleGraph V) (S : V → Prop) (hS : ∀ a b, S a → G.Reachable a b → S b) :
    ∀ i (a b : Subtype S), (proc k G i).Adj a b →
      (proc k (G.comap (Function.Embedding.subtype S)) i).Adj a b := by
  intro i
  induction i with
  | zero => intro a b h; exact h
  | succ i ih =>
    intro a b h
    rw [proc_succ] at h ⊢
    rcases h with h | ⟨hne, hp⟩
    · exact Or.inl (ih a b h)
    obtain ⟨f, hf⟩ := hp.exists_isPathFn
    have hfS : ∀ t, t < k → S (f t) := fun t ht =>
      hS _ _ a.2 (pathFn_reach (reach_proc G i) hf t ht)
    classical
    let f' : ℕ → Subtype S := fun t => if h : S (f t) then ⟨f t, h⟩ else a
    have ef : ∀ t, t < k → (f' t).val = f t := fun t ht => by simp only [f', dif_pos (hfS t ht)]
    have hk := hf.pos
    refine Or.inr ⟨fun e => hne (congrArg Subtype.val e), IsPathFn.hasKPath (f := f') ⟨hk, ?_, ?_, ?_, ?_⟩⟩
    · exact Subtype.ext (by rw [ef 0 hk, hf.start])
    · exact Subtype.ext (by rw [ef _ (by omega), hf.stop])
    · intro t ht
      apply ih
      rw [ef t (by omega), ef (t + 1) ht]
      exact hf.adj t ht
    · intro t₁ t₂ h₁ h₂ e
      exact hf.inj _ _ h₁ h₂ (by rw [← ef _ h₁, ← ef _ h₂, e])

open Classical in
/-- **Proposition "upper bound".** For odd `k ≥ 5`, every graph on `n ≥ k` vertices has
`τ_k(G) ≤ max((k+1)/2, r(n,k))`. -/
theorem upper {n : ℕ} (hk5 : 5 ≤ k) (hko : k % 2 = 1) (G : SimpleGraph (Fin n)) :
    runTime k G ≤ max ((k + 1) / 2) (r n k) := by
  set R := max ((k + 1) / 2) (r n k) with hR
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
  have hyR : G.Reachable x y := by
    have := hreachf (k - 1) (by have := hf.pos; omega); rwa [hf.stop] at this
  have hxS : x ∈ S := by rw [← hf.start]; exact hfS 0 hf.pos
  have hyS : y ∈ S := by rw [← hf.stop]; exact hfS _ (by have := hf.pos; omega)
  have hSclosed : ∀ a b, a ∈ S → G.Reachable a b → b ∈ S := fun a b ha hab => by
    rw [hSdef, Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2.trans hab⟩
  let e := Function.Embedding.subtype (fun z => z ∈ S)
  have back : ∀ i (a b : {z // z ∈ S}), (proc k (G.comap e) i).Adj a b → (proc k G i).Adj a b := by
    intro i a b hab
    have hle := proc_le_proc (k := k) (map_comap_le e G) i
    rw [proc_map] at hle
    exact hle ((SimpleGraph.map_adj e _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)
  rcases (by omega : k = S.card ∨ k + 1 ≤ S.card) with hS | hS
  · -- the component has exactly k vertices: Proposition "orderk" and (Comp)
    have hcard : Fintype.card {z // z ∈ S} = k := by rw [Fintype.card_coe]; exact hS.symm
    have hτ := orderk_le hk5 hko (G.comap e) hcard
    have hst := proc_runTime_stable k (G.comap e)
    have e1 := proc_eq_of_stable hst R (by omega)
    have e2 := proc_eq_of_stable hst (R + 1) (by omega)
    have h1 := comp_lift G (fun z => z ∈ S) hSclosed (R + 1) ⟨x, hxS⟩ ⟨y, hyS⟩ hR1
    rw [e2, ← e1] at h1
    exact back R _ _ h1
  · -- the component has at least k+1 vertices
    -- G has a k-path in the component of x
    obtain ⟨q, a, b, hQ, hxa⟩ : ∃ q a b, IsPathFn G k q a b ∧ G.Reachable x a := by
      by_contra hno
      push Not at hno
      -- then nothing is ever added inside S
      have stay : ∀ i (u v : Fin n), u ∈ S → (proc k G i).Adj u v → G.Adj u v := by
        intro i
        induction i with
        | zero => intro u v _ h; exact h
        | succ i ih =>
          intro u v hu h
          rw [proc_succ] at h
          rcases h with h | ⟨-, hp'⟩
          · exact ih u v hu h
          obtain ⟨g, hg⟩ := hp'.exists_isPathFn
          have hgS : ∀ t, t < k → g t ∈ S := fun t ht =>
            hSclosed _ _ hu (pathFn_reach (reach_proc (k := k) G i) hg t ht)
          have hgG : IsPathFn G k g u v :=
            ⟨hg.pos, hg.start, hg.stop, fun t ht => ih _ _ (hgS t (by omega)) (hg.adj t ht), hg.inj⟩
          exact absurd (Finset.mem_filter.mp hu).2 (hno g u v hgG)
      exact hno f x y ⟨hf.pos, hf.start, hf.stop,
        fun t ht => stay R _ _ (hfS t (by omega)) (hf.adj t ht), hf.inj⟩ (Reachable.refl _)
    by_cases hadj : G.Adj x y
    · exact le_proc k G R hadj
    obtain ⟨w, hwp, hwl⟩ := hyR.exists_path_of_dist
    obtain ⟨hP, -⟩ := pathFn_of_walk w hwp
    have hdn : w.length + 1 ≤ n := by
      have := pset_card hP
      have := Finset.card_le_univ (pset (w.length + 1) (fun i => w.getVert i))
      simp only [Fintype.card_fin] at this
      omega
    by_cases hd : w.length + 2 ≤ k
    · have := close_pairs hk5 hko hxy hadj hP hd hQ hxa hS
      exact proc_mono k G (le_max_left _ _) this
    · have := far_pairs hk5 hko hP (by omega)
      refine proc_mono k G (max_le_max le_rfl ?_) this
      exact Nat.clog_mono_right _ (by omega)

end Cycbp
