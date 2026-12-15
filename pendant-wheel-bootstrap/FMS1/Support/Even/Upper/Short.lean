module

public import FMS1.Cycbp.OrderK
import all FMS1.Cycbp.OrderK
public import FMS1.Cycbp.Extract
import all FMS1.Cycbp.Extract
public import FMS1.Cycbp.WalkFn
import all FMS1.Cycbp.WalkFn
public import FMS1.Support.Even.Upper.Structure
import all FMS1.Support.Even.Upper.Structure

/- Ported from github.com/alejlizardi/prove2me-missions (commit 228e0b1), fms1/FMS1/Support/Even/Upper/Short.lean,
   licensed under the Apache License, Version 2.0 (see LICENSE-prove2me).
   Changes: module header and public imports added; adapted to Lean 4.35.0-rc2 and Mathlib v4.35.0-rc2. -/

@[expose] public section

/-!
# Support `evu.short`: pairs joined by a short odd walk (repaired l.986–987)

`G` connected, at least `k+1` vertices, not `C_k`-stable. If `x ≠ y` are joined by an odd walk of length
`≤ L`, then `xy` is an edge of `G_{2 + (k+L+2)²}`.
Route: a `k`-cycle through `x` in `G_2` (Lemma 3.3), the walk, and one extra vertex span a connected
subgraph of `G_2` on at most `k+L+2` vertices; apply `evu.structure` to it and lift (monotonicity).
-/

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

theorem mod_inj {k n₁ n₂ : ℕ} (h : n₁ % k = n₂ % k) (h1 : n₁ ≤ n₂) (h2 : n₂ < n₁ + k) :
    n₁ = n₂ := by
  have hd : k ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' h1).mp h
  have : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem cyc_adj {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {f : ℕ → V} {a b : V}
    (hf : IsPathFn G k f a b) (hab : G.Adj a b) (n : ℕ) :
    G.Adj (f (n % k)) (f ((n + 1) % k)) := by
  have hi : n % k < k := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod n 1 k, Nat.mod_eq_of_lt (show 1 < k by omega)]
  rcases (by omega : n % k + 1 < k ∨ n % k + 1 = k) with h | h
  · rw [Nat.mod_eq_of_lt h]; exact hf.adj _ h
  · rw [h, Nat.mod_self, hf.start, show n % k = k - 1 by omega, hf.stop]; exact hab.symm

/-- Lemma 3.3 idea: from a `k`-cycle (`f` plus the edge `ab` of `G1 ≥ G`) and connectivity, every
vertex `x` is the start of a `k`-vertex path in `G1`. -/
theorem path_from [Fintype V] {G G1 : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hle : G ≤ G1) {f : ℕ → V} {a b : V} (hf : IsPathFn G k f a b) (hab : G1.Adj a b) (x : V) :
    ∃ g : ℕ → V, ∃ z, IsPathFn G1 k g x z := by
  classical
  obtain ⟨wa⟩ := hconn.preconnected x a
  obtain ⟨ℓ, p, u', hp, hu', hoff, -⟩ := landing_of_walk (G := G) Finset.univ (pset k f)
    (mem_pset.mpr ⟨0, hf.pos, hf.start⟩) wa (fun v _ => Finset.mem_univ v)
  rcases le_or_gt k (ℓ + 1) with hkl | hkl
  · exact ⟨p, p (k - 1), ⟨hf.pos, hp.start, rfl, fun t ht => hle (hp.adj t (by omega)),
      fun t₁ t₂ h₁ h₂ e => hp.inj t₁ t₂ (by omega) (by omega) e⟩⟩
  · obtain ⟨j, hj, rfl⟩ := mem_pset.mp hu'
    have hf1 : IsPathFn G1 k f a b := hf.mono hle
    have hpl : p ℓ = f j := by simpa using hp.stop
    let c : ℕ → V := fun n => f (n % k)
    have hcadj : ∀ n, G1.Adj (c n) (c (n + 1)) := cyc_adj hk hf1 hab
    have hcinj : ∀ n₁ n₂, n₁ ≤ n₂ → n₂ < n₁ + k → c n₁ = c n₂ → n₁ = n₂ := fun n₁ n₂ h1 h2 e =>
      mod_inj (hf.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e) h1 h2
    have hcC : ∀ n, c n ∈ pset k f := fun n => mem_pset.mpr ⟨n % k, Nat.mod_lt _ (by omega), rfl⟩
    let g : ℕ → V := fun t => if t ≤ ℓ then p t else c (j + t - ℓ)
    have hg1 : ∀ t, t ≤ ℓ → g t = p t := fun t ht => if_pos ht
    have hg2 : ∀ t, ℓ ≤ t → g t = c (j + t - ℓ) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht'
      · show (if ℓ ≤ ℓ then p ℓ else c (j + ℓ - ℓ)) = f ((j + ℓ - ℓ) % k)
        rw [if_pos le_rfl, Nat.add_sub_cancel, Nat.mod_eq_of_lt hj, hpl]
      · exact if_neg (by omega)
    have key : ∀ s₁ s₂, s₁ < k → s₂ < k → s₁ ≤ s₂ → g s₁ = g s₂ → s₁ = s₂ := by
      intro s₁ s₂ h₁ h₂ hle12 e
      by_cases hs2 : s₂ ≤ ℓ
      · rw [hg1 s₁ (by omega), hg1 s₂ hs2] at e
        exact hp.inj _ _ (by omega) (by omega) e
      by_cases hs1 : s₁ < ℓ
      · rw [hg1 s₁ hs1.le, hg2 s₂ (by omega)] at e
        exact absurd (e ▸ hcC _) (hoff s₁ hs1).2
      · rw [hg2 s₁ (by omega), hg2 s₂ (by omega)] at e
        have := hcinj _ _ (by omega) (by omega) e
        omega
    refine ⟨g, g (k - 1), ⟨by omega, (hg1 0 (Nat.zero_le _)).trans hp.start, rfl, ?_, ?_⟩⟩
    · intro t ht
      rcases lt_or_ge t ℓ with h | h
      · rw [hg1 t h.le, hg1 (t + 1) h]; exact hle (hp.adj t (by omega))
      · rw [hg2 t h, hg2 (t + 1) (by omega), show j + (t + 1) - ℓ = (j + t - ℓ) + 1 by omega]
        exact hcadj _
    · intro t₁ t₂ h₁ h₂ e
      rcases le_total t₁ t₂ with h | h
      · exact key t₁ t₂ h₁ h₂ h e
      · exact (key t₂ t₁ h₂ h₁ h e.symm).symm

/-- A walk inside `M` lifts to the induced graph, with the same length. -/
theorem walk_lift {G' : SimpleGraph V} (M : Finset V) {u v : V} (p : G'.Walk u v) :
    (∀ z ∈ p.support, z ∈ M) → ∀ (hu : u ∈ M) (hv : v ∈ M),
      ∃ q : (G'.comap (Function.Embedding.subtype (· ∈ M))).Walk ⟨u, hu⟩ ⟨v, hv⟩,
        q.length = p.length := by
  induction p with
  | nil => intro _ hu hv; exact ⟨Walk.nil, rfl⟩
  | @cons a b c h p ih =>
    intro hs ha hc
    have hb : b ∈ M := hs b (by simp)
    obtain ⟨q, hq⟩ := ih (fun z hz => hs z (by simp [hz])) hb hc
    exact ⟨Walk.cons (show (G'.comap (Function.Embedding.subtype (· ∈ M))).Adj ⟨a, ha⟩ ⟨b, hb⟩
      from h) q, by rw [Walk.length_cons, Walk.length_cons, hq]⟩

/-- Every vertex of a walk inside `M` is reachable from its start in the induced graph. -/
theorem walk_reach {G' : SimpleGraph V} (M : Finset V) {u v : V} (p : G'.Walk u v) :
    (∀ z ∈ p.support, z ∈ M) → ∀ (hu : u ∈ M) (z : V) (hz : z ∈ M), z ∈ p.support →
      (G'.comap (Function.Embedding.subtype (· ∈ M))).Reachable ⟨u, hu⟩ ⟨z, hz⟩ := by
  induction p with
  | nil =>
    intro _ hu z hz hzs
    rw [Walk.support_nil, List.mem_singleton] at hzs
    subst hzs
    exact Reachable.refl _
  | @cons a b c h p ih =>
    intro hs ha z hz hzs
    have hb : b ∈ M := hs b (by simp)
    rw [Walk.support_cons, List.mem_cons] at hzs
    rcases hzs with rfl | hzs
    · exact Reachable.refl _
    · exact (Adj.reachable (show (G'.comap (Function.Embedding.subtype (· ∈ M))).Adj
        ⟨a, ha⟩ ⟨b, hb⟩ from h)).trans (ih (fun z hz => hs z (by simp [hz])) hb z hz hzs)

theorem pathFn_reach_ind {G' : SimpleGraph V} (M : Finset V) {n : ℕ} {g : ℕ → V} {u v : V}
    (hg : IsPathFn G' n g u v) (hgM : ∀ t, t < n → g t ∈ M) (hu : u ∈ M) :
    ∀ t (ht : t < n), (G'.comap (Function.Embedding.subtype (· ∈ M))).Reachable ⟨u, hu⟩
      ⟨g t, hgM t ht⟩ := by
  intro t
  induction t with
  | zero =>
    intro ht
    rw [show (⟨g 0, hgM 0 ht⟩ : {z // z ∈ M}) = ⟨u, hu⟩ from Subtype.ext hg.start]
  | succ t ih =>
    intro ht
    exact (ih (by omega)).trans (Adj.reachable
      (show (G'.comap (Function.Embedding.subtype (· ∈ M))).Adj ⟨g t, hgM t (by omega)⟩
        ⟨g (t + 1), hgM (t + 1) ht⟩ from hg.adj t ht))

theorem pathFn_lift {G' : SimpleGraph V} (M : Finset V) {n : ℕ} {g : ℕ → V} {u v : V}
    (hg : IsPathFn G' n g u v) (hgM : ∀ t, t < n → g t ∈ M) (hu : u ∈ M) (hv : v ∈ M) :
    ∃ g' : ℕ → {z // z ∈ M},
      IsPathFn (G'.comap (Function.Embedding.subtype (· ∈ M))) n g' ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  let g' : ℕ → {z // z ∈ M} := fun t => if h : g t ∈ M then ⟨g t, h⟩ else ⟨u, hu⟩
  have ef : ∀ t, t < n → (g' t).val = g t := fun t ht => by simp only [g', dif_pos (hgM t ht)]
  have hn := hg.pos
  refine ⟨g', ⟨hn, Subtype.ext (by rw [ef 0 hn, hg.start]),
    Subtype.ext (by rw [ef _ (by omega), hg.stop]), ?_, ?_⟩⟩
  · intro t ht
    show G'.Adj (g' t).val (g' (t + 1)).val
    rw [ef t (by omega), ef (t + 1) ht]
    exact hg.adj t ht
  · intro t₁ t₂ h₁ h₂ e
    exact hg.inj _ _ h₁ h₂ (by rw [← ef _ h₁, ← ef _ h₂, e])

theorem back_adj (G' : SimpleGraph V) (M : Finset V) (k i : ℕ) {a b : {z // z ∈ M}}
    (h : (proc k (G'.comap (Function.Embedding.subtype (· ∈ M))) i).Adj a b) :
    (proc k G' i).Adj a.val b.val := by
  have hle := proc_le_proc (k := k) (map_comap_le (Function.Embedding.subtype (· ∈ M)) G') i
  rw [proc_map] at hle
  exact hle ((SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩)

theorem extend [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ}
    (hcard : k + 1 ≤ Fintype.card V) (M0 : Finset V) (hM0 : k ≤ M0.card) {x : V} (hx : x ∈ M0) :
    ∃ M : Finset V, M0 ⊆ M ∧ M.card ≤ M0.card + 1 ∧ k + 1 ≤ M.card ∧
      ∀ m ∈ M, m ∈ M0 ∨ ∃ c ∈ M0, G.Adj c m := by
  classical
  by_cases h : k + 1 ≤ M0.card
  · exact ⟨M0, subset_rfl, by omega, h, fun m hm => Or.inl hm⟩
  · have : ∃ v, v ∉ M0 := by
      by_contra hno
      push Not at hno
      have : M0 = Finset.univ := Finset.eq_univ_of_forall hno
      rw [this, Finset.card_univ] at h
      omega
    obtain ⟨v, hv⟩ := this
    obtain ⟨wv⟩ := hconn.preconnected x v
    obtain ⟨c, z, hc, hz, hcz⟩ := exit_edge (M0 : Set V) wv (Finset.mem_coe.mpr hx)
      (fun e => hv (Finset.mem_coe.mp e))
    have hz' : z ∉ M0 := fun e => hz (Finset.mem_coe.mpr e)
    have hcard' : (insert z M0).card = M0.card + 1 := Finset.card_insert_of_notMem hz'
    refine ⟨insert z M0, Finset.subset_insert _ _, by omega, by omega, ?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact Or.inr ⟨c, Finset.mem_coe.mp hc, hcz⟩
    · exact Or.inl hm

end ShortAux

open ShortAux in
theorem adj_of_short_oddWalk {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : k + 1 ≤ Fintype.card V)
    (hτ : 0 < runTime k G) {x y : V} (hxy : x ≠ y) (w : G.Walk x y) (hw : Odd w.length)
    {L : ℕ} (hL : w.length ≤ L) :
    (proc k G (2 + (k + L + 2) ^ 2)).Adj x y := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hGG1 : G ≤ proc k G 1 := le_proc k G 1
  have hG1G2 : proc k G 1 ≤ proc k G 2 := proc_mono k G (by norm_num)
  have hGG2 : G ≤ proc k G 2 := hGG1.trans hG1G2
  -- an edge added in round 1
  obtain ⟨a, b, hab1, hnab⟩ : ∃ a b, (proc k G 1).Adj a b ∧ ¬ G.Adj a b := by
    by_contra hno
    push Not at hno
    have : proc k G 0 = proc k G (0 + 1) :=
      le_antisymm (proc_mono k G (Nat.zero_le 1)) (fun a b h => hno a b h)
    have := runTime_le this
    omega
  have hab' := hab1
  rw [show (1 : ℕ) = 0 + 1 from rfl, proc_succ, proc_zero] at hab'
  rcases hab' with h | ⟨-, hp⟩
  · exact absurd h hnab
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  obtain ⟨g, z, hg⟩ := path_from hk2 hconn hGG1 hf hab1 x
  have hg2 : IsPathFn (proc k G 2) k g x z := hg.mono hG1G2
  have hxz : (proc k G 2).Adj x z := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, proc_succ]
    refine Or.inr ⟨fun e => ?_, hg.hasKPath⟩
    have := hg.inj 0 (k - 1) (by omega) (by omega) (by rw [hg.start, hg.stop, e])
    omega
  -- the vertex set
  set M0 := w.support.toFinset ∪ pset k g with hM0
  have hM0k : k ≤ M0.card :=
    (pset_card hg).symm.le.trans (Finset.card_le_card Finset.subset_union_right)
  have hM0c : M0.card ≤ L + 1 + k := by
    have h1 : M0.card ≤ _ := Finset.card_union_le w.support.toFinset (pset k g)
    have h2 : w.support.toFinset.card ≤ w.length + 1 := by
      have := List.toFinset_card_le w.support
      rwa [Walk.length_support] at this
    have h3 := pset_card_le k g
    omega
  have hxM0 : x ∈ M0 := Finset.mem_union_left _ (List.mem_toFinset.mpr w.start_mem_support)
  obtain ⟨M, hsub, hMc, hMk, hMgen⟩ := extend hconn hcard M0 hM0k hxM0
  have hxM : x ∈ M := hsub hxM0
  have hyM : y ∈ M := hsub (Finset.mem_union_left _ (List.mem_toFinset.mpr w.end_mem_support))
  have hzM : z ∈ M :=
    hsub (Finset.mem_union_right _ (mem_pset.mpr ⟨k - 1, by omega, hg.stop⟩))
  have hwM : ∀ v ∈ (w.mapLe hGG2).support, v ∈ M := fun v hv => by
    rw [Walk.support_mapLe_eq_support] at hv
    exact hsub (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  have hgM : ∀ t, t < k → g t ∈ M :=
    fun t ht => hsub (Finset.mem_union_right _ (mem_pset.mpr ⟨t, ht, rfl⟩))
  set H := (proc k G 2).comap (Function.Embedding.subtype (· ∈ M)) with hH
  have h0 : ∀ m (hm : m ∈ M), m ∈ M0 → H.Reachable ⟨x, hxM⟩ ⟨m, hm⟩ := by
    intro m hm hm0
    rcases Finset.mem_union.mp hm0 with h | h
    · exact walk_reach M (w.mapLe hGG2) hwM hxM m hm
        (by rw [Walk.support_mapLe_eq_support]; exact List.mem_toFinset.mp h)
    · obtain ⟨t, ht, rfl⟩ := mem_pset.mp h
      exact pathFn_reach_ind M hg2 hgM hxM t ht
  have hreach : ∀ m (hm : m ∈ M), H.Reachable ⟨x, hxM⟩ ⟨m, hm⟩ := by
    intro m hm
    rcases hMgen m hm with h | ⟨c, hc, hcm⟩
    · exact h0 m hm h
    · exact (h0 c (hsub hc) hc).trans
        (Adj.reachable (show H.Adj ⟨c, hsub hc⟩ ⟨m, hm⟩ from hGG2 hcm))
  have hHconn : H.Connected :=
    (connected_iff_exists_forall_reachable H).mpr ⟨⟨x, hxM⟩, fun ⟨m, hm⟩ => hreach m hm⟩
  have hcardM : k + 1 ≤ Fintype.card {z // z ∈ M} := by rw [Fintype.card_coe]; exact hMk
  obtain ⟨g', hg'⟩ := pathFn_lift M hg2 hgM hxM hzM
  obtain ⟨w', hw'⟩ := walk_lift M (w.mapLe hGG2) hwM hxM hyM
  have hodd : Odd w'.length := by rw [hw', Walk.length_mapLe]; exact hw
  have hxyH : (⟨x, hxM⟩ : {z // z ∈ M}) ≠ ⟨y, hyM⟩ := fun e => hxy (congrArg Subtype.val e)
  have key := adj_of_oddWalk_cycle hk heven hHconn hcardM hg'
    (show H.Adj ⟨x, hxM⟩ ⟨z, hzM⟩ from hxz) hxyH w' hodd
  have key2 := back_adj (proc k G 2) M k _ key
  rw [proc_proc] at key2
  refine proc_mono k G ?_ key2
  rw [Fintype.card_coe]
  have hMb : M.card ≤ k + L + 2 := by omega
  have := Nat.pow_le_pow_left hMb 2
  omega

end Cycbp
