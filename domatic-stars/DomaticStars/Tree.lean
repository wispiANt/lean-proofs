module

public import DomaticStars.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic

@[expose] public section

/-! # Trees of diameter at most three are induced subgraphs of double stars -/

namespace DomaticStars
open SimpleGraph

variable {W : Type*} {H : SimpleGraph W}

lemma walk_eq (hH : H.IsAcyclic) {x y : W} {p q : H.Walk x y} (hp : p.IsPath) (hq : q.IsPath) :
    p = q :=
  congrArg Subtype.val ((hH.subsingleton_path x y).elim ⟨p, hp⟩ ⟨q, hq⟩)

/-- In a tree of diameter at most three every path has length at most three. -/
lemma path_length_le [Finite W] (hH : H.IsTree) (hd : H.diam ≤ 3) {x y : W} (p : H.Walk x y)
    (hp : p.IsPath) : p.length ≤ 3 := by
  have : Nonempty W := ⟨x⟩
  obtain ⟨q, hq, hql⟩ := (hH.connected x y).exists_path_of_dist
  rw [walk_eq hH.isAcyclic hp hq, hql]
  exact (dist_le_diam (connected_iff_ediam_ne_top.1 hH.connected)).trans hd

lemma near_of_avoids [Finite W] [DecidableEq W] (hH : H.IsTree) (hd : H.diam ≤ 3) {b c d x : W}
    (hbc : H.Adj b c) (hcd : H.Adj c d) (hdb : d ≠ b) (q : H.Walk x b) (hq : q.IsPath)
    (hc : c ∉ q.support) : x = b ∨ H.Adj b x := by
  have hd' : d ∉ q.support := by
    intro h
    have h1 : (q.dropUntil d h).IsPath := hq.dropUntil h
    have h2 : (Walk.cons hcd.symm (Walk.cons hbc.symm Walk.nil)).IsPath := by
      simp [Walk.cons_isPath_iff, hdb, hcd.ne', hbc.ne']
    have h3 := walk_eq hH.isAcyclic h1 h2
    apply hc
    refine q.support_dropUntil_subset_support h ?_
    rw [h3]; simp
  have h1 : (q.concat hbc).IsPath := hq.concat hc hbc
  have h2 : ((q.concat hbc).concat hcd).IsPath := by
    refine h1.concat ?_ hcd
    rw [Walk.support_concat]
    simp [hd', hcd.ne']
  have h3 := path_length_le hH hd _ h2
  simp only [Walk.length_concat] at h3
  rcases Nat.lt_or_ge q.length 1 with h | h
  · exact Or.inl (Walk.eq_of_length_eq_zero (p := q) (by omega))
  · exact Or.inr (Walk.adj_of_length_eq_one (p := q) (by omega)).symm

/-- A nontrivial tree of diameter at most three has a dominating edge. -/
lemma exists_dominating_edge [Finite W] [Nontrivial W] (hH : H.IsTree) (hd : H.diam ≤ 3) :
    ∃ b c, H.Adj b c ∧ ∀ x, x = b ∨ x = c ∨ H.Adj b x ∨ H.Adj c x := by
  classical
  by_cases hq : ∃ a b c d, H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ a ≠ c ∧ d ≠ b
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hac, hdb⟩ := hq
    refine ⟨b, c, hbc, fun x => ?_⟩
    obtain ⟨p, hp, -⟩ := (hH.connected x b).exists_path_of_dist
    by_cases hc : c ∈ p.support
    · have := near_of_avoids hH hd hbc.symm hab.symm hac (p.takeUntil c hc) (hp.takeUntil hc)
        (Walk.endpoint_notMem_support_takeUntil hp hc hbc.ne)
      tauto
    · have := near_of_avoids hH hd hbc hcd hdb p hp hc
      tauto
  · have star : ∀ b c, H.Adj b c → (∀ d, H.Adj c d → d = b) → ∀ x, x = b ∨ H.Adj b x := by
      intro b c hbc hc x
      obtain ⟨p⟩ := hH.connected x b
      induction p with
      | nil => exact Or.inl rfl
      | @cons u v w huv p ih =>
        rcases ih hbc hc with rfl | h
        · exact Or.inr huv.symm
        · by_cases hub : u = w
          · exact Or.inl hub
          · exfalso
            by_cases hvc : v = c
            · subst hvc; exact hub (hc u huv.symm)
            · exact hq ⟨c, w, v, u, hbc.symm, h, huv.symm, Ne.symm hvc, hub⟩
    obtain ⟨b⟩ := hH.connected.nonempty
    obtain ⟨c, hbc⟩ := hH.connected.preconnected.exists_adj_of_nontrivial b
    by_cases hc : ∀ d, H.Adj c d → d = b
    · exact ⟨b, c, hbc, fun x => by have := star b c hbc hc x; tauto⟩
    · push Not at hc
      obtain ⟨d, hcd, hdb⟩ := hc
      refine ⟨b, c, hbc, fun x => ?_⟩
      have := star c b hbc.symm (fun a hba => by
        by_contra hac
        exact hq ⟨a, b, c, d, hba.symm, hbc, hcd, hac, hdb⟩) x
      tauto

/-- **Trees of diameter at most three embed in double stars** as induced subgraphs. -/
theorem exists_embedding_doubleStar [Fintype W] (hH : H.IsTree) (hd : H.diam ≤ 3) :
    Nonempty (H ↪g doubleStar (Fintype.card W)) := by
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · refine ⟨⟨⟨fun _ => (true, none), fun a b _ => Subsingleton.elim a b⟩, fun {a b} => ?_⟩⟩
    rw [Subsingleton.elim a b]
    exact iff_of_false (doubleStar _).irrefl H.irrefl
  obtain ⟨b, c, hbc, hdom⟩ := exists_dominating_edge hH hd
  have hac := hH.isAcyclic
  -- the only path from `b` to `c` is the edge
  have huniq : ∀ p : H.Walk b c, p.IsPath → p.length = 1 := by
    intro p hp
    have h1 : (Walk.cons hbc Walk.nil).IsPath := by simp [hbc.ne]
    rw [walk_eq hac hp h1]; simp
  have tri : ∀ {x}, H.Adj b x → H.Adj c x → False := by
    intro x h1 h2
    have := huniq (Walk.cons h1 (Walk.cons h2.symm Walk.nil))
      (by simp [Walk.cons_isPath_iff, h1.ne, hbc.ne, h2.ne'])
    simp at this
  have quad : ∀ {x y}, H.Adj b x → H.Adj c y → x ≠ c → y ≠ b → H.Adj x y → False := by
    intro x y h1 h2 hxc hyb h3
    have := huniq (Walk.cons h1 (Walk.cons h3 (Walk.cons h2.symm Walk.nil)))
      (by simp [Walk.cons_isPath_iff, h1.ne, hbc.ne, h2.ne', h3.ne, hxc, hyb.symm])
    simp at this
  let e := Fintype.equivFin W
  let g : W → Bool × Option (Fin (Fintype.card W)) := fun x =>
    if x = b then (true, none) else if x = c then (false, none)
    else if H.Adj b x then (true, some (e x)) else (false, some (e x))
  have gb : g b = (true, none) := by simp [g]
  have gc : g c = (false, none) := by simp [g, hbc.ne']
  have g1 : ∀ x, x ≠ b → x ≠ c → H.Adj b x → g x = (true, some (e x)) := by
    intro x h1 h2 h3; simp [g, h1, h2, h3]
  have g2 : ∀ x, x ≠ b → x ≠ c → ¬ H.Adj b x → g x = (false, some (e x)) := by
    intro x h1 h2 h3; simp [g, h1, h2, h3]
  have hcase : ∀ x, x = b ∨ x = c ∨ (x ≠ b ∧ x ≠ c ∧ H.Adj b x ∧ ¬ H.Adj c x) ∨
      (x ≠ b ∧ x ≠ c ∧ ¬ H.Adj b x ∧ H.Adj c x) := by
    intro x
    have h1 := hdom x
    have h2 := @tri x
    tauto
  refine ⟨⟨⟨g, fun x y hxy => ?_⟩, fun {x y} => ?_⟩⟩
  · rcases hcase x with rfl | rfl | ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩ <;>
    rcases hcase y with rfl | rfl | ⟨b1, b2, b3, -⟩ | ⟨b1, b2, b3, -⟩ <;>
    first
      | rfl
      | simp_all
  · change (doubleStar _).Adj (g x) (g y) ↔ H.Adj x y
    rcases hcase x with rfl | rfl | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases hcase y with rfl | rfl | ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
    · simp [doubleStar]
    · simp [gb, gc, doubleStar, hbc]
    · simp [gb, g1 y b1 b2 b3, doubleStar, b3]
    · simp [gb, g2 y b1 b2 b3, doubleStar, b3]
    · simp [gb, gc, doubleStar, hbc.symm]
    · simp [doubleStar]
    · simp [gc, g1 y b1 b2 b3, doubleStar, b4]
    · simp [gc, g2 y b1 b2 b3, doubleStar, b4]
    · simp [gb, g1 x a1 a2 a3, doubleStar, a3.symm]
    · simp [gc, g1 x a1 a2 a3, doubleStar, H.adj_comm x, a4]
    · refine iff_of_false (by simp [g1 x a1 a2 a3, g1 y b1 b2 b3, doubleStar]) fun h => ?_
      have := walk_eq hac (p := Walk.cons a3 (Walk.cons h Walk.nil)) (q := Walk.cons b3 Walk.nil)
        (by simp [Walk.cons_isPath_iff, a1.symm, b1.symm, h.ne]) (by simp [b1.symm])
      simpa using congrArg Walk.length this
    · exact iff_of_false (by simp [g1 x a1 a2 a3, g2 y b1 b2 b3, doubleStar])
        fun h => quad a3 b4 a2 b1 h
    · simp [gb, g2 x a1 a2 a3, doubleStar, H.adj_comm x, a3]
    · simp [gc, g2 x a1 a2 a3, doubleStar, a4.symm]
    · exact iff_of_false (by simp [g2 x a1 a2 a3, g1 y b1 b2 b3, doubleStar])
        fun h => quad b3 a4 b2 a1 h.symm
    · refine iff_of_false (by simp [g2 x a1 a2 a3, g2 y b1 b2 b3, doubleStar]) fun h => ?_
      have := walk_eq hac (p := Walk.cons a4 (Walk.cons h Walk.nil)) (q := Walk.cons b4 Walk.nil)
        (by simp [Walk.cons_isPath_iff, a2.symm, b2.symm, h.ne]) (by simp [b2.symm])
      simpa using congrArg Walk.length this

end DomaticStars
