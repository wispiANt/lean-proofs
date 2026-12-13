module

public import BryantHorsley.Repack

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace BryantHorsley

open Finset SimpleGraph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem triangle_after_switches (U S : Finset V) (hSU : ∀ x ∈ S, x ∉ U)
    (n : ℕ) (B : PSTS V) {x a : V} (p : B.leave.Walk x x) (hp : p.IsCycle)
    (hlen : p.length = n) (ha : a ∈ S) (hax : B.leave.Adj x a)
    (hap : a ∉ p.support) (hs : ∀ v ∈ p.support, v ∈ S) :
    ∃ (C : PSTS V) (T : Finset V), Repacking U B C ∧ T.card = 3 ∧ T ⊆ S ∧
      (∀ v ∈ T, ∀ w ∈ T, v ≠ w → C.leave.Adj v w) ∧
      (∀ v w, v ∉ S → w ∉ S → (C.leave.Adj v w ↔ B.leave.Adj v w)) := by
  classical
  induction n using Nat.strong_induction_on generalizing B x a with
  | h n ih =>
    have h3 := hp.three_le_length
    cases p with
    | nil => simp at h3
    | @cons _ y _ hxy q =>
      cases q with
      | nil => simp at h3
      | @cons _ b _ hyb r =>
        have hpath := (Walk.cons_isCycle_iff _ _).mp hp |>.1
        have hnod : (y :: r.support).Nodup := by simpa [Walk.isPath_def] using hpath
        have hyr : y ∉ r.support := (List.nodup_cons.mp hnod).1
        have hry : ∀ v ∈ r.support, v ≠ y := fun v hv e => hyr (e ▸ hv)
        have hx : x ∈ S := hs _ (Walk.start_mem_support _)
        have hy : y ∈ S := hs _ (by simp)
        have hbr (v) (hv : v ∈ r.support) : v ∈ S := hs _ (by simp [hv])
        have hb : b ∈ S := hbr _ (Walk.start_mem_support _)
        have hra : ∀ v ∈ r.support, v ≠ a := fun v hv e => hap (by simp [← e, hv])
        have hba : b ≠ a := hra _ (Walk.start_mem_support _)
        have hya : y ≠ a := fun e => hap (by simp [← e])
        have finish (C : PSTS V) (hr : Repacking U B C)
            (hxy' : C.leave.Adj x y) (hxb' : C.leave.Adj x b) (hyb' : C.leave.Adj y b)
            (hout : ∀ v w, v ∉ S → w ∉ S → (C.leave.Adj v w ↔ B.leave.Adj v w)) :
            ∃ (C : PSTS V) (T : Finset V), Repacking U B C ∧ T.card = 3 ∧ T ⊆ S ∧
              (∀ v ∈ T, ∀ w ∈ T, v ≠ w → C.leave.Adj v w) ∧
              (∀ v w, v ∉ S → w ∉ S → (C.leave.Adj v w ↔ B.leave.Adj v w)) := by
          refine ⟨C, {x,y,b}, hr, by simp [hxy'.ne, hxb'.ne, hyb'.ne], ?_, ?_, hout⟩
          · intro v hv
            simp only [mem_insert, mem_singleton] at hv
            rcases hv with rfl | rfl | rfl <;> assumption
          · intro v hv w hw hne
            simp only [mem_insert, mem_singleton] at hv hw
            rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
              first | contradiction | assumption | apply Adj.symm; assumption
        by_cases hxb : B.leave.Adj x b
        · exact finish B (.refl _ _) hxy hxb hyb (fun _ _ _ _ => Iff.rfl)
        have hbx : b ≠ x := by
          intro e
          have he : s(x, y) ∈ (Walk.cons hyb r).edges := by
            simp only [Walk.edges_cons, List.mem_cons]
            left
            rw [e, Sym2.eq_swap]
          exact ((Walk.cons_isCycle_iff _ _).mp hp).2 he
        let C := B.switchFrom a b x
        have hr : Repacking U B C := PSTS.switchFrom_repacking (hSU a ha) (hSU b hb) x
        obtain ⟨t, htx, hta, htb, _, _, hrule⟩ :=
          PSTS.switchFrom_endpoint_rule hba.symm hax.ne hbx.symm hax hxb
        have hxb' : C.leave.Adj x b := by simpa using (hrule x b hax.ne hbx.symm).mpr (by simpa)
        have hxy' : C.leave.Adj x y :=
          (PSTS.switchFrom_leave_outside hax.ne hbx.symm hya hyb.ne).mpr hxy
        have hout (v w) (hv : v ∉ S) (hw : w ∉ S) : C.leave.Adj v w ↔ B.leave.Adj v w :=
          PSTS.switchFrom_leave_outside (fun e => hv (e.symm ▸ ha))
            (fun e => hv (e.symm ▸ hb)) (fun e => hw (e.symm ▸ ha))
            (fun e => hw (e.symm ▸ hb))
        -- If the switch ends at y, use y as the outside neighbor of the shorter cycle.
        by_cases hty : t = y
        · subst t
          have hkeep : ∀ e ∈ r.edges, e ∈ C.leave.edgeSet := by
            intro e he
            induction e using Sym2.ind with
            | _ v w =>
              have hv := r.fst_mem_support_of_mem_edges he
              have hw := r.snd_mem_support_of_mem_edges he
              have hadj : B.leave.Adj v w := r.adj_of_mem_edges he
              have keep (v w : V) (hv : v ∈ r.support) (hw : w ∈ r.support)
                  (hadj : B.leave.Adj v w) (hvb : v ≠ b) : C.leave.Adj v w := by
                by_cases hxv : v = x
                · subst v
                  exact (PSTS.switchFrom_leave_outside hax.ne hbx.symm (hra _ hw)
                    (fun e => hxb (e ▸ hadj))).mpr hadj
                · exact (hrule v w (hra _ hv) hvb).mpr (by simpa [hxv, hry _ hv] using hadj)
              exact show C.leave.Adj v w from
                if hvb : v = b then (keep w v hw hv hadj.symm (hvb ▸ hadj.ne.symm)).symm
                else keep v w hv hw hadj hvb
          let r' := r.transfer C.leave hkeep
          have hcycle : (Walk.cons hxb' r').IsCycle := by
            apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
            refine ⟨by simpa [r'] using hpath.of_cons, ?_⟩
            simp only [Walk.length_cons, r', Walk.length_transfer]
            have hl : r.length ≠ 1 := by
              intro h
              cases r with
              | nil => simp at h
              | cons hbrEdge rr =>
                have hh : rr.length = 0 := by simpa using h
                cases rr with
                | nil => exact hxb hbrEdge.symm
                | cons _ _ => simp at hh
            simp only [Walk.length_cons] at h3
            omega
          have hshort : (Walk.cons hxb' r').length < n := by
            simp only [Walk.length_cons] at hlen
            simp [r']
            omega
          obtain ⟨D, T, hrep, hc, hsub, hf, hloc⟩ := ih _ hshort C (Walk.cons hxb' r')
            hcycle rfl hy hxy' (by simp [r', hxy.ne.symm, hyr]) (by
              intro v hv
              simp [r'] at hv
              exact hv.elim (fun e => e ▸ hx) (hbr v))
          exact ⟨D, T, hr.trans hrep, hc, hsub, hf, fun v w hv hw => (hloc v w hv hw).trans (hout v w hv hw)⟩
        · have hyb' : C.leave.Adj y b :=
            (hrule y b hya hyb.ne).mpr (by simpa [hxy.ne.symm, Ne.symm hty] using hyb)
          exact finish C hr hxy' hxb' hyb' hout

private theorem shortest_cycle_with_neighbor {X : Type*} [Fintype X] (G : SimpleGraph X)
    (hconn : G.Connected) (hcycle : ¬ G.IsAcyclic)
    (hdeg : ¬ ∀ x, Graph.degree G x = 2) :
    ∃ (x a : X) (p : G.Walk x x), p.IsCycle ∧ G.Adj x a ∧ a ∉ p.support := by
  classical
  obtain ⟨v, p, hp, hmin⟩ := SimpleGraph.exists_girth_eq_length.mpr hcycle
  have outside : ∃ a, a ∉ p.support := by
    by_contra! hall
    apply hdeg
    intro x
    let q := p.rotate x (hall x)
    have hq : q.IsCycle := hp.rotate _
    have hlen : G.girth = q.length := by simpa [q] using hmin
    have h3 := hq.three_le_length
    have hqmin (y) (hy : G.Adj x y) : y = q.snd ∨ y = q.penultimate := by
      have hym : y ∈ q.support := (p.mem_support_rotate_iff x (hall x)).mpr (hall y)
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hym
      have hne := hy.ne
      have h0 : i ≠ 0 := by rintro rfl; exact hne (by simp)
      have hlast : i ≠ q.length := by rintro rfl; exact hne (q.getVert_length.symm)
      by_cases h1 : i = 1
      · exact Or.inl (by simp [h1, Walk.snd])
      by_cases h2 : i = q.length - 1
      · exact Or.inr (by simp [h2])
      let r := (q.take i).reverse
      have hr : r.IsPath := (hq.isPath_take (by omega)).reverse
      have hrl : r.length = i := by simp [r, Walk.take_length, min_eq_left hi]
      have hc : (Walk.cons hy r).IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [Walk.tail_cons] using hr, by simp only [Walk.length_cons, hrl]; omega⟩
      have hh := hc.girth_le_length
      simp only [hlen, Walk.length_cons, hrl] at hh
      omega
    have hset : Graph.neighborsWithin G univ x = {q.snd, q.penultimate} := by
      ext y
      simp only [Graph.mem_neighborsWithin, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨hqmin y, fun h => h.elim (fun e => e ▸ q.adj_snd hq.not_nil)
        (fun e => e ▸ (q.adj_penultimate hq.not_nil).symm)⟩
    simp [Graph.degree, hset, hq.snd_ne_penultimate]
  obtain ⟨a, ha⟩ := outside
  have boundary {x y : X} (r : G.Walk x y) (hx : x ∈ p.support) (hy : y ∉ p.support) :
      ∃ x' a', x' ∈ p.support ∧ a' ∉ p.support ∧ G.Adj x' a' := by
    induction r with
    | nil => exact (hy hx).elim
    | @cons x y z h r ih =>
      by_cases h' : y ∈ p.support
      · exact ih h' hy
      · exact ⟨x, y, hx, h', h⟩
  obtain ⟨r⟩ := hconn v a
  obtain ⟨x, b, hx, hb, hxb⟩ := boundary r (Walk.start_mem_support p) ha
  exact ⟨x, b, p.rotate x hx, hp.rotate _, hxb, fun h => hb ((p.mem_support_rotate_iff x hx).mp h)⟩

/-- Lemma 4.1. A connected subgraph on `S`, contained in the new points, has a
cycle but is not itself a cycle (it is not 2-regular). A repacking supported on
`S` makes a triple on `S` available for insertion. Take `S` to be exactly the
image of the vertex injection `f` to obtain the paper’s localization. -/
theorem lemma_4_1 {X : Type*} [Fintype X] (U S : Finset V) (B : PSTS V)
    (M : SimpleGraph X) (f : M →g B.leave) (hf : Function.Injective f)
    (hS : ∀ x, f x ∈ S) (hSU : ∀ x ∈ S, x ∉ U)
    (hconn : M.Connected) (hcycle : ¬ M.IsAcyclic)
    (hdeg : ¬ ∀ x, Graph.degree M x = 2) :
    ∃ (C D : PSTS V) (T : Finset V), Repacking U B C ∧ D.blocks = insert T C.blocks ∧
      T ∉ C.blocks ∧ T ⊆ S ∧
      (∀ v w, v ∉ S → w ∉ S → (C.leave.Adj v w ↔ B.leave.Adj v w)) := by
  classical
  obtain ⟨x, a, p, hp, hxa, ha⟩ := shortest_cycle_with_neighbor M hconn hcycle hdeg
  obtain ⟨C, T, hrep, hc, hsub, hfree, hloc⟩ := triangle_after_switches U S hSU
    (p.map f).length B (p.map f) (hp.map hf) rfl (hS a) (f.map_rel hxa)
    (by rw [Walk.support_map, List.mem_map]; rintro ⟨b, hb, e⟩; exact ha (hf e ▸ hb))
    (by simp only [Walk.support_map, List.mem_map]; rintro _ ⟨b, _, rfl⟩; exact hS b)
  have hnot : T ∉ C.blocks := by
    intro ht
    obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    exact (hfree v hv w hw hne).2 ⟨T, ht, hv, hw⟩
  let D := C.insertBlock T hc (by intro v w hv hw hne; exact hfree v hv w hw hne)
  exact ⟨C, D, T, hrep, by ext b; simp [D, PSTS.insertBlock], hnot, hsub, hloc⟩

#print axioms lemma_4_1

end BryantHorsley
