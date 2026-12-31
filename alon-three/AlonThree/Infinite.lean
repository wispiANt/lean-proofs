module

public import AlonThree.Initial
public import AlonThree.Tower
public import AlonThree.Bipartite

@[expose] public section

namespace AlonThree.Stage
open Filter

/-- The initial scale can absorb both a prescribed cutoff and the margin
needed for the infinite iteration. -/
theorem exists_tower {c : ℝ} (hc : c < 1/2) {b C : ℕ}
    (hb : 500000 ≤ b) (hC : 20*(b+1) ≤ C) (N : ℕ) :
    ∃ v ≥ N, ∃ a : Stage c v, (∀ E, a.A.bad E ↔ E.Nonempty) ∧ Nonempty (Tower b C a) := by
  obtain ⟨d, hcd, hd⟩ := exists_between hc
  have limit : Tendsto (fun v : ℕ => 1 / (2:ℝ)^v) atTop (nhds 0) := by
    simp only [one_div]
    exact
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((towers hb hC).and (limit.eventually (gt_mem_nhds (sub_pos.mpr hcd))))
  obtain ⟨v,hv,V,fi,de,G,s,L,loss,A,wide,size,reserve,pay,dens,bad⟩ :=
    exists_initial d hd (max m N)
  obtain ⟨tower, margin⟩ := hm v (le_of_max_le_left hv)
  have thick : (c + 1 / 2^v) * Fintype.card V < (s : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show c + 1 / 2^v ≤ d by linarith) (Nat.cast_nonneg _)) dens
  let a : Stage c v := ⟨V,G,s,L,loss,A,wide,size,reserve,pay,thick⟩
  exact ⟨v, le_of_max_le_right hv, a, bad, tower c a⟩

variable {c : ℝ} {v b C : ℕ}

theorem hits (a : Stage c v) {P : Finset a.V} (h : SelectorHits a.G P) :
    2*a.L < P.card := by
  by_contra! hP
  obtain ⟨I,hi,_,dis,_⟩ := a.A.select ∅ a.A.good_empty P hP 0
  obtain ⟨x,hx,hp⟩ := h I (by rw [a.A.indepNum]; exact hi)
  exact Finset.disjoint_left.mp dis hx hp

theorem three (a : Stage c v) (hv : 1 ≤ v) : a.G.chromaticNumber = 3 := by
  have : Nonempty a.V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) a.wide)
  have proper : a.G.Colorable 3 := ⟨SimpleGraph.Coloring.mk a.A.color
    (fun h => a.A.proper h)⟩
  have no : ¬a.G.Colorable 2 := by
    intro two
    obtain ⟨P, hp, meets⟩ := bipartite_hits a.G two
    have h := a.hits (P := P) (selectorHits_iff.mpr
      (fun I hi => meets I hi.isIndepSet hi.card_eq))
    have pos : 0 < a.L := lt_of_lt_of_le (by positivity) a.reserve
    omega
  apply Eq.trans ((SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := a.G) (n := 2)).mpr ⟨proper,no⟩)
  norm_num

theorem Step.power {a : Stage c v} (r : Step b C a)
    {P : Finset r.next.V} (h : SelectorHits r.next.G P) :
    Fintype.card r.next.V ≤ P.card^(20*(b+1)) := by
  have hv : 1 ≤ v := Nat.pos_of_ne_zero fun hv => by simpa [hv] using r.grows
  have hit : 2*(2^(8*v)/4) < P.card := r.next.hits h
  have low : 2^v ≤ (2:ℕ)^(8*v)/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4), show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine r.bound.trans ?_
  rw [mul_comm (20*(b+1)), pow_mul]
  exact Nat.pow_le_pow_left (by omega) _


/-- An unconditional power bound along arbitrarily large orders. -/
theorem power_family (hc : c < 1/2) (hb : 500000 ≤ b) (hC : 20*(b+1) ≤ C) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), N ≤ Fintype.card V ∧
      G.chromaticNumber = 3 ∧ c * Fintype.card V < (G.indepNum : ℝ) ∧
      ∀ P : Finset V, SelectorHits G P → Fintype.card V ≤ P.card^(20*(b+1)) := by
  obtain ⟨v,hv,a,_,⟨tower⟩⟩ := exists_tower hc hb hC (N+1)
  obtain ⟨r,_⟩ := tower.link 0
  have grow : v < C*v := r.grows
  refine ⟨r.next.V, r.next.fin, r.next.G, ?_, r.next.three (by change 1 ≤ C*v; omega),
    ?_, fun _ h => r.power h⟩
  · change N ≤ Fintype.card (Sites b (scale C v 0) (tower.level 0).V)
    rw [sites_card (tower.level 0)]
    have pos : 0 < Fintype.card (tower.level 0).V := lt_of_lt_of_le (by decide) (tower.level 0).wide
    have lower : N ≤ units v := (Nat.lt_two_pow_self (n := N)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact lower.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos
      (Nat.pow_pos (by decide))) pos))
  · rw [r.next.A.indepNum]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg _)) r.next.density

end AlonThree.Stage
