module

public import JoinGuard

@[expose] public section

open Set TwoColours
noncomputable section
namespace AllColours.Bounded.Data
variable {r f : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)
    (G : Grid) (M : Mesh)

structure MeshBoxes (f : ℕ) : Prop where
  size : M.n = G.n
  first : M.x 1 = a
  last : a+w ≤ M.x (G.n-1)
  finish : 5/2 ≤ coord r a b (M.x (G.n-1))
  end_lt : M.x (G.n-1) < 1
  left : ∀ v ∈ Ioo (0:ℝ) 1, v ≤ a → P.ordinary 0 v ≤ (G.o 0:ℝ)/G.q
  ord : ∀ i, 0 < i → i < G.n-1 → ∀ v ∈ Ioo (0:ℝ) 1, M.InCell i v →
    P.ordinary 0 v ≤ (G.o i:ℝ)/G.q
  coeff : ∀ i, 0 < i → i < G.n-1 → ∀ v ∈ Ioo (0:ℝ) 1, M.InCell i v →
    P.X 0 v ≤ (G.x i:ℝ)/f
  terminal : ∀ j, 0 < j → j < G.n → ∀ p ∈ Ioo (0:ℝ) 1, M.InCell j p →
    P.V 0 p ≤ (G.terminal j:ℝ)/f
  late : ∀ i < G.n-1, ∀ p ∈ Ioo (0:ℝ) 1, M.InCell i p → P.late R 1 0 p ≤ G.table.late i
  mass : ∀ i, 0 < i → i < G.n-1 →
    P.Group (M.x i) (M.x (i+1)) (G.table.lo i) (G.table.hi i)

theorem local_boxes (hr : 34 ≤ r) (ok : G.check) (hg : G.guard f)
    (B : P.MeshBoxes R G M f) : P.Local R G M := by
  have g := Grid.of_guard hg
  have hn := B.size
  have hp0 (s : ℕ) (hs : 0 < s) : a ≤ M.x s := B.first.symm.trans_le (M.mono hs)
  refine ⟨hn,g.qp,g.mass,?_,?_,?_,?_⟩
  · intro j hj s hs p hp hpc v hv hvc
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases eq_zero_or_pos s with e|h
    · subst s
      have hh := hvc.2.trans_eq B.first
      rw [P.first R hv' hp hv.2.le (by decide : 0 ≤ 1)]
      simp only [X,(P.left hh).2,mul_zero,zero_mul,zero_div,add_zero,Grid.table,Grid.cost,g.left]
      exact B.left v hv' hh
    rcases lt_or_ge s (G.n-1) with he|he
    · have ha := (hp0 _ h).trans hvc.1.le
      have ht := zero_lt_one.trans_le (P.toSplit.tilt_ge r hp (ha.trans hv.2.le))
      have hb := P.hb
      have hq := sub_pos.mpr hp.2
      have hv0 : 0 ≤ P.V 0 p := by simp only [V,pow_zero]; positivity
      rw [P.first R hv' hp hv.2.le (by decide : 0 ≤ 1)]
      apply (add_le_add (B.ord s h he v hv' hvc)
        (mul_le_mul (B.coeff s h he v hv' hvc) (B.terminal j (by omega) (by omega) p hp hpc)
          hv0 (by positivity))).trans
      simp only [Grid.table,Grid.cost,Nat.cast_add,Nat.cast_mul,g.scale,add_div,sq,div_mul_div_comm,
        le_refl]
    have heq : s = G.n-1 := by omega
    have hv0 := (M.mono he).trans hvc.1.le
    have hh : 5/2 ≤ coord r a b v := B.finish.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_right hv0 _) P.hb.le)
        P.rank_pos.le)
    rw [heq]
    exact (P.tail middle_strip hr R hv' (B.last.trans hv0) hh hp hv.2.le).trans (g.tail_cost j)
  · intro t ht p hp hpc
    rcases lt_or_ge t (G.n-1) with h|h
    · exact B.late t h p hp hpc
    rw [P.late_right R (B.last.trans ((M.mono h).trans hpc.1.le)) (by decide : 1 ≤ 1)]
    simp only [Grid.table]; positivity
  · intro i hi hx hy
    have h0 : i ≠ 0 := by intro e; rw [e,M.zero] at hx; exact lt_irrefl _ hx
    have h1 : i+1 ≠ M.n := by intro e; rw [e,M.last] at hy; exact lt_irrefl _ hy
    exact B.mass i (by omega) (by omega)
  · intro j hj t ht s hs hz
    obtain ⟨h0,h1⟩ := g.inside ok (by omega : j < G.n) (by omega : t < G.n) hs hz
    exact ⟨P.ha.trans_le (hp0 _ h0),(M.mono h1).trans_lt B.end_lt⟩

end AllColours.Bounded.Data
