module

public import JoinSound
public import MassGroup

@[expose] public section

open Set TwoColours Finset
namespace AllColours.Bounded

/-- At the first late position the budget left for the early average
is 3. The last active early value is 9. The intervening full cell
has twice the endpoint mass and suffices for the join. -/
def joinExample : Grid where
  n := 4
  q := 10
  mass := 10
  cap := 10
  o _ := 0
  x i := if i = 2 then 9 else 0
  terminal _ := 1
  late i := if i = 0 then 7 else 0
  suffix i := if i = 0 then 7 else 0
  lo i := if i = 1 then 2 else if i = 2 then 1 else 0
  hi i := if i = 1 then 2 else if i = 2 then 1 else 0

theorem example_accept (M : Mesh) (h : M.n = 4) :
    joinExample.table.Accept M joinExample.limit ∧
    joinExample.limit < joinExample.table.early 2 3 + joinExample.table.late 0 := by
  constructor
  · exact Grid.accept (by decide) (by norm_num [joinExample]) (by norm_num [joinExample]) M h
  · norm_num [Grid.table,Grid.limit,Grid.cost,joinExample]

namespace Data
variable {r : ℕ} {a b d w δ E L : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)
    (G : Grid) (M : Mesh)

structure Local : Prop where
  size : M.n = G.n
  scale : 0 < (G.q:ℝ)
  mass : 0 < (G.mass:ℝ)
  early : ∀ j < M.n, ∀ s ≤ j, ∀ p ∈ Ioo (0:ℝ) 1, M.InCell j p →
    ∀ v ∈ Ioo 0 p, M.InCell s v → P.early R 1 0 p v ≤ G.table.early s j
  late : ∀ t < M.n, ∀ p ∈ Ioo (0:ℝ) 1, M.InCell t p → P.late R 1 0 p ≤ G.table.late t
  interior : ∀ s < M.n, 0 < M.x s → M.x (s+1) < 1 →
    P.Group (M.x s) (M.x (s+1)) (G.table.lo s) (G.table.hi s)
  boundary : ∀ j < M.n, ∀ t < M.n, ∀ s ≤ j, 0 < G.table.residual G.limit j t s →
    0 < M.x s ∧ M.x (s+1) < 1

theorem joined (ok : G.check) (loc : P.Local R G M) : P.Row R 1 0 G.limit := by
  have ha := (one_div_pos.mpr P.ha).le
  refine .cells M (G.table.reweight (1/a))
    (Table.weight_ok (Grid.accept ok loc.scale loc.mass M loc.size) ha) loc.early loc.late ?_ ?_
  · intro s hs hx hy
    exact (P.group_mass (loc.interior s hs hx hy) hx (M.mono (Nat.le_succ s)) hy).1
  · intro j hj t ht s hs h
    obtain ⟨hx,hy⟩ := loc.boundary j hj t ht s hs h
    exact ⟨hx,hy,(P.group_mass (loc.interior s (hs.trans_lt hj) hx hy)
      hx (M.mono (Nat.le_succ s)) hy).2⟩

theorem entropy_join (ok : G.check) (loc : P.Local (Large.price P.clock) G M)
    (many : P.Many (Large.price P.clock) δ E L) (cap : ℕ → ℝ)
    (rest : ∀ i < r-1-1, P.Row (Large.price P.clock) 1 (i+1) (cap i))
    (total : G.limit + ∑ i ∈ range (r-1-1), cap i ≤ 1) : UnequalScalar r a b := by
  have hr := P.rank
  apply P.entropy many (fun i => if i = 0 then G.limit else cap (i-1))
  · intro i hi
    cases i with
    | zero => exact P.joined _ G M ok loc
    | succ i => simpa using rest i (by omega)
  · conv_lhs => arg 1; rw [show r-1 = r-1-1+1 by omega]
    rw [sum_range_succ']
    simpa [add_comm] using total

end Data
end AllColours.Bounded
