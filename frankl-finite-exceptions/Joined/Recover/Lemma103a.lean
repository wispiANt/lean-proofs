module

public import Joined.Recover.LocalBarrierCounts

@[expose] public section

open Filter
open scoped Topology

namespace Window.Recover

/-- Lemma 10.3(a), uniformly over the shrinking local-width window. -/
theorem local_counts_exp : Stmt_10_3a := by
  refine ⟨localBarrierConstant,1/864,by unfold localBarrierConstant; positivity,by norm_num,?_⟩
  intro s ρ hb hd hρ
  have hθ := (width_deviation_scale s hb hd).2.1
  filter_upwards [eventually_local_rank_setup s hb hd ρ hρ 1 (by norm_num),
    hθ.eventually_lt_const (by norm_num : (0 : ℝ) < 1/30000)] with i hi hsmall
  intro J hJ H hH hHW
  obtain ⟨hY,hY',hp,hsetup⟩ := hi
  have he : -(1/864 : ℝ)*H = -H/864 := by ring
  rw [he]
  exact local_barrier_count (s.params i) J _ H
    (hb.1 i).1 hp hsmall.le (hsetup J hJ) hJ.1 hY hY' hH hHW

end Window.Recover
