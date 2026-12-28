module

public import Joined.Tree.BoundedReservedAgreement

@[expose] public section

open Filter Finset Window WindowRanks
open scoped Topology

namespace WindowTree

/-- Both pure-order populations are large compared with the
number of rows in any fixed-depth repartition. -/
theorem bounded_repartition_population (c₁ δ₀ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K : ℕ → ℕ) (hs : TailSetting s K c₁ δ₀) :
    let v i := Split.pure (s.params i) (K i)
    ∀ᶠ i in atTop, (v i).m ≤ (s.params i).n ∧ (v i).K ≤ (s.params i).d ∧
      0 < (v i).K ∧ 0 < (v i).g ∧
      (s.params i).r*(v i).K ≤ (v i).m ∧ (v i).m ≤ 2*(s.params i).r*(v i).K ∧
      (s.params i).r*(v i).g ≤ 2*(v i).N := by
  intro v
  have hb : LittleO (fun _ : ℕ => ((0 : ℕ) : ℝ)) (fun i => (s.params i).r) := by
    intro ε hε
    exact Eventually.of_forall fun i => by simp [mul_nonneg hε.le]
  have hr := shifted_rank_populations c₁ hc₁ s K (fun _ => 0) (boundary_of_tail_setting s K hs) hb
  filter_upwards [hr,eventual_clipped_rank_window c₁ δ₀ hc₁ s K hs] with i
    ⟨_,hn,hK,_,hm,hN⟩ ⟨hpop,_,_,_⟩
  have he : shiftedSplit (s.params i) (K i) 0 = v i := by simp [shiftedSplit,v,Split.pure]
  rw [he] at hn hK hm hN
  change RankWindowNumbers (v i) (min 1 c₁) at hpop
  have hm' : (v i).m ≤ 2*(s.params i).r*(v i).K := by exact_mod_cast hm
  have hN' : (s.params i).r*(v i).g ≤ 2*(v i).N := by exact_mod_cast hN
  exact ⟨hpop.width_le,hK,by have := hpop.K_large; omega,by have := hpop.g_large; omega,
    by change (s.params i).r*K i ≤ (s.params i).t+(s.params i).r*K i; omega,hm',hN'⟩

/-- Every fixed clip eventually fits both parts, and the part
room can be imposed on any of the common slow schedules. -/
theorem bounded_repartition_fixed_room (c₁ δ₀ : ℝ) (hc₁ : 0 < c₁)
    (s : Sequence) (K : ℕ → ℕ) (hs : TailSetting s K c₁ δ₀) (M : ℕ) :
    ∀ᶠ i in atTop, 8*M ≤ K i ∧ 8*M ≤ (Split.pure (s.params i) (K i)).g := by
  have hKr : Tendsto (fun i => (K i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.2.1.1
  have hgr : Tendsto (fun i => ((Split.pure (s.params i) (K i)).g : ℝ)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hKr.eventually_ge_atTop (b/c₁),hs.2.2.2.2.1.2.1] with i hi hi'
    exact ((div_le_iff₀ hc₁).mp hi).trans (by simpa only [mul_comm] using hi')
  filter_upwards [hs.2.2.2.2.1.1.eventually_ge_atTop (8*M),hgr.eventually_ge_atTop (8*(M : ℝ))] with i hi hg
  exact ⟨hi,by exact_mod_cast hg⟩

end WindowTree
