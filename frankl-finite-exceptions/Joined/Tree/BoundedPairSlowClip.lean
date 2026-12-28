module

public import Joined.Tree.BoundedFirstClip
public import Joined.Tree.ClipDiagonal

@[expose] public section

open Filter Finset Window WindowRanks
open scoped BigOperators Topology

namespace WindowTree

set_option maxHeartbeats 750000 in
/-- The bounded first clip can also make any specified polynomial
multiple of a vanishing scale tend to zero. In particular this
allows the tests for all feasible splits and all tested offsets
to be compared on one common slow schedule. -/
theorem bounded_pair_slow_clip_of_first (c₁ δ₀ : ℝ) (hfirst : BoundedFirstClipEstimate c₁ δ₀) :
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
      ∀ (room : ℕ → ℕ → ℕ → Prop), (∀ q L, ∀ᶠ i in atTop, room i q L) →
      ∀ (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) → ∀ p : ℕ,
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧
          (∀ i, Even (q i)) ∧ Tendsto (fun i => η i*((4*q i*L i : ℕ) : ℝ)^p) atTop (𝓝 0) ∧
          (∀ᶠ i in atTop, room i (q i) (L i)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε := by
  intro s K hset v w B hB hw room hroom η hη p
  let e (j : ℕ) := 1/((j : ℝ)+1)
  have he (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  let good (i q L : ℕ) (ε : ℝ) : Prop :=
    ∀ hm : (v i).m ≤ (s.params i).n,
      let A := clippedOrderData (v i) hm (s.family i) L (4*q*L) 8 q
      |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε
  have hchoice (j : ℕ) : ∃ q L : ℕ, j ≤ q ∧ j ≤ L ∧ Even q ∧
      ∀ᶠ i in atTop, |η i*((4*q*L : ℕ) : ℝ)^p| ≤ e j ∧ room i q L ∧ good i q L (e j) := by
    obtain ⟨q₀,hq⟩ := hfirst s K hset B hB hw (e j) (he j)
    let q := 2*max q₀ j
    have hq₀ : q₀ ≤ q := (le_max_left q₀ j).trans (Nat.le_mul_of_pos_left (max q₀ j) (by decide : 0 < 2))
    have hqj : j ≤ q := (le_max_right q₀ j).trans (Nat.le_mul_of_pos_left (max q₀ j) (by decide : 0 < 2))
    obtain ⟨L₀,hL⟩ := hq q hq₀
    let L := max L₀ j
    refine ⟨q,L,hqj,le_max_right _ _,⟨max q₀ j,by dsimp [q]; omega⟩,?_⟩
    have hV := hη.mul_const (((4*q*L : ℕ) : ℝ)^p)
    rw [zero_mul] at hV
    filter_upwards [hL L (le_max_left _ _),Metric.tendsto_nhds.mp hV (e j) (he j),hroom q L] with i hi hj hroom'
    exact ⟨le_of_lt (by simpa only [Real.dist_eq,sub_zero] using hj),hroom',fun hm => (hi hm).1⟩
  choose Q L hQ hL hQe hr using hchoice
  obtain ⟨q,hq,_,hq'⟩ := slow_even_group_choice
    (fun n k => |η n*((4*Q (k/2)*L (k/2) : ℕ) : ℝ)^p| ≤ e (k/2) ∧ room n (Q (k/2)) (L (k/2)) ∧ good n (Q (k/2)) (L (k/2)) (e (k/2)))
    (fun n => n) 0 tendsto_id
    (fun b => by simpa only [zero_add,Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using hr b)
  let d := fun i => q i/2
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [hq.eventually_ge_atTop (2*k)] with n hn
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hready : ∀ᶠ n in atTop, |η n*((4*Q (d n)*L (d n) : ℕ) : ℝ)^p| ≤ e (d n) ∧ room n (Q (d n)) (L (d n)) ∧ good n (Q (d n)) (L (d n)) (e (d n)) :=
    hq'.mono fun _ h => h.1
  have he₀ : Tendsto e atTop (𝓝 0) := by
    have hnat : Tendsto (fun j : ℕ => (j : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa only [e,Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp hnat
  have he₀' := he₀.comp hd
  refine ⟨Q ∘ d,L ∘ d,?_,?_,fun i => hQe (d i),?_,hready.mono (fun _ h => h.2.1),?_⟩
  · exact tendsto_atTop.mpr fun n => (hd.eventually_ge_atTop n).mono fun i hi => hi.trans (hQ _)
  · exact tendsto_atTop.mpr fun n => (hd.eventually_ge_atTop n).mono fun i hi => hi.trans (hL _)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hready,he₀'.eventually (gt_mem_nhds hε)] with i hi hi'
    rw [Real.dist_eq,sub_zero]
    exact hi.1.trans_lt hi'
  · intro ε hε
    filter_upwards [hready,he₀'.eventually (gt_mem_nhds hε)] with i hi hi' hm
    exact ⟨((hi.2.2 hm).1.trans hi'.le),((hi.2.2 hm).2.trans hi'.le)⟩


/-- Choose a first clip and retain an eventual room constraint. -/
theorem bounded_pair_slow_clip_with_room (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
      ∀ (room : ℕ → ℕ → ℕ → Prop), (∀ q L, ∀ᶠ i in atTop, room i q L) →
      ∀ (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) → ∀ p : ℕ,
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧
          (∀ i, Even (q i)) ∧ Tendsto (fun i => η i*((4*q i*L i : ℕ) : ℝ)^p) atTop (𝓝 0) ∧
          (∀ᶠ i in atTop, room i (q i) (L i)) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε := by
  obtain ⟨δ₀,hδ,_,_,hfirst⟩ := bounded_deleted_first_clip_joint c₁ hc₁
  exact ⟨δ₀,hδ,bounded_pair_slow_clip_of_first c₁ δ₀ hfirst⟩

/-- The slow clip without additional room requirements. -/
theorem bounded_pair_slow_clip (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ δ₀ : ℝ, δ₀ ∈ Set.Ioo 0 1 ∧
      ∀ (s : Sequence) (K : ℕ → ℕ), TailSetting s K c₁ δ₀ →
      let v i := Split.pure (s.params i) (K i)
      let w := ShortWidth s δ₀ K
      ∀ B : ℝ, 1 ≤ B → (∀ᶠ i in atTop, w i ≤ B) →
      ∀ (η : ℕ → ℝ), Tendsto η atTop (𝓝 0) → ∀ p : ℕ,
        ∃ q L : ℕ → ℕ, Tendsto q atTop atTop ∧ Tendsto L atTop atTop ∧
          (∀ i, Even (q i)) ∧ Tendsto (fun i => η i*((4*q i*L i : ℕ) : ℝ)^p) atTop (𝓝 0) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ hm : (v i).m ≤ (s.params i).n,
            let A := clippedOrderData (v i) hm (s.family i) (L i) (4*q i*L i) 8 (q i)
            |𝔼 π, (A.clippedCutoff 1 π : ℝ)| ≤ ε ∧ A.pairGain ≤ ε := by
  obtain ⟨δ₀,hδ,h⟩ := bounded_pair_slow_clip_with_room c₁ hc₁
  refine ⟨δ₀,hδ,?_⟩
  intro s K hs v w B hB hw η hη p
  obtain ⟨q,L,hq,hL,hqe,hηM,_,ht⟩ :=
    h s K hs B hB hw (fun _ _ _ => True) (fun _ _ => Eventually.of_forall fun _ => trivial) η hη p
  exact ⟨q,L,hq,hL,hqe,hηM,ht⟩

end WindowTree
