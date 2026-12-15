module

public import Fusible.ClusterBoundaryReduction

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ)
noncomputable section

def StrictAccumulationPreservedAt (x : ℚ) : Prop :=
  ∀ v n, IsFusible v → Theorem6.edge v n<x → x<Theorem6.edge v (n+1) →
    InfiniteLeftAccumulation x → InfiniteLeftAccumulation (ref x v n)

/-- At an exact grid input, a miss of infinite rank is visible a full
tick to the right as a miss of accumulation of infinite-rank points. -/
theorem rank_reflection_of_accumulation_reflection {v x : ℚ} {n k : ℕ}
    (above : 3<x) (fv : IsFusible v) (lo : Theorem6.edge v n<x)
    (hi : x<Theorem6.edge v (n+1)) (gx : LeastGrid x (k+1)) (gr : LeastGrid (ref x v n) k)
    (rank : InfiniteLeftRank x)
    (reflect : StrictAccumulationPreservedAt (x+bit (k+1))) :
    InfiniteLeftRank (ref x v n) := by
  let r := ref x v n
  let z := x+bit (k+1)
  let R := r+bit k
  have v2 := Band.base_ge_two (Theorem6.iv_of_edges fv lo.le hi) above.le
  have kp := (ref_scale_and_lower fv (by linarith) lo hi gr.1).1
  have gridZ : EnxLimit.Grid z k := (reflection_grid_parity_right gx.1).resolve_left (gx.2 _ (by omega))
  have hd : k-1+1=k := Nat.sub_add_cancel kp
  have gridR : EnxLimit.Grid R (k-1) := by
    have step := (reflection_grid_parity_right (hd.symm ▸ gr.1)).resolve_left (gr.2 _ (by omega))
    rwa [hd] at step
  have z2 : 2<z := by dsimp [z]; linarith [bit_pos (k+1)]
  have R2 : 2<R := by
    obtain ⟨legal,val⟩ := Theorem6.window_fusion lo.le hi
    dsimp [R,r]
    linarith [(abs_lt.mp legal).2,bit_pos k]
  have rz : InfiniteLeftRank z := infinite_rank_round_up_unconditional rank gridZ
    (by dsimp [z]; linarith [bit_pos (k+1)])
    (by change x+bit (k+1)<x+bit k; rw [bit_succ]; linarith [bit_pos k])
  have az : InfiniteLeftAccumulation z := (infinite_accumulation_iff_previous_half_tick z2 (rz 0) gridZ).mpr
    (by simpa only [z,add_sub_cancel_right] using rank)
  obtain ⟨edge,eq,_,atTop⟩ := strict_reference_roof fv lo hi gr.1
  have rr : InfiniteLeftAccumulation R := by
    rcases edge.eq_or_lt with boundary|interior
    · dsimp [R,r]
      rw [atTop boundary]
      exact translate_accumulates fv (by linarith)
    · have zi : Theorem6.edge v n<z := lo.trans (lt_add_of_pos_right _ (bit_pos _))
      change InfiniteLeftAccumulation (ref x v n+bit k)
      rw [←eq]
      exact reflect v n fv zi interior az
  have low := (infinite_accumulation_iff_previous_half_tick R2 rr.1 gridR).mp rr
  simpa only [R,r,hd,add_sub_cancel_right] using low

/-- Global forward reflection can be tested one derivative higher. -/
theorem strict_rank_iff_accumulation_reflection :
    (∀ x, StrictOmegaPreservedAt x) ↔ (∀ x, StrictAccumulationPreservedAt x) := by
  constructor
  · intro all x v n fv lo hi ac
    exact strict_reference_pushes_infinite_accumulation fv lo hi (fun y _ _ => all y) ac
  · intro all x v n fv lo hi rank
    by_cases small : x≤3
    · have ih : IH x := fun y fy yx => good_first_band ⟨y,fy⟩ (by linarith)
      exact fun i => rank_push_reference fv ih i lo hi le_rfl (rank i)
    have v2 := Band.base_ge_two (Theorem6.iv_of_edges fv lo.le hi) (le_of_lt (lt_of_not_ge small))
    obtain ⟨k,gp,gr⟩ := strict_window_least_grid_pair (rank 0) fv (by linarith) lo hi
    exact rank_reflection_of_accumulation_reflection (lt_of_not_ge small) fv lo hi gp gr rank (all _)

theorem accumulation_reflection_and_height_iff_catalog :
    ((∀ x, StrictAccumulationPreservedAt x) ∧ InfiniteAccumulationHeightStep) ↔
      PartnerMembership := by
  rw [←strict_rank_iff_accumulation_reflection,strict_omega_preservation_iff_exact]
  exact exact_omega_reflection_and_accumulation_height_iff_catalog

/-- A point at the first successor rank above omega. -/
def ExactOmegaPlusOne (x : ℚ) : Prop := InfiniteLeftAccumulation x ∧
  ¬∀ t<x, ∃ y, t<y ∧ y<x ∧ InfiniteLeftAccumulation y

theorem strict_accumulation_reflection_iff_exact :
    (∀ x, StrictAccumulationPreservedAt x) ↔
      (∀ x, 3<x → ExactOmegaPlusOne x → StrictAccumulationPreservedAt x) := by
  constructor
  · exact fun all x _ _ => all x
  · intro isolated
    suffices main : ∀ x : {t : ℚ // IsFusible t}, StrictAccumulationPreservedAt x.val by
      intro x v n fv lo hi ac
      exact main ⟨x,ac.1⟩ v n fv lo hi ac
    intro x
    induction x using wellFounded_lt.induction with
    | h x rec =>
      intro v n fv lo hi ac
      by_cases small : x.val≤3
      · have ih : IH x.val := fun y fy yx => good_first_band ⟨y,fy⟩ (by linarith)
        apply strict_reference_pushes_infinite_accumulation fv lo hi _ ac
        intro y yx _ b j fb low top rank i
        exact rank_push_reference fb ih i low top yx.le (rank i)
      have x3 := lt_of_not_ge small
      by_cases deep : ∀ t<x.val, ∃ y, t<y ∧ y<x.val ∧ InfiniteLeftAccumulation y
      · let r := ref x.val v n
        have near (t : ℚ) (tr : t<r) : ∃ u, t<u ∧ u<r ∧ InfiniteLeftRank u := by
          let cutoff := max (Theorem6.edge v n) (x.val+(t-r)/2)
          have cx : cutoff<x.val := max_lt lo (by linarith)
          obtain ⟨y,ly,yx,ay⟩ := deep cutoff cx
          have ly1 := (le_max_left (Theorem6.edge v n) (x.val+(t-r)/2)).trans_lt ly
          have ly2 := (le_max_right (Theorem6.edge v n) (x.val+(t-r)/2)).trans_lt ly
          have eq : ref y v n=r+2*(y-x.val) := by unfold r ref partner; ring
          have ry := rec ⟨y,ay.1⟩ yx v n fv ly1 (yx.trans hi) ay
          exact ⟨ref y v n,by linarith,by linarith,ry.infinite⟩
        have base2 := Band.base_ge_two (Theorem6.iv_of_edges fv lo.le hi) x3.le
        obtain ⟨k,_,gr⟩ := strict_window_least_grid_pair x.2 fv (by linarith) lo hi
        obtain ⟨y,low,top,oy⟩ := near (r-bit k) (sub_lt_self _ (bit_pos _))
        have roof := infinite_rank_round_up_unconditional oy gr.1 top.le (by change r<y+bit k; linarith)
        exact ⟨roof 0,near⟩
      · exact isolated x x3 ⟨ac,deep⟩ v n fv lo hi ac

/-- The rank clause is confined to exact omega-plus-one, and both
remaining assertions concern accumulation of infinite-rank inputs. -/
theorem exact_omega_plus_one_reflection_and_height_iff_catalog :
    ((∀ x, 3<x → ExactOmegaPlusOne x → StrictAccumulationPreservedAt x) ∧
      InfiniteAccumulationHeightStep) ↔ PartnerMembership := by
  rw [←strict_accumulation_reflection_iff_exact]
  exact accumulation_reflection_and_height_iff_catalog

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.rank_reflection_of_accumulation_reflection
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_rank_iff_accumulation_reflection
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.accumulation_reflection_and_height_iff_catalog

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.strict_accumulation_reflection_iff_exact
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.exact_omega_plus_one_reflection_and_height_iff_catalog
