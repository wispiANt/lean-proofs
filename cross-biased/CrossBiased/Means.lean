module

public import CrossBiased.Slices

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {R : Rows n}

theorem component_moments (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) {a : Fin r.d} (ha : a.val = 0)
    (Z : Point r.d) (hz : Recorded t r.S.card r.f Z) :
    let D := component t r.S.card r.f Z
    ((t : ℝ)-1)*mu p R.1 ≤ moment p (r.lossA D) r.S ∧
    ((t : ℝ)-1)*mu q R.2 ≤ moment q (r.lossB a D) r.S := by
  intro D
  obtain ⟨h₁,h₂⟩ := recorded_range hd hw r hz
  let k := (r.f Z).toNat
  let l := r.S.card-t-k
  have hk : r.f Z = k := by unfold k; omega
  have he : r.S.card = t+k+l := by unfold l; omega
  obtain ⟨hx,hy⟩ := price_lower hd hw r hz ha hk he
  have h : FlatSet r.f D a k := by
    refine ⟨fun _ hx => (recorded_at ha (component_height hx).1).1,
      fun _ hx => (component_height hx).2.symm.trans hk,fun _ hx => ?_⟩
    exact (recorded_at ha (component_height hx).1).2.1.symm.trans
      ((component_height hx).2.symm.trans hk)
  have H := layout_weights r.S r.e r.outside t p q
  constructor
  · rw [layer_moment p _ _ k (by
      intro x hx
      obtain ⟨hX,hc⟩ := r.lostA hx
      rw [h.low _ hX] at hc
      omega)]
    apply hx.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr
      (by exact_mod_cast (show k ≤ r.S.card by omega)))
    rw [← left_loss h,← (H r.f).1,← (H (lower r.f D)).1,← congrArg Prod.fst r.rows]
    exact lost_mass hd _ _
  · rw [layer_moment q _ _ l (by
      intro x hx
      obtain ⟨hX,hc⟩ := r.lostB hx
      rw [h.upper ((raise_iff h.absent _).mp hX)] at hc
      omega)]
    apply hy.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr
      (by exact_mod_cast (show l ≤ r.S.card by omega)))
    rw [← right_loss h he,← (H r.f).2,← (H (raise r.f a D)).2,← congrArg Prod.snd r.rows]
    exact lost_mass hd.symm _ _

theorem active_swap (R : Rows n) : active (R.2,R.1) = active R := by
  ext i
  simp only [active,mem_filter]
  apply and_congr_right
  intro _
  exact exists_congr fun _ => not_congr and_comm

theorem extend_moment {A B : Family n} {S U : Point n} {b : ℝ}
    (hd : Domain n t p q) (hw : Wins t p q (A,B)) (hs : S ⊆ U)
    (hu : U ⊆ active (A,B))
    (h : (S.card : ℝ)*(1-q)*mu p A + b ≤ moment p A S) :
    (U.card : ℝ)*(1-q)*mu p A + b ≤ moment p A U := by
  have h' := posterior_sum hd hw (show U \ S ⊆ active (A,B) from sdiff_subset.trans hu)
  rw [moment_sum] at h h' ⊢
  have e := sum_sdiff (f := fun j => mu p (present j A)) hs
  have he : ((U \ S).card : ℝ) + S.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  rw [← he,← e]
  linarith only [h,h']

/-- Proposition on conditional means, with both denominators cleared. -/
theorem means (hd : Domain n t p q) (hw : Wins t p q R)
    (r : Representation t R) (U : Point n) (hs : r.S ⊆ U) (hu : U ⊆ active R) :
    let ρ := (components t r.S.card r.f : ℝ)
    (U.card : ℝ)*(1-q)*mu p R.1 + ρ*(((t : ℝ)-1)*mu p R.1) ≤ moment p R.1 U ∧
    (U.card : ℝ)*(1-p)*mu q R.2 + ρ*(((t : ℝ)-1)*mu q R.2) ≤ moment q R.2 U := by
  obtain ⟨Z,a,ha,_⟩ := r.flat
  have hi : r.e a ∈ active R := by
    have hm : r.e a ∈ univ.map r.e := mem_map.mpr ⟨_,mem_univ _,rfl⟩
    rw [r.tail] at hm
    exact (mem_sdiff.mp hm).1
  constructor
  · apply extend_moment hd hw hs hu
    exact sliced_exchange hd hw r.coreA hi r.lossA (traceOn r.e)
      (r.lossA_sub ha) (fun X hx => (component_moments hd hw r ha X hx).1)
  · apply extend_moment hd.symm (wins_symm hw) hs (by rwa [active_swap R])
    exact sliced_exchange hd.symm (wins_symm hw) r.coreB
      (show r.e a ∈ active (R.2,R.1) by rwa [active_swap R]) (r.lossB a)
      (fun x => ((traceOn r.e x)ᶜ).erase a) (r.lossB_sub ha)
      (fun X hx => (component_moments hd hw r ha X hx).2)
end CrossBiased
