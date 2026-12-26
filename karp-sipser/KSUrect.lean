module
public import KSUrectBound
@[expose] public section

/-!
The exterior, undirected attachments to the exterior, and the S × A
rectangle use disjoint Bernoulli coordinates. The two sorts of
attachments are charged jointly, so neither direction of the double
cover is sampled twice.
-/
namespace URect
open Finset KS KSWarning KSLocal KSScalar KSRect KSAttachment KSExposure KSRandom
open Filter Topology
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V]
variable {S A T : Finset V} {n K t : ℕ} {c δ ε : ℝ}

private theorem nonneg {I : Type} [Fintype I] [DecidableEq I] {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (F : Finset I → Prop) : 0 ≤ mass p F := by
  rw [← avg_ind]
  simpa only [avg_const] using avg_mono hp hq (f := fun _ => 0) (g := fun s => ind (F s))
    (fun _ => (ind_bounds _).1)

theorem fixed_bound (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n) (hd : 0 < δ)
    (se : Small c δ ε (4 * volume K (2*t+1))) (hv : Fintype.card V = n)
    (size : A.card + 1 = S.card) (hk : (S.card : ℝ) ≤ ε*n) :
    mass (c/n) (fun z => candidate c δ ε n K t S A (U.net z)) ≤
      front (c/n) S.card A.card * Real.exp (c*alpha c + S.card*totalRate c δ) := by
  let W := S ∪ A
  let P := fun z => candidate c δ ε n K t S A (U.net z)
  let J := fun u => Internal (edges u) S A
  let p := c/n
  let x := c*alpha c + S.card*exposureRate c δ
  have pn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := div_nonneg hc pn.le
  have hq := (div_lt_one pn).mpr hcn
  have pos := nonneg hp hq.le J
  have small : c/n*S.card ≤ δ^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pn]
    refine (mul_le_mul_of_nonneg_left hk hc).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right se.internal pn.le
  refine le_trans (b := mass p J * Real.exp x) ?_ ?_
  · rw [← avg_ind,glue_avg S A W p (fun z => ind (P z))]
    refine le_trans ?_ (avg_const (V := V × V) p _).le
    apply avg_mono hp hq.le
    intro o
    by_cases ex : ∃ z u, P (glue S A W o z u)
    · obtain ⟨z₀,u₀,h⟩ := ex
      let E := U.net (glue S A W o z₀ u₀)
      have old : candidate c δ ε n K t S A E := h
      have ww : (W.card:ℝ) ≤ 2*ε*n := by
        have : (W.card:ℝ) ≤ 2*S.card := by
          exact_mod_cast (show W.card ≤ 2*S.card from (card_union_le S A).trans (by omega))
        linarith
      obtain ⟨T,ht,dis,st⟩ := old.2.1 W ww
      let Y := event (proximity W W E K (2*t+1)) (protect W A E K t) ∅ (block W T S)
      have b : mass p Y ≤ Real.exp x := attach_bound hn hc hcn hd se hv size hk old ht dis
      refine le_trans ?_ (mul_le_mul_of_nonneg_left b pos)
      rw [← avg_ind p Y,← proj_avg p (slot W),← avg_mul]
      apply avg_mono hp hq.le
      intro z
      rw [← avg_ind p J,← proj_avg p (orientMap S A) (fun u => ind (J u)),← avg_mul_right]
      apply avg_mono hp hq.le
      intro u
      by_cases ca : P (glue S A W o z u)
      · have same : outside (U.net (glue S A W o z u)) W W = outside E W W :=
          (outside_glue S A o z u).trans (outside_glue S A o z₀ u₀).symm
        obtain ⟨box,y⟩ := charge (U.rev_net _) ca same dis st (proj (slot W) z)
          (slot_glue S A o z u)
        have j : J (proj (orientMap S A) u) := internal_glue S A o z u old.1 box
        rw [ind_yes ca,ind_yes j,ind_yes (show Y (proj (slot W) z) from y),mul_one]
      · rw [ind_no ca]
        exact mul_nonneg (ind_bounds _).1 (ind_bounds _).1
    · push Not at ex
      have zero (z u : Finset (V × V)) :
          ind (P (glue S A W o z u)) = 0 := ind_no (ex z u)
      simp only [zero, avg_const]
      exact mul_nonneg pos (Real.exp_pos _).le
  · refine (mul_le_mul_of_nonneg_right (internal_mass hp hq.le size hd.le small)
      (Real.exp_pos x).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    unfold x totalRate
    exact le_of_eq (by congr 2; ring)

theorem rare_bound (hn : 0 < n) (hc : 0 ≤ c) (hcn : c < n) (hd : 0 < δ)
    (rate : ratio c δ < 1) (se : Small c δ ε (4*volume K (2*t+1)))
    (hv : Fintype.card V = n) :
    mass (c/n) (fun z : Finset (V × V) => rare c δ ε n K t (U.net z)) ≤
      (2 / n * Real.exp (c*alpha c)) * moment (ratio c δ) := by
  refine label_union (M := ⌊ε*n⌋₊) hn hv hv hc hcn.le (d := totalRate c δ) rate _
    (fun S A z => candidate c δ ε n K t S A (U.net z)) ?_ ?_
  · rintro z ⟨S,A,size,hk,h⟩
    exact ⟨S,A,size,Nat.le_floor hk,h⟩
  · intro S A size hk
    exact fixed_bound hn hc hcn hd se hv size ((Nat.cast_le.mpr hk).trans
      (Nat.floor_le (mul_nonneg se.pos.le (Nat.cast_nonneg _))))

theorem rare_tendsto (hc : 0 ≤ c) (hd : 0 < δ)
    (rate : ratio c δ < 1) (se : Small c δ ε (4*volume K (2*t+1))) :
    Tendsto (fun n : ℕ => mass (c/n) (fun z : Finset (Fin n × Fin n) =>
      rare c δ ε n K t (U.net z))) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => (2/n * Real.exp (c*alpha c)) * moment (ratio c δ))
      atTop (𝓝 0) := by
    simpa using ((KSApprox.tendsto_rate 2).mul_const (Real.exp (c*alpha c))).mul_const
      (moment (ratio c δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [KSApprox.eventually_valid c] with n hn
    exact nonneg (by positivity) ((div_le_one (Nat.cast_pos.mpr hn.1)).mpr hn.2) _
  · filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop c)] with n hn hcn
    exact rare_bound hn hc hcn hd rate se (Fintype.card_fin n)

#print axioms rare_tendsto
end
end URect
