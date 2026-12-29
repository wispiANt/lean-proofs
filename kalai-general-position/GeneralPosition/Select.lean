module

public import GeneralPosition.Middle
public import GeneralPosition.Groups

@[expose] public section

open Finset
namespace Cascade.Failure
noncomputable section
variable {d r k c an ad U : ℕ} (f : Failure d r k) {J I : Finset (Fin r)}

def Bucket (J : Finset (Fin r)) (c U : ℕ) :=
  (∀ j ∈ J, c ≤ f.rank j) ∧ ∀ I ⊆ J,
    (↑(∑ i ∈ I, (f.rank i+1)):ℝ) ≤ (U:ℝ)*transverse f.X f.x/1000000+((c:ℝ)+1)*I.card

theorem bucket_above (h : 1000000*f.tail c ≤ U*transverse f.X f.x) :
    f.Bucket (f.above c) c U := by
  refine ⟨fun _ hj => (mem_filter.mp hj).2,?_⟩
  intro I _
  have he : (↑(∑ i ∈ I, (f.rank i+1)):ℝ) ≤ (f.tail c:ℝ)+((c:ℝ)+1)*I.card := by
    exact_mod_cast f.cost_bound I c
  have hs : 1000000*(f.tail c:ℝ) ≤ (U:ℝ)*transverse f.X f.x := by exact_mod_cast h
  linarith

theorem bucket_seven : f.Bucket f.sevens 7 0 := by
  have hr (j) (hj : j ∈ f.sevens) : f.rank j = 7 := (mem_filter.mp hj).2
  refine ⟨fun j hj => (hr j hj).ge,?_⟩
  intro I hi
  rw [sum_congr rfl (g := fun _ => 8) (fun j hj => by rw [hr j (hi hj)]),
    sum_const,smul_eq_mul]
  push_cast
  linarith

theorem bucket_cost (hd : 400000 ≤ transverse f.X f.x) (hb : MiddleBound c an ad U)
    (h : f.Bucket J c U) (hi : I ⊆ J) (ht : an*I.card ≤ 13*an+ad*transverse f.X f.x) :
    c*I.card ≤ ∑ i ∈ I, (f.rank i+1) ∧
    ∑ i ∈ I, (f.rank i+1) ≤ transverse f.X f.x := by
  refine ⟨?_,?_⟩
  · rw [mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i ih => (h.1 i (hi ih)).trans (Nat.le_succ _)
  obtain ⟨_,hc,ha,had,_,hm,hu⟩ := hb.1
  let D : ℝ := transverse f.X f.x
  have hD : 400000 ≤ D := by unfold D;exact_mod_cast hd
  have ht' : (an:ℝ)*I.card ≤ 13*an+ad*D := by unfold D;exact_mod_cast ht
  have hm' : 2*((c:ℝ)+1)*ad ≤ (an:ℝ) := by exact_mod_cast hm
  have hc' : (c:ℝ) ≤ 23 := by exact_mod_cast hc
  have hu' : (U:ℝ) ≤ 236000 := by exact_mod_cast hu
  have hn : ((c:ℝ)+1)*I.card ≤ 13*((c:ℝ)+1)+D/2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < an by positivity)
    linarith only [mul_le_mul_of_nonneg_right hm' (show 0 ≤ D by positivity),
      mul_le_mul_of_nonneg_left ht' (show 0 ≤ (c:ℝ)+1 by positivity)]
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [h.2 I hi,hD,hc',hn,mul_le_mul_of_nonneg_right hu' (show 0 ≤ D by positivity)]

theorem middle_apply (hd : 400000 ≤ transverse f.X f.x) (hs : f.Tree)
    (hu : 1999*transverse f.X f.x ≤ 1000*f.U.ncard) (hb : MiddleBound c an ad U)
    (h : f.Bucket J c U) (hi : I ⊆ J)
    {t x : ℝ} (he : ad*x = an*t) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hm : x ≤ transverse f.X f.x) (hf : 8 < c → x = transverse f.X f.x)
    (hr : (transverse f.X f.x:ℝ) ≤ 64*(c:ℝ)^2*t)
    (hl : t+12 ≤ (I.card:ℝ)) (hh : (I.card:ℝ) ≤ 13+t)
    {D : Finset (Point d)} (hD : D ⊆ f.pool) (hres : 400000*D.card ≤ 98*transverse f.X f.x)
    {L : Family d r} (hL : f.Lists I (f.ground I \ D) L) {i : Fin r} (hj : i ∈ I)
    (hE : Edge f.X f.x (L i) (f.support i)) :
    x ≤ ((f.support i ∩ f.strict I (f.ground I \ D)).card:ℝ) ∧ x < transverse f.X f.x := by
  have ht' : (an:ℝ)*I.card ≤ 13*an+ad*transverse f.X f.x := by
    linarith only [he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) an),
      mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) ad)]
  have hc := f.bucket_cost hd hb h hi (by exact_mod_cast ht')
  have hfl := f.reserved_floor (D := D) I ((h.1 i (hi hj)).trans (Nat.sub_le _ _))
    (fun j h' => h.1 j (hi h'))
  apply hb.2 f hd hs t x he ht hx hm hf hr hL (sdiff_subset.trans (f.ground_sub I))
    hfl hl (hc.1.trans hc.2) _ i hj _ hE
  have hU : 1999*(transverse f.X f.x:ℝ) ≤ 1000*f.U.ncard := by exact_mod_cast hu
  have hR : 400000*(D.card:ℝ) ≤ 98*transverse f.X f.x := by exact_mod_cast hres
  have hM := congrArg (Nat.cast (R := ℝ)) (f.reserved_count I hD hL)
  simp only [Nat.cast_add] at hM
  linarith only [h.2 I hi,hU,hR,hM,Nat.cast_nonneg (α := ℝ) (transverse f.X f.x),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (c:ℝ)+1 by positivity)]

end
end Cascade.Failure
