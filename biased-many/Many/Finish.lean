module

-- Adapted from EF.Assembly and EF.WeightedDiagonal under Apache-2.0.
public import Many.Maximal
public import Many.Product

@[expose] public section

open Finset
namespace EF
open Weighted
variable {n r t : ℕ}
theorem Reachable.constant {F : Family n} {G : Fin r → Family n}
    (h : Reachable (fun _ => F) G) : ∃ H, ∀ i, G i = H := by
  induction h with
  | refl => exact ⟨_,fun _ => rfl⟩
  | @next _ x y _ _ ih =>
    obtain ⟨H,he⟩ := ih
    exact ⟨shift x y H,fun i => by simp [he]⟩

theorem diagonal_bound (r n t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (p : ℝ) (hp : 1/2 < p) (hp' : p < 1) (hc : 5 ≤ r*(1-p)) :
    DiagonalResult p r n t := by
  have h0 : 0 < p := by linarith
  have hq : 0 < odds p := div_pos (by linarith) h0
  have rp : 0 < r := by omega
  refine ⟨diagonal_attained rp hn h0, fun F hf => ?_⟩
  suffices topV p r n t ≤ μ p F →
      ∃ i ≤ (n-t)/r, V p r t i = topV p r n t ∧ Shape r t i F by
    refine ⟨?_,fun e => this e.ge,?_⟩
    · by_contra! l
      obtain ⟨i,_,e,g⟩ := this l.le
      exact l.ne ((g.value h0).trans e).symm
    · rintro ⟨i,_,e,g⟩
      exact (g.value h0).trans e
  intro big
  let q := odds p
  let E := down (dual F)
  have hu : UnionBound (n-t) (fun _ : Fin r => E) := ((cross_iff hn _).mp hf).downward
  obtain ⟨G,hg,hs⟩ := shift_exists (fun _ : Fin r => E)
  obtain ⟨H,hH⟩ := hg.constant
  obtain ⟨hc',hd,he⟩ := hg.invariants hu (fun _ => down_closed _) q
  rw [show G = (fun _ => H) from funext hH] at hc'
  simp only [hH] at hd he hs
  let i : Fin r := ⟨0,by omega⟩
  have sub : dual F ⊆ E := down_contains _
  have l := (mono hq sub).trans_eq (he i).symm
  have vmax a (ha : t+r*a ≤ n) : V p r t a ≤ topV p r n t :=
    le_sup' (V p r t) (mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le rp).mpr (by rw [Nat.mul_comm];omega))))
  rw [measure_dual h0] at big
  have all a (ha : t+r*a ≤ n) : single q r n t a ≤ weight q H := by
    apply le_of_mul_le_mul_left _ (pow_pos h0 n)
    unfold q
    rw [single_normal h0 ha]
    exact (vmax a ha).trans (big.trans (mul_le_mul_of_nonneg_left l (by positivity)))
  obtain ⟨a,ha,ballH⟩ := Tail.maximal hp hp' hc rp (hs i) (hd i) hc' ht hn all
  let C := Tail.front n (t+r*a)
  have c : C.card = t+r*a := Tail.front_card ha
  have v : p^n * weight q H = V p r t a := by
    rw [ballH,weight_ball,Tail.front_card ha,Nat.sub_add_eq]
    exact single_normal h0 ha
  have eq := (vmax a ha).antisymm ((big.trans
    (mul_le_mul_of_nonneg_left l (pow_pos h0 n).le)).trans_eq v)
  have eF := rigid hq sub (show weight q E ≤ weight q (dual F) by
    rw [← he i]
    apply le_of_mul_le_mul_left _ (pow_pos h0 n)
    exact (v.trans eq).trans_le big)
  have sum : n-C.card + (∑ _ : Fin r, a) = n-t := by
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  obtain ⟨B,hv,hball⟩ := hg.recover hr hu (fun _ => down_closed _) (by omega) sum
    (fun j => (hH j).trans ballH)
  refine ⟨a,(Nat.le_div_iff_mul_le rp).mpr (by rw [Nat.mul_comm];omega),eq,B,hv.trans c,?_⟩
  rw [← dual_dual F,eF,hball i,← dual_omissions,dual_dual]
end EF
