module

public import GeneralPosition.Scale
public import GeneralPosition.Loss
public import GeneralPosition.Quadratic

@[expose] public section

open Finset
namespace Cascade
namespace Scalar

theorem pay {S G F i y N t h u R : ℕ} {x A : ℝ}
    (hq : (↑(F*F) : ℝ)*x*x + ↑(i*G*((h+1)*S+(u-1)*R)*S : ℕ)*x ≤
      (↑(S*G) : ℝ)*x*x + ↑(i*y*S^4 : ℕ))
    (he : x^2 ≤ S*(i:ℝ)*A)
    (hl : (S:ℝ)*G*A ≤ (S:ℝ)^3*N + (↑(h+1) : ℝ)*((S:ℝ)*G*x) +
      (↑(u-1) : ℝ)*((R:ℝ)*G*x))
    (hn : i*(y+N) ≤ t*t) :
    (F:ℝ)*x ≤ (S:ℝ)^2*t := by
  apply le_of_sq_le_sq _ (by positivity)
  have ha : (i:ℝ)*(y+N) ≤ (t:ℝ)*t := by exact_mod_cast hn
  push_cast at hq hl
  linarith only [hq,mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ S*(G:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ S*(i:ℝ) by positivity),
    mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ (S:ℝ)^4 by positivity)]

end Scalar

namespace Failure
open Scalar
variable {d r k : ℕ} (f : Failure d r k)

def Depth (q : ℕ) (z : ℕ → ℝ) (h F : ℕ) :=
  ∀ i ∈ low f.rank q 1, ∀ P : Finset (Fin r), ∀ D : Finset (Point d),
    P.card ≤ h → (∀ j ∈ P, f.rank j ≤ f.rank i) → i ∉ P →
    D ⊆ f.pool → D.card ≤ h*(f.rank i+1) → f.Unblocked D i →
    (F:ℝ)*z (f.rank i) ≤ (scale:ℝ)^2*(f.release P D i).card

theorem zero_depth (q h) (z : ℕ → ℝ) : f.Depth q z h 0 := by
  intro i _ P D _ _ _ _ _ _
  simp only [Nat.cast_zero,zero_mul]
  positivity

variable {a q Z n h F G : ℕ} {z : ℕ → ℝ}

theorem depth_step (ha : a ≤ transverse f.X f.x) (hn : n ≤ f.U.ncard)
    (hz : Profile f.rank q Z z) (hg : f.Depth q z (h+1) G)
    (hc : ∀ i, 1 ≤ i → i ≤ q → ∃ start R, depth a q n h Z F G i start R = true) :
    f.Depth q z h F := by
  classical
  intro i hl P D hp hprior hi hd hd' hu
  let s := f.rank i
  let t := (f.release P D i).card
  let y := max (s+1) (n-h*(s+1))
  let u := (h+1)*(s+1)
  obtain ⟨hs,hq⟩ := (mem_low _ _).mp hl
  obtain ⟨start,R,ht⟩ := hc s hs hq
  obtain ⟨A,hA,hcA⟩ := show f.Unblocked D i from hu
  have hsize : A.card = s+1 := hcA.1.trans (by rw [(f.row i).supp.rank,f.coe_support];rfl)
  have hy : y ≤ (f.pool \ D).card := by
    apply max_le (hsize.symm.trans_le (card_le_card hA))
    rw [card_sdiff_of_subset hd,show f.pool.card = f.U.ncard from
      (Set.ncard_eq_toFinset_card _ f.finite).symm]
    exact tsub_le_tsub hn hd'
  rcases depth_sound ht (hz.nn _) (hz.le s hs hq) with hm|⟨⟨_,hm,hb,hr⟩,hpay⟩
  · have hb := (f.path_common P D i hi hd hu).trans (min_le_left _ _)
    have he : s*(s+1)*(y-s) ≤ t*t :=
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hy s)).trans
        (hb.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    have hh := hm.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right (scale^4) he) : _)
    apply le_of_sq_le_sq _ (by positivity)
    push_cast at hh
    change ((F:ℝ)*z s)^2 ≤ ((scale:ℝ)^2*t)^2
    linarith only [hh]
  have hc' : (D ∪ A).card ≤ u := (card_union_le _ _).trans (by
    unfold u;rw [Nat.add_mul,one_mul,← hsize];exact Nat.add_le_add_right (by rwa [hsize]) _)
  let J := low f.rank q s
  let w := fun j => (scale:ℝ)*G*z (f.rank j)
  have hj (j) (hj : j ∈ J) := (mem_low _ _).mp hj
  have hw (j) (hj' : j ∈ J) (hmem : j ∈ insert i P) : w j ≤ (scale:ℝ)*G*z s := by
    have hle : f.rank j ≤ s := (mem_insert.mp hmem).elim (fun he => he ▸ le_rfl) (hprior j)
    unfold w
    rw [le_antisymm hle (hj j hj').1]
  have hw' (j) (hj' : j ∈ J) : w j ≤ (R:ℝ)*G*z s := by
    have he := hz.compare hs (hj j hj').1 (hj j hj').2 hr
    unfold w
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) G)]
  have hw'' (j) (hj' : j ∈ J) (hmem : j ∉ insert i P) (hu' : f.Unblocked (D ∪ A) j) :
      w j ≤ (scale:ℝ)^3*(f.release (insert i P) (D ∪ A) j).card := by
    have hle := (hj j hj').1
    have he := hg j ((mem_low _ _).mpr ⟨hs.trans hle,(hj j hj').2⟩) (insert i P) (D ∪ A)
      ((card_insert_le _ _).trans (Nat.add_le_add_right hp _))
      (by
        intro l hl
        rcases mem_insert.mp hl with rfl|hl
        · exact hle
        exact (hprior l hl).trans hle)
      hmem (union_subset hd (hA.trans sdiff_subset))
      (hc'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hle _))) hu'
    unfold w
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) scale)]
  have hx := hz.nn s
  obtain ⟨N,hN,hW⟩ := f.exchange hi hd hA hcA J hj hp hc' (by unfold u; exact Nat.mul_pos (by omega) (by omega))
    (hm.trans ha) (hb.trans ha) (a := (scale:ℝ)*G*z s) (b := (R:ℝ)*G*z s)
    w (by positivity) (by positivity) hw hw' hw''
  unfold w at hW
  rw [← mul_sum] at hW
  exact pay hpay (hz.suffix s hs hq) hW
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right hy N)).trans
      ((hN.trans (min_le_left _ _)).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))

end Failure
end Cascade
