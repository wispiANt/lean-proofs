module

public import BollobasScott.RankFourFull.Quadratic

@[expose] public section

namespace BollobasScott.RankFour.Full.Mix
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ} {S : Finset E} {A : E → Finset ι} {w b : E → ℝ}

/-- After removing one coordinate, at most one coefficient becomes constant. -/
lemma decompose (hw : 0 ≤ w) (d : Distinct S A)
    (typ : ∀ e ∈ S, A e = ∅ ∧ b e = 0 ∨ Top μ u (A e) (b e) 2) :
    ∃ Q ⊆ S, ∃ a : ℝ, 0 ≤ a ∧ (∀ e ∈ Q, Top μ u (A e) (b e) 2) ∧
      poly S A w = (fun s => a + poly Q A w s) ∧
      a^2 + N Q w ^2 = N S w ^2 ∧ mass S b w = mass Q b w := by
  classical
  let C := S.filter fun e => A e = ∅
  let Q := S.filter fun e => ¬ A e = ∅
  have split (f : E → ℝ) : ∑ e ∈ C, f e + ∑ e ∈ Q, f e = ∑ e ∈ S, f e :=
    sum_filter_add_sum_filter_not S _ f
  have mem (e) (he : e ∈ C) : A e = ∅ := (mem_filter.mp he).2
  have zero (e) (he : e ∈ C) : b e = 0 := by
    rcases typ e (mem_filter.mp he).1 with z|t
    · exact z.2
    · have bad := t.1
      simp [mem e he] at bad
  refine ⟨Q,filter_subset _ _,∑ e ∈ C, w e,sum_nonneg (fun e _ => hw e),?_,?_,?_,?_⟩
  · intro e he
    exact (typ e (mem_filter.mp he).1).resolve_left fun z => (mem_filter.mp he).2 z.1
  · funext s
    unfold poly
    rw [← split]
    congr 1
    exact sum_congr rfl fun e he => by simp [chi,mem e he]
  · rw [N_sq,N_sq,normSq,normSq,← split]
    congr 1
    rcases C.eq_empty_or_nonempty with z|⟨e,he⟩
    · simp [z]
    have eq : C = {e} := by
      ext f
      rw [mem_singleton]
      exact ⟨fun hf => d f (mem_filter.mp hf).1 e (mem_filter.mp he).1
        ((mem f hf).trans (mem e he).symm),fun eq => eq.symm ▸ he⟩
    simp [eq]
  · unfold mass
    rw [← split,sum_eq_zero (s := C) (fun e he => by rw [zero e he,mul_zero]),zero_add]

lemma scalar_slice {v z n a W : ℝ} (hv : 0 ≤ v) (cap : v ≤ 225/1000)
    (nn : 0 ≤ n) (p : 0 ≤ W) (eq : a^2+z^2=n^2) :
    a^2+2*a*(v*W)+(z+√v*W)^2 ≤ n^2+(√v*W)^2+111/50*(√v*W)*n := by
  have aux : z+√v*a ≤ 111/100*n := by
    apply le_of_sq_le_sq _ (by positivity)
    have cs : (z+√v*a)^2 + (a-√v*z)^2 = (1+v)*n^2 := by
      rw [← eq]
      linarith only [congrArg (fun t => (a^2+z^2)*t) (Real.sq_sqrt hv)]
    linarith only [cs,sq_nonneg (a-√v*z),mul_le_mul_of_nonneg_right cap (sq_nonneg n),sq_nonneg n]
  linarith only [mul_le_mul_of_nonneg_left aux (show 0 ≤ √v*W by positivity),eq,
    congrArg (fun t => t*a*W) (Real.sq_sqrt hv)]

lemma moment_add (h : Fixed u μ) (a : ℝ) (P : State ι → ℝ) :
    moment μ (fun s => a+P s) = a^2+2*a*mean μ P+moment μ P := by
  have eq : a^2 = ∑ s, μ s * a^2 := by rw [← sum_mul,h.mass,one_mul]
  unfold moment mean
  rw [eq,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem slice (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (hw : 0 ≤ w) (d : Distinct S A)
    (typ : ∀ e ∈ S, A e = ∅ ∧ b e = 0 ∨ Top μ u (A e) (b e) 2)
    {B R : ℝ} {G : State ι → ℝ} (hp : 0 ≤ B)
    (hb : ∀ e ∈ S, A e ≠ ∅ → B ≤ b e)
    (hg : 0 ≤ dot μ u G) (hr : 0 ≤ R) (small : moment μ G ≤ R^2) :
    moment μ (poly S A w) ≤ normSq S w + (√(moment μ u)*mass S b w)^2 +
      111/50*(√(moment μ u)*mass S b w)*N S w ∧
    -B * dot μ (fun s => u s*G s) (poly S A w) ≤ √(moment μ u)*mass S b w*R := by
  obtain ⟨Q,sub,a,ha,top,eq,norm,tot⟩ := decompose hw d typ
  have hq (e) (he : e ∈ Q) : B ≤ b e := by
    apply hb e (sub he)
    intro z
    have c := (top e he).1
    simp [z] at c
  have nn := mass_nn (w := w) (fun e _ => hw e) (fun e he => hp.trans (hq e he))
  rw [eq,tot,← N_sq]
  constructor
  · rw [moment_add h]
    refine le_trans ?_ (scalar_slice h.pos.le h.cap (N_nn _ _) nn norm)
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (quadratic_mean h mono hw top) (by positivity)))
      (quadratic h mono hw (fun e he f hf => d e (sub he) f (sub hf)) top)
  · have bound := cross h G (poly Q A w) nn hr (poly_cap hp hw hq A) small
    have dist : dot μ (fun s => u s*G s) (fun s => a+poly Q A w s) =
        a * dot μ u G + dot μ (fun s => u s*G s) (poly Q A w) := by
      simp only [dot,mean,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [dist]
    linarith only [bound,mul_nonneg (mul_nonneg hp ha) hg]

end
end BollobasScott.RankFour.Full.Mix
