module

public import BollobasScott.RankFourFull.MomentLocal

@[expose] public section

namespace BollobasScott.RankFour.Full.Mix
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι E : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ} {S : Finset E} {A : E → Finset ι} {w b : E → ℝ}

def Distinct (S : Finset E) (A : E → Finset ι) :=
  ∀ e ∈ S, ∀ f ∈ S, A e = A f → e = f

def Top (μ u : State ι → ℝ) (a : Finset ι) (p : ℝ) (n : ℕ) :=
  a.card = n ∧ 1 ≤ p ∧ ∀ i ∈ a, biases (score μ u) i ≤ p

omit [Fintype ι] in
lemma cut_distinct {T : Finset E} {i : ι} (d : Distinct S A) (sub : T ⊆ S)
    (mem : ∀ e ∈ T, i ∈ A e) : Distinct T (cut A i) := by
  intro e he f hf eq
  apply d e (sub he) f (sub hf)
  simpa only [cut,insert_erase (mem e he),insert_erase (mem f hf)]
    using congrArg (insert i) eq

lemma Top.cut_top {n : ℕ} {a : Finset ι} {p : ℝ} {i : ι}
    (t : Top μ u a p (n+1)) (hi : i ∈ a) : Top μ u (a.erase i) p n :=
  ⟨by rw [card_erase_of_mem hi,t.1,Nat.add_sub_cancel], t.2.1,
   fun j hj => t.2.2 _ (mem_of_mem_erase hj)⟩

lemma dot_comm (μ f g : State ι → ℝ) : dot μ f g = dot μ g f := by
  unfold dot
  simp only [mul_comm]

lemma dot_self (μ f : State ι → ℝ) : dot μ f f = moment μ f := by
  simp only [dot,moment,pow_two]

theorem linear (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (hw : 0 ≤ w) (d : Distinct S A) (top : ∀ e ∈ S, Top μ u (A e) (b e) 1) :
    moment μ (poly S A w) ≤ normSq S w + (√(moment μ u)*mass S b w)^2 := by
  classical
  let v := moment μ u
  have est (e) (he : e ∈ S) (f) (hf : f ∈ S) :
      dot μ (chi (A e)) (chi (A f)) ≤ (if f = e then 1 else 0) + v*b e*b f := by
    have a := (top e he).2.1
    have c := (top f hf).2.1
    have pos : 0 ≤ v := h.pos.le
    have small : v ≤ v*b e*b f := by
      exact le_trans (le_mul_of_one_le_right pos a)
        (le_mul_of_one_le_right (mul_nonneg pos (by linarith)) c)
    split
    next eq =>
      subst f
      rw [dot_self]
      have one : moment μ (chi (A e)) = 1 := by
        unfold moment mean
        convert h.mass using 1
        refine sum_congr rfl fun s _ => ?_
        dsimp only
        rw [← sq_abs,chi_abs,one_pow,mul_one]
      linarith
    next ne =>
      obtain ⟨i,hi⟩ := card_eq_one.mp (top e he).1
      obtain ⟨j,hj⟩ := card_eq_one.mp (top f hf).1
      have ij : i ≠ j := fun eq => ne (d f hf e he (by rw [hi,hj,eq]))
      rw [zero_add,hi,hj]
      simpa only [dot,chi,prod_singleton,pair] using (h.double mono ij).1.trans small
  have row (e) (he : e ∈ S) :
      dot μ (poly S A w) (chi (A e)) ≤ w e + v*b e * mass S b w := by
    rw [dot_comm,dot_poly]
    refine le_trans (sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (est e he f hf) (hw f)) ?_
    simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',ite_eq_left he,mass,mul_sum]
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [← dot_self,dot_poly,mul_pow,Real.sq_sqrt h.pos.le]
  refine le_trans (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (row e he) (hw e)) ?_
  simp only [mul_add,sum_add_distrib,normSq,pow_two]
  apply le_of_eq
  congr 1
  rw [← mul_assoc (moment μ u),show moment μ u * mass S b w = ∑ e ∈ S, v * (w e * b e) by
    rw [← mul_sum]; rfl,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma Bpos (μ u : State ι → ℝ) (j : ι) : 0 ≤ biases (score μ u) j :=
  zero_le_one.trans (FiniteSchedule.bounds _).2.2.1

theorem quadratic (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (hw : 0 ≤ w) (d : Distinct S A) (top : ∀ e ∈ S, Top μ u (A e) (b e) 2) :
    moment μ (poly S A w) ≤ (N S w + √(moment μ u)*mass S b w)^2 := by
  have hb (e) (he : e ∈ S) : 0 ≤ b e := zero_le_one.trans (top e he).2.1
  have hf (e) (he : e ∈ S) : 0 ≤ fee 1 (moment μ u) b e :=
    mul_nonneg (by positivity) (hb e he)
  rw [← one_mul (√(moment μ u) * _),← fee_sum]
  apply engine h (fun e he => card_pos.mp (by rw [(top e he).1]; decide)) hf hw
  intro T sub y hy hn j _ ih
  have sub' : touch T A j ⊆ S := (filter_subset _ _).trans sub
  have mem (e) (he : e ∈ touch T A j) : j ∈ A e := (mem_filter.mp he).2
  have top' (e) (he : e ∈ touch T A j) : Top μ u (cut A j e) (b e) 1 :=
    (top e (sub' he)).cut_top (mem e he)
  apply local_step (K := 0) j (Or.inl ⟨rfl,rfl⟩) hy (fun e he => hb e (sub he)) hn
  · simpa only [zero_mul,add_zero,grad] using linear h mono hy (cut_distinct d sub' mem) top'
  · exact cross h _ _
      (mass_nn (fun e _ => hy e) (fun e he => hb e (sub' he)))
      (add_nonneg (N_nn _ _) (mass_nn (fun e _ => hy e)
        (fun e he => hf e (sub (mem_filter.mp he).1))))
      (poly_cap (Bpos μ u j) hy (fun e he => (top e (sub' he)).2.2 j (mem e he)) _) ih

theorem quadratic_mean (h : Fixed u μ) (mono : ∀ i s, 0 ≤ deriv i u s)
    (hw : 0 ≤ w) (top : ∀ e ∈ S, Top μ u (A e) (b e) 2) :
    mean μ (poly S A w) ≤ moment μ u * mass S b w := by
  have eq : mean μ (poly S A w) = dot μ (fun _ => 1) (poly S A w) := by
    simp only [dot,one_mul]
  rw [eq,dot_poly,mass,mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp (top e he).1
  rw [eq]
  simpa [dot,chi,ij,pair] using (h.double mono ij).1.trans
    (le_mul_of_one_le_right h.pos.le (top e he).2.1)

end
end BollobasScott.RankFour.Full.Mix
