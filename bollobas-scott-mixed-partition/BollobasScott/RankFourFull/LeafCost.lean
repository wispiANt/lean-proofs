module

public import BollobasScott.RankFourFull.Mixed

@[expose] public section

namespace BollobasScott.RankFour.Full
noncomputable section
open Finset
set_option maxHeartbeats 3200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {μ u : State ι → ℝ}

def hubFactor (a : Finset ι) (s : State ι) := ∏ i ∈ a, (1+spin i s)

/-- Expected priced excess per unit of target for one slow ordinary vertex. -/
def leafExcess (μ u : State ι → ℝ) (b : ℝ) (a : Finset ι) :=
  mean μ (fun s => hubFactor a s * (1+u s)) - (1+b)

omit [Fintype ι] [DecidableEq ι] in
lemma reverse_spin (i : ι) (s : State ι) : spin i (reverse s) = -spin i s := by
  have h : s i = 0 ∨ s i = 1 := by omega
  rcases h with h|h <;> norm_num [spin,reverse,h]

omit [Fintype ι] [DecidableEq ι] in
lemma reverse_twice (s : State ι) : reverse (reverse s) = s := by
  funext i
  have q : s i = 0 ∨ s i = 1 := by omega
  rcases q with q|q <;> simp [reverse,q]

lemma mean_reverse (sym : ∀ s, μ (reverse s) = μ s) (f : State ι → ℝ) :
    mean μ (fun s => f (reverse s)) = mean μ f := by
  let eq : Equiv (State ι) (State ι) := ⟨reverse,reverse,reverse_twice,reverse_twice⟩
  simpa only [eq,Equiv.coe_fn_mk,sym,mean] using
    Equiv.sum_comp eq (fun s => μ s * f s)

lemma mean_orient (sym : ∀ s, μ (reverse s) = μ s) (f : State ι → ℝ) :
    mean μ f = mean μ (fun s => (f s+f (reverse s))/2) := by
  have id : mean μ (fun s => (f s+f (reverse s))/2) =
      (mean μ f + mean μ (fun s => f (reverse s)))/2 := by
    simp only [mean,← sum_add_distrib,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [id,mean_reverse sym]
  ring

variable (h : Fixed u μ) (sym : ∀ s, μ (reverse s) = μ s)
  (odd : ∀ s, u (reverse s) = -u s)
include h sym odd

lemma leaf_formula (b : ℝ) (a : Finset ι) :
    leafExcess μ u b a = mean μ (fun s =>
      (hubFactor a s * (1+u s)+hubFactor a (reverse s) * (1-u s))/2 - 1) - b := by
  unfold leafExcess
  rw [mean_orient sym (fun s => hubFactor a s * (1+u s))]
  simp only [odd,← sub_eq_add_neg]
  rw [show ∀ f : State ι → ℝ, mean μ (fun s => f s - 1) = mean μ f - 1 from
    fun f => by simp [mean,mul_sub,sum_sub_distrib,h.mass]]
  ring

lemma leaf_single (b : ℝ) (i : ι) :
    leafExcess μ u b {i} = cov μ u i - b := by
  rw [leaf_formula h sym odd]
  simp only [cov,mean,hubFactor,prod_singleton,reverse_spin]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma leaf_double (b : ℝ) {i j : ι} (ij : i ≠ j) :
    leafExcess μ u b {i,j} = pair μ i j + cov μ u i + cov μ u j - b := by
  rw [leaf_formula h sym odd]
  simp only [cov,pair,mean,hubFactor,prod_insert (notMem_singleton.mpr ij),prod_singleton,
    reverse_spin,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma leaf_triple (b : ℝ) {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    leafExcess μ u b {i,j,k} = linearCost μ u i j k + cubicCov μ u i j k - b := by
  rw [leaf_formula h sym odd]
  simp only [linearCost,cubicCov,cov,pair,mean,hubFactor,
    prod_insert (show i ∉ ({j,k} : Finset ι) by simp [ij,ik]),
    prod_insert (notMem_singleton.mpr jk),prod_singleton,reverse_spin,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end
end BollobasScott.RankFour.Full
