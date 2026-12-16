module

public import KLM.System
public import KLM.Convolution

@[expose] public section

noncomputable section
namespace KLM.Connected
open Finset
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma local_count (f : G → ℚ) (s : G) :
    avg (fun u : Local G => ∏ i, f (part s u i)) = groupAvg f s := by
  rw [avg_prod]
  apply avg_congr; intro t
  rw [avg_prod]
  have aux : avg (fun z : C → G => ∏ j, f (t + z j) * f (z j)) = R f t ^ 5 := by
    simpa [C,R,mul_comm] using avg_pi (fun _ : C => fun z => f (t+z) * f z)
  simp only [Fintype.prod_prod_type,Fintype.prod_option,Fintype.prod_bool,part]
  simp_rw [avg_left,aux,avg_right]
  exact mul_comm _ _

theorem count (f : G → ℚ) :
    avg (fun p : Params G => ∏ i, f (param p i)) = triples (groupAvg f) := by
  rw [avg_prod]
  apply avg_congr; intro s
  rw [avg_prod]
  apply avg_congr; intro t
  let g (i : B) (u : Local G) := ∏ j, f (part (![s,t,-s-t] i) u j)
  simp only [param,Fintype.prod_prod_type (fun i : I => _)]
  change avg (fun w : B → Local G => ∏ i, g i (w i)) = _
  rw [avg_pi g]
  simp [g,local_count,Fin.prod_univ_succ,mul_assoc]

lemma coord {n : ℕ} (p : Params (Space n)) (j : Fin n) :
    P (fun i => param p i j) := by
  let u : Params F := (p.1 j,p.2.1 j,fun i =>
    ((p.2.2 i).1 j,(p.2.2 i).2.1 j,fun k => (p.2.2 i).2.2 k j))
  convert valid u using 1
  funext i
  rcases i with ⟨i,(_|l),(_|_)⟩ <;> fin_cases i <;> rfl

theorem sidorenko : Sidorenko P 13 := by
  intro n A
  apply sufficient P A 13 (@param (Space n) _) param_inj coord
  · rw [num_vars]
    simp only [Params,Local,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    ring
  by_cases h : #A = 0
  · rw [num_vars,avg_ind,h,Nat.cast_zero,zero_div,zero_pow (by decide : 36 ≠ 0)]
    exact avg_nn fun p => prod_nonneg fun i _ => ind_nn _ _
  let d := avg (ind A)
  have pos : 0 < d := by unfold d; rw [avg_ind]; positivity
  let f (i : Space n) := d⁻¹ * ind A i
  have hf (i) : 0 ≤ f i := mul_nonneg (by positivity) (ind_nn _ _)
  have mean : avg f = 1 := by
    unfold f; rw [avg_left]; exact inv_mul_cancel₀ pos.ne'
  have b := group_bound f hf mean
  rw [← count] at b
  have eq : ind A = fun i => d * f i := by
    funext i
    unfold f; rw [mul_inv_cancel_left₀ pos.ne']
  change d ^ Fintype.card I ≤ _
  conv => rhs; rw [eq]
  simp only [prod_mul_distrib,prod_const,card_univ,avg_left]
  exact le_mul_of_one_le_right (by positivity) b

end KLM.Connected
