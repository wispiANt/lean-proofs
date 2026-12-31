module
public import OneSymbol.Rate
public import OneSymbol.Transport

@[expose] public noncomputable section
namespace OneSymbol
open Finset SpreadLemma

abbrev Sites (n : ℕ) := Finset (Fin n)
variable {n : ℕ} {p : ℝ}

def avg (p : ℝ) (f : Sites n → ℝ) := ∑ W, biasedW p W * f W

theorem avg_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Sites n → ℝ}
    (h : ∀ W, f W ≤ g W) : avg p f ≤ avg p g :=
  sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (h W) (biasedW_nonneg hp hp1 W)

@[simp] theorem avg_const (p c : ℝ) : avg p (fun _ : Sites n => c) = c := by
  unfold avg
  rw [← sum_mul,sum_biasedW,one_mul]

theorem avg_add (p : ℝ) (f g : Sites n → ℝ) :
    avg p (fun W => f W + g W) = avg p f + avg p g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_sum {α : Type} (p : ℝ) (s : Finset α) (f : α → Sites n → ℝ) :
    avg p (fun W => ∑ i ∈ s, f i W) = ∑ i ∈ s, avg p (f i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

theorem avg_div (p c : ℝ) (f : Sites n → ℝ) :
    avg p (fun W => f W / c) = avg p f / c := by
  simp [avg,Finset.sum_div,mul_div_assoc]

theorem avg_exists (hp : 0 ≤ p) (hp1 : p ≤ 1) {f : Sites n → ℝ} {c : ℝ}
    (h : avg p f < c) : ∃ W, f W < c := by
  by_contra! hn
  exact h.not_ge ((avg_const p c).symm.le.trans (avg_mono hp hp1 hn))

theorem avg_perm (p : ℝ) (f : Sites n → ℝ) (g : Equiv.Perm (Fin n)) :
    avg p (fun W => f (W.map g.toEmbedding)) = avg p f := by
  let e : Sites n ≃ Sites n := {
    toFun := fun W => W.map g.toEmbedding
    invFun := fun W => W.map g.symm.toEmbedding
    left_inv := by intro W; ext; simp
    right_inv := by intro W; ext; simp }
  apply Fintype.sum_equiv e
  intro W
  simp [biasedW,e]

theorem avg_compl (p : ℝ) (f : Sites n → ℝ) :
    avg p (fun W => f Wᶜ) = avg (1-p) f := by
  let e : Sites n ≃ Sites n := ⟨(fun V => Vᶜ),(fun V => Vᶜ),compl_compl,compl_compl⟩
  apply Fintype.sum_equiv e
  intro W
  change biasedW p W * f Wᶜ = biasedW (1-p) Wᶜ * f Wᶜ
  have h : W.card ≤ n := by simpa using W.card_le_univ
  rw [biasedW,biasedW,card_compl,Fintype.card_fin,Nat.sub_sub_self h,
    sub_sub_cancel,mul_comm (p^W.card)]

/-- Difference of independent product samples has a product law. -/
theorem avg_sdiff (p : ℝ) (f : Sites n → ℝ) :
    avg p (fun W => avg p (fun V => f (V \ W))) = avg (p * (1-p)) f := by
  have he (W V : Sites n) : V \ W = (W ∪ Vᶜ)ᶜ := by
    ext
    simp [and_comm]
  simp_rw [he]
  have hx (W : Sites n) :
      avg p (fun V => f (W ∪ Vᶜ)ᶜ) = avg (1-p) (fun Z => f (W ∪ Z)ᶜ) :=
    avg_compl p (fun Z => f (W ∪ Z)ᶜ)
  simp_rw [hx]
  unfold avg
  simp_rw [mul_sum, ← mul_assoc]
  rw [convolution_two p (1-p) (fun Z => f Zᶜ)]
  exact (avg_compl _ f).trans (by ring_nf; rfl)

theorem avg_hit (p : ℝ) (i : Fin n) :
    avg p (fun W : Sites n => if i ∈ W then 1 else 0) = p := by
  simpa [avg,mul_ite] using sum_biasedW_superset p ({i} : Sites n)

theorem inter_count (U V : Sites n) :
    ((U ∩ V).card : ℝ) = ∑ i ∈ U, if i ∈ V then (1 : ℝ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter]

theorem avg_inter (p : ℝ) (U : Sites n) :
    avg p (fun W => ((U ∩ W).card : ℝ)) = U.card * p := by
  simp_rw [inter_count]
  rw [avg_sum p U (fun i W => if i ∈ W then 1 else 0)]
  simp [avg_hit]

end OneSymbol
