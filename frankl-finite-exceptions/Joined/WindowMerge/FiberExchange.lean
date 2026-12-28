module

public import Mathlib.Algebra.BigOperators.Field
public import Joined.WindowMerge.PairProductSwap

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

private theorem swap_membership {α : Type*} [DecidableEq α] (S : Finset α)
    (i j : α) (h : i ∈ S ↔ j ∈ S) (x : α) :
    Equiv.swap i j x ∈ S ↔ x ∈ S := by
  by_cases hi : x = i
  · subst x; simpa using h.symm
  by_cases hj : x = j
  · subst x; simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Average the label transposition over the fixed-set fiber. Both
same-side position estimates use only the within-fiber comparison. -/
theorem fiber_log_exchange {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (U A B : Ω → Finset α) (f : Ω → ℝ) (v : α → ℝ) (c u : ℝ) (n : ℕ)
    (hu : 0 ≤ u) (hu' : u ≤ 1/64) (hclip : ∀ i j, |c*(v i-v j)| ≤ u)
    (hf : ∀ p, 0 ≤ f p)
    (hmarks : ∀ p, A p ⊆ U p ∧ B p ⊆ (U p)ᶜ ∧ (A p).card = n ∧ (B p).card = n)
    (e : α → α → Ω ≃ Ω)
    (hmem : ∀ i j p x, x ∈ U (e i j p) ↔ Equiv.swap i j x ∈ U p)
    (hA : ∀ i j p, j ∈ A (e i j p) ↔ i ∈ A p)
    (hB : ∀ i j p, j ∈ B (e i j p) ↔ i ∈ B p)
    (hswap : ∀ i j p, (1-8*u)*f p ≤ f (e i j p) ∧ f (e i j p) ≤ (1+8*u)*f p ∧
      (j ∉ A p → i ∉ B p →
        let m := (if i ∈ A p then (1:ℝ) else 0)+(if j ∈ B p then (1:ℝ) else 0)
        let q := c*(v i-v j)
        |f (e i j p)-f p*(1-q*m)| ≤ f p*(10*u*|q|)*m))
    (S T : Finset α) (i j : α) (hi : i ∈ S) (hj : j ∉ S)
    (hT : ∀ x, x ∈ T ↔ Equiv.swap i j x ∈ S)
    (hn₁ : n ≤ S.card) (hn₂ : n ≤ (Sᶜ).card) :
    let N (V : Finset α) := ∑ p, if U p = V then f p else 0
    let q := c*(v i-v j)
    let m₀ := (n:ℝ)/S.card+(n:ℝ)/(Sᶜ).card
    0 < N S → 0 < N T →
    |Real.log (N T)-Real.log (N S)+q*m₀| ≤ 52*u*|q| *m₀ := by
  intro N q m₀ hNS hNT
  let w p := if U p = S then f p/N S else 0
  have hw p : 0 ≤ w p := by unfold w; split; exact div_nonneg (hf p) hNS.le; exact le_rfl
  have hn : ∑ p, w p = 1 := by
    simpa only [N,w,Finset.sum_div,ite_div,zero_div] using div_self hNS.ne'
  have hiff (a b : α) (V : Finset α) (hV : ∀ x, x ∈ V ↔ Equiv.swap a b x ∈ S)
      (p : Ω) : U (e a b p) = V ↔ U p = S := by
    constructor
    · intro he
      ext x
      have h := hmem a b p (Equiv.swap a b x)
      simpa only [he,hV,Equiv.swap_apply_self] using h.symm
    · intro he
      ext x
      rw [hmem,he,hV]
  have hsame a b (hab : a ∈ S ↔ b ∈ S) p :
      (1-8*u)*w p ≤ w (e a b p) ∧ w (e a b p) ≤ (1+8*u)*w p := by
    have h := hiff a b S (fun x => (swap_membership S a b hab x).symm) p
    by_cases hp : U p = S
    · simp only [w,ite_eq_left hp,ite_eq_left (h.mpr hp),← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right (hswap a b p).1 hNS.le,
        div_le_div_of_nonneg_right (hswap a b p).2.1 hNS.le⟩
    · simp only [w,ite_eq_right hp,ite_eq_right (mt h.mp hp),mul_zero,le_refl,and_self]
  have hs p (hp : w p ≠ 0) : U p = S := by
    by_contra he
    simp [w,he] at hp
  have ha := marked_fiber_probability w A S i n (8*u) hi hn
    (fun p hp => ⟨by rw [← hs p hp]; exact (hmarks p).1,(hmarks p).2.2.1⟩)
    (fun a h => ⟨e i a,fun p => ⟨hA i a p,hsame i a (iff_of_true hi h) p⟩⟩)
  have hb := marked_fiber_probability w B Sᶜ j n (8*u) (Finset.mem_compl.mpr hj) hn
    (fun p hp => ⟨by rw [← hs p hp]; exact (hmarks p).2.1,(hmarks p).2.2.2⟩)
    (fun a h => ⟨e j a,fun p => ⟨hB j a p,hsame j a
      (iff_of_false hj (Finset.mem_compl.mp h)) p⟩⟩)
  let X p : ℝ := if i ∈ A p then 1 else 0
  let Y p : ℝ := if j ∈ B p then 1 else 0
  let m := (∑ p, w p*X p)+(∑ p, w p*Y p)
  have hmn : 0 ≤ m := by
    unfold m X Y
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro p _ <;>
      apply mul_nonneg (hw _) <;> split <;> norm_num
  have hmark : |m-m₀| ≤ 8*u*m := by
    unfold m m₀
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    rw [mul_add]
    simpa only [X,Y,mul_ite,mul_one,mul_zero] using add_le_add ha hb
  have hm₀ : m₀ ∈ Set.Icc (0:ℝ) 2 := by
    have h₁ : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    have h₂ : 0 < ((Sᶜ).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨j,Finset.mem_compl.mpr hj⟩
    unfold m₀
    refine ⟨by positivity,?_⟩
    rw [show (2:ℝ)=1+1 by norm_num]
    exact add_le_add ((div_le_one h₁).mpr (by exact_mod_cast hn₁))
      ((div_le_one h₂).mpr (by exact_mod_cast hn₂))
  let W p := if U p = S then 1/N S else 0
  let new p := if U p = S then f (e i j p) else f p*(1-q*(X p+Y p))
  have hW p : 0 ≤ W p := by unfold W; split <;> positivity
  have heq p : W p*f p = w p := by
    by_cases h : U p = S <;> simp [w,W,h,div_eq_mul_inv,mul_comm]
  have hr := tilt_factor_exchange_average W f new X Y q (10*u*|q|)
    hW (by simp only [heq,hn]) (by
      intro p
      by_cases hp : U p = S
      · have h₁ : j ∉ A p := fun h => hj (hp ▸ (hmarks p).1 h)
        have h₂ : i ∉ B p := fun h => Finset.mem_compl.mp ((hmarks p).2.1 h) (hp.symm ▸ hi)
        rw [show new p = f (e i j p) from ite_eq_left hp]
        exact (hswap i j p).2.2 h₁ h₂
      · rw [show new p = _ from ite_eq_right hp,sub_self,abs_zero]
        exact mul_nonneg (mul_nonneg (hf p) (by positivity)) (by
          unfold X Y
          split_ifs <;> norm_num))
  have hsum : (∑ p, W p*new p) = N T/N S := by
    conv_rhs => unfold N
    rw [← Equiv.sum_comp (e i j) (fun p => if U p = T then f p else 0), Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : U p = S
    · simp only [W,new,ite_eq_left hp,ite_eq_left ((hiff i j T hT p).mpr hp),div_eq_mul_inv,mul_comm,one_mul,N]
    · simp only [W,new,ite_eq_right hp,ite_eq_right (mt (hiff i j T hT p).mp hp),zero_mul,zero_div]
  simp only [hsum,heq] at hr
  exact log_density_exchange_bound _ _ q m m₀ u hNS hNT hu' (hclip i j) hmn hm₀ hmark hr

end
end WindowMerge
