module

public import Joined.WindowMerge.StartObservedLaw
public import Joined.WindowMerge.StartProductPairing

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

theorem one_sided_observed_marginals {ι β X Y : Type*}
    [Fintype ι] [Fintype β] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (v : Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (κ L R lo hi : ℝ)
    (F : (ι → Fin 3) → X) (G : (β → Fin 3) → Y)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i)) :
    (∀ x, (∑ y, oneSidedObservedJoint v t r κ L R hi F G x y) =
      (∑ y, oneSidedObservedJoint v t r κ L R lo F G x y)) ∧
    (∀ y, (∑ x, oneSidedObservedJoint v t r κ L R hi F G x y) =
      (∑ x, oneSidedObservedJoint v t r κ L R lo F G x y)) := by
  have he f g := one_sided_observed_start_difference v t r κ L R lo hi F G f g
  have hc f g := one_sided_start_difference_coefficient v t r κ L R lo hi f g
    hL hlohi hR hLBO hRBO side hside
  constructor
  · intro x
    have h := he (fun z => if z = x then 1 else 0) (fun _ => 1)
    rw [hc] at h
    simpa [oneSidedMarkCoefficient,Function.comp_def,Finset.sum_comm (s := (Finset.univ : Finset X)),
      Finset.sum_sub_distrib,sub_eq_zero] using h
  · intro y
    let g (z : Y) : ℝ := if z = y then 1 else 0
    have h := he (fun _ => 1) g
    rw [hc] at h
    have hcy := one_sided_triple_B_marginal_cancels v (fun a => g (G (fun _ : β => a)))
    have hsum : (∑ e : Equiv.Perm (Fin 3), oneSidedMarkCoefficient v ((fun _ : X => (1:ℝ)) ∘ F)
        (g ∘ G) side (e 0) (e 1) (e 2)) = 0 := by
      simpa only [oneSidedMarkCoefficient,Function.comp_apply,mul_one] using hcy
    rw [hsum,zero_div,mul_zero] at h
    simpa only [g,mul_one,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_zero,
      Finset.sum_sub_distrib,sub_eq_zero] using h

private theorem start_coeff_bound {ι β : Type*}
    (v : Fin 3 → ℝ) (f : (ι → Fin 3) → ℝ) (g : (β → Fin 3) → ℝ) (τ F G : ℝ)
    (hτ : 0 ≤ τ) (hF : 0 ≤ F) (hG : 0 ≤ G) (hv : ∀ a, |v a| ≤ τ)
    (hf : ∀ a, |f (fun _ => a)| ≤ 2*F) (hg : ∀ a, |g (fun _ => a)| ≤ 2*G)
    (side : Bool) (a b o : Fin 3) :
    |oneSidedMarkCoefficient v f g side a b o| ≤ 32*τ*F*G := by
  have hx (a b : Fin 3) : max (v a-v b) 0 ≤ 2*τ :=
    max_le (by linarith only [le_abs_self (v a),neg_le_abs (v b),hv a,hv b]) (by positivity)
  have hy (a b : Fin 3) : |g (fun _ => a)-g (fun _ => b)| ≤ 4*G := by
    have hh := abs_add_le (g (fun _ => a)) (-g (fun _ => b))
    rw [← sub_eq_add_neg,abs_neg] at hh
    linarith only [hh,hg a,hg b]
  have hterm (a b c u s : Fin 3) :
      |max (v a-v b) 0 * f (fun _ => c) * (g (fun _ => u)-g (fun _ => s))| ≤
        16*τ*F*G := by
    rw [abs_mul,abs_mul,abs_of_nonneg (le_max_right _ _)]
    have h₁ := mul_le_mul (hx a b) (hf c) (abs_nonneg _) (by positivity : 0 ≤ 2*τ)
    have h₂ := mul_le_mul h₁ (hy u s) (abs_nonneg _) (by positivity : 0 ≤ 2*τ*(2*F))
    exact h₂.trans_eq (by ring)
  have hfirst :
      |max (v a-v b) 0 * f (fun _ => if side then a else b) *
        (g (fun _ => a)-g (fun _ => b))| ≤ 16*τ*F*G := by
    cases side
    · simpa only [Bool.false_eq_true,ite_false] using hterm a b b a b
    · simpa only [ite_true] using hterm a b a a b
  exact (abs_add_le _ _).trans ((add_le_add hfirst (hterm b o a o b)).trans_eq (by ring))

theorem one_sided_observed_product_bound {ι β A B : Type*}
    [Fintype ι] [Fintype β] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (n : ℕ) (v : Fin n → Fin 3 → ℝ) (t : ι → ℝ) (r : β → ℝ) (τ κ L R lo hi : ℝ)
    (F : (ι → Fin 3) → Fin 3 ⊕ A) (G : (β → Fin 3) → Fin 3 ⊕ B)
    (hF : ∀ a, F (fun _ => a) = .inl a) (hG : ∀ b, G (fun _ => b) = .inl b)
    (hτ : 0 ≤ τ) (hv : ∀ i a, |v i a| ≤ τ) (hκ : 0 ≤ κ)
    (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (he : 4*κ*τ*(R-L) ≤ 1/4096)
    (hL : L ≤ lo) (hlohi : lo ≤ hi) (hR : hi ≤ R)
    (hLBO : ∀ i, L-lo ≤ r i) (hRBO : ∀ i, r i ≤ R-hi)
    (side : Bool) (hside : (if side then ∀ i, t i ≤ lo else ∀ i, hi ≤ t i))
    (f : RepeatedStates (Fin 3 ⊕ A) n → ℝ) (g : RepeatedStates (Fin 3 ⊕ B) n → ℝ) :
    let J (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R hi F G
    let K (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R lo F G
    let μ (i : Fin n) (x : Fin 3 ⊕ A) := ∑ y, K i x y
    let ν (i : Fin n) (y : Fin 3 ⊕ B) := ∑ x, K i x y
    |∑ a, ∑ b, (repeatedMatrix n J a b-repeatedMatrix n K a b)*f a*g b| ≤
      80*κ*τ*(hi-lo)*finiteMarginalL2 (repeatedWeight n μ) f*finiteMarginalL2 (repeatedWeight n ν) g := by
  let J (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R hi F G
  let K (i : Fin n) := oneSidedObservedJoint (v i) t r κ L R lo F G
  let μ (i : Fin n) (x : Fin 3 ⊕ A) := ∑ y, K i x y
  let ν (i : Fin n) (y : Fin 3 ⊕ B) := ∑ x, K i x y
  let ε := 4*κ*τ*(R-L)
  let E := κ*(hi-lo)*(32*τ)
  have hLR : L ≤ R := hL.trans (hlohi.trans hR)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hε₁ : ε ≤ 1 := he.trans (by norm_num)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hmark (i : Fin n) (a b o : Fin 3) : 1-ε ≤ startUnmarkedMass (v i) κ L R a b o :=
    start_unmarked_mass_lower (v i) τ κ L R hτ (hv i) hκ hL₀ hR₀ a b o
  have hK (i : Fin n) (x : Fin 3 ⊕ A) (y : Fin 3 ⊕ B) : 0 ≤ K i x y :=
    one_sided_observed_joint_nonneg (v i) t r κ L R lo F G hκ hLR
      (fun a b o => (sub_nonneg.mpr hε₁).trans (hmark i a b o)) x y
  have hbase (i z x y) : (1-ε)*distinctConstantPaths x y ≤
      oneSidedObservedJoint (v i) t r κ L R z F G x y :=
    one_sided_observed_baseline (v i) t r κ L R z ε F G hF hG hκ hLR hε₁ (hmark i) x y
  have hmarg (i : Fin n) := one_sided_observed_marginals (v i) t r κ L R lo hi F G
    hL hlohi hR hLBO hRBO side hside
  have hμ₀ (i x) : 0 ≤ μ i x := Finset.sum_nonneg fun y _ => hK i x y
  have hν₀ (i y) : 0 ≤ ν i y := Finset.sum_nonneg fun x _ => hK i x y
  have hμ (i : Fin n) (a : Fin 3) : 1/4 ≤ μ i (.inl a) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hbase i lo (.inl a) y)
    rw [← Finset.mul_sum,distinct_constant_rows,constantPathMarginal] at h
    change (1-ε)*(1/3) ≤ μ i (.inl a) at h
    linarith only [he,h]
  have hν (i : Fin n) (b : Fin 3) : 1/4 ≤ ν i (.inl b) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hbase i lo x (.inl b))
    rw [← Finset.mul_sum,distinct_constant_cols,constantPathMarginal] at h
    change (1-ε)*(1/3) ≤ ν i (.inl b) at h
    linarith only [he,h]
  have hdiff (i : Fin n) (u : Fin 3 ⊕ A → ℝ) (w : Fin 3 ⊕ B → ℝ) :
      |∑ a, ∑ b, (J i a b-K i a b)*u a*w b| ≤
        E*finiteMarginalL2 (μ i) u*finiteMarginalL2 (ν i) w := by
    change |∑ a, ∑ b, (oneSidedObservedJoint (v i) t r κ L R hi F G a b-
      oneSidedObservedJoint (v i) t r κ L R lo F G a b)*u a*w b| ≤ _
    rw [one_sided_observed_start_difference (v i) t r κ L R lo hi F G u w,one_sided_start_difference_coefficient (v i) t r κ L R lo hi
        (u ∘ F) (w ∘ G) hL hlohi hR hLBO hRBO side hside]
    let U := finiteMarginalL2 (μ i) u
    let W := finiteMarginalL2 (ν i) w
    have hU (a : Fin 3) : |(u ∘ F) (fun _ => a)| ≤ 2*U := by
      simpa only [Function.comp_apply,hF] using (finite_marginal_atom_bound
        (μ i) u (hμ₀ i) (.inl a) (hμ i a))
    have hW (b : Fin 3) : |(w ∘ G) (fun _ => b)| ≤ 2*W := by
      simpa only [Function.comp_apply,hG] using (finite_marginal_atom_bound
        (ν i) w (hν₀ i) (.inl b) (hν i b))
    have hh (q : Equiv.Perm (Fin 3)) :
        |oneSidedMarkCoefficient (v i) (u ∘ F) (w ∘ G) side (q 0) (q 1) (q 2)| ≤ 32*τ*U*W :=
      start_coeff_bound (v i) (u ∘ F) (w ∘ G) τ U W hτ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (hv i) hU hW side (q 0) (q 1) (q 2)
    have hd : 0 < (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [abs_mul,abs_of_nonneg (mul_nonneg hκ (sub_nonneg.mpr hlohi)),abs_div,abs_of_pos hd]
    have hb : |(∑ q : Equiv.Perm (Fin 3), oneSidedMarkCoefficient (v i) (u ∘ F) (w ∘ G) side
        (q 0) (q 1) (q 2))| / (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) ≤ 32*τ*U*W := by
      apply (div_le_iff₀ hd).2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ => hh q).trans_eq ?_)
      simp [nsmul_eq_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hκ (sub_nonneg.mpr hlohi))).trans_eq (by
      dsimp only [E,U,W]
      ring)
  have h := repeated_joint_start_mixed_bound n J K μ ν ε E hε he hE
    (fun i => hbase i hi) (fun i => one_sided_observed_rare_rare_zero (v i) t r κ L R hi F G hF hG)
    hK (fun i => (hmarg i).1) (fun i => (hmarg i).2) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => one_sided_observed_mass (v i) t r κ L R lo F G) hdiff f g
  dsimp only
  refine h.trans_eq ?_
  dsimp only [E]
  ring

end
end WindowMerge
