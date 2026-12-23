module

public import Unequal.Rates
public import Many.WeightedBall
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Exhaustion of the union budget with one odds ratio, one frequency cap and one sparsity rate
per row. The new point is the additive correction `1/(2(d+1))` to every rate. The model maximum
enters only through `dom`: every admissible system of caps weighs at most the given rows. -/

open Finset
namespace Unequal
open EF (Right Family PointSet suffix card_suffix UnionBound Downward weight)
open EF.Weighted
variable {n r u : ℕ}

theorem thin_rank {c : ℝ} {X : Finset (Fin (n+1))} (h : Thin c X) :
    (X.card:ℝ) < c*(n+1:ℕ) := by
  have hall : suffix (n+1) (n+1) = univ := by ext; simp
  simpa only [hall, inter_univ] using h (n+1) (by omega) le_rfl

/-- The cost of raising a positive cap, for any odds ratio `w`. -/
theorem raise_cost {w x A h v : ℝ} (hw : 0 < w) (x1 : x < 27/250)
    (A0 : 0 < A) (A1 : A < 28/125) (hA : A = x*w*(1-A)) (hh : h = min (A/(27/50)) (3/10))
    (v0 : 0 < v) (vh : v < h) : 2*v*(h-v) < 3/10*((h-A)*(w*(1-v))) := by
  have h3 : h ≤ 3/10 := hh ▸ min_le_right _ _
  have v1 : 0 < 1-v := by linarith
  have wA : A < 27/250*(w*(1-A)) := by
    have := mul_lt_mul_of_pos_right x1 (mul_pos hw (show 0 < 1-A by linarith))
    linarith
  have key : 27/125*(1-A)*(v*(h-v)) ≤ 3/10*(h-A)*A*(1-v) := by
    rcases min_choice (A/(27/50)) (3/10) with e | e
    · have eA : A = 27/50*h := by rw [hh, e]; ring
      have h0 : 0 < h := by linarith
      rw [eA]
      have t := mul_nonneg (mul_nonneg h0.le v0.le) (sub_nonneg.mpr h3)
      have t2 := mul_nonneg h0.le (mul_nonneg v0.le (sub_nonneg.mpr vh.le))
      nlinarith [sq_nonneg (v-11/20*h), sq_nonneg h, mul_nonneg h0.le (sub_nonneg.mpr h3)]
    · have eh : h = 3/10 := hh.trans e
      have lowA : 81/500 ≤ A := by
        have := min_le_left (A/(27/50)) (3/10)
        rw [e, le_div_iff₀ (by norm_num)] at this
        linarith
      rw [eh] at vh ⊢
      have a1 : v*(3/10-v) ≤ 267/10000*(1-v) := by nlinarith [sq_nonneg (v-3267/20000)]
      have a2 : 27/125*(1-A)*(267/10000) ≤ 3/10*(3/10-A)*A := by
        nlinarith [mul_nonneg (sub_nonneg.mpr lowA) (sub_nonneg.mpr A1.le)]
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 27/125*(1-A) by linarith)
      have := mul_le_mul_of_nonneg_right a2 v1.le
      linarith
  have hA' : 0 < h-A := by
    rcases min_choice (A/(27/50)) (3/10) with e | e <;> rw [hh, e]
    · linarith
    · linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 27/250*(1-A) by linarith)
  have := mul_lt_mul_of_pos_left wA (mul_pos (show (0:ℝ) < 3/10 by norm_num) (mul_pos hA' v1))
  linarith

theorem exp_budget {d : ℕ} (hd : 1 ≤ d) :
    (3/10:ℝ)^d*Real.exp (27/50*((d:ℝ)+1)) < 1 := by
  have e1 : Real.exp (11/10) < 10/3 := by
    have a := Real.exp_one_lt_d9
    have b : Real.exp (1/10) ≤ 10/9 := by
      have := Real.add_one_le_exp (-(1/10:ℝ))
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at this
      linarith
    rw [show (11/10:ℝ) = 1+1/10 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1:ℝ), Real.exp_pos (1/10:ℝ)]
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have e2 : Real.exp (27/50*((d:ℝ)+1)) ≤ Real.exp (11/10)^d := by
    rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ (3/10:ℝ)^d*Real.exp (11/10)^d := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = (3/10*Real.exp (11/10))^d := (mul_pow _ _ _).symm
    _ < 1 := pow_lt_one₀ (by positivity) (by linarith) (by omega)

/-- Consequences of the per-row data for a single row. -/
theorem rate_facts {A h : ℝ} (A0 : 0 < A) (A1 : A < 28/125) (hh : h = min (A/(27/50)) (3/10)) :
    0 < h ∧ h ≤ 3/10 ∧ h ≤ A/(27/50) ∧ A ≤ 3/4*h := by
  have a : 0 < A/(27/50) := by positivity
  refine ⟨hh ▸ lt_min a (by norm_num), hh ▸ min_le_right _ _, hh ▸ min_le_left _ _, ?_⟩
  rcases min_choice (A/(27/50)) (3/10) with e | e <;> rw [hh, e] <;> linarith

theorem zero_row {F : Family (n+1)} {w x A h : ℝ} (hw : 0 < w)
    (x1 : x < 27/250) (A0 : 0 < A) (A1 : A < 28/125) (hA : A = x*w*(1-A))
    (hh : h = min (A/(27/50)) (3/10)) (hs : Right F) (hd : Downward F)
    (hf : deg w F (Fin.last n) ≤ A*weight w F)
    (cap : ∀ X ∈ F, Thin h X → X.card ≤ 0) : F ⊆ {∅} := by
  obtain ⟨h0, h3, _, hA4⟩ := rate_facts A0 A1 hh
  have b := rate_shadow hw hs Fin.le_last cap (by omega) (by rw [Nat.cast_zero]; exact mul_nonneg h0.le (Nat.cast_nonneg _)) hf
  have z0 : z w (n+1) 0 = 0 := by
    have := z_bound hw (show 0 < n+1 by omega) 0
    have np : (0:ℝ) < (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
    exact le_antisymm (le_of_mul_le_mul_right (by simpa using this) np) (z_nonneg hw _ _)
  have s0 : EF.S w (n+1) 0 = 1 := by simp [EF.S]
  rw [z0, s0, one_mul, sub_zero] at b
  have wn : 0 ≤ weight w F := nonneg hw F
  have four : weight w F ≤ 4 := by nlinarith
  have lt : deg w F (Fin.last n) < w := by
    have h1 : A < 27/250*w := by
      have : x*w*(1-A) ≤ 27/250*w*(1-A) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right x1.le hw.le) (by linarith)
      nlinarith
    have := mul_le_mul_of_nonneg_left four A0.le
    linarith
  intro X hx
  rw [mem_singleton]
  by_contra he
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have h : {Fin.last n} ∈ F := by
    have h' := hd _ hx _ (singleton_subset_iff.mpr hi)
    rcases (Fin.le_last i).eq_or_lt with e|e
    · rwa [e] at h'
    simpa using hs _ h' i (mem_singleton_self i) _ e (by simp [e.ne'])
  apply lt.not_ge
  simpa [deg,weight] using single_le_sum (f := fun A : PointSet (n+1) => w^A.card)
    (s := F.filter fun A => Fin.last n ∈ A) (fun _ _ => by positivity)
    (mem_filter.mpr ⟨h,by simp⟩)

theorem raised_row {F : Family (n+1)} {w x A h : ℝ} {k : ℕ} (hw : 0 < w)
    (x1 : x < 27/250) (A0 : 0 < A) (A1 : A < 28/125) (hA : A = x*w*(1-A))
    (hh : h = min (A/(27/50)) (3/10)) (hs : Right F)
    (hf : deg w F (Fin.last n) ≤ A*weight w F) (hk : 0 < k) (kn : (k:ℝ) < h*(n+1:ℕ))
    (cap : ∀ X ∈ F, Thin h X → X.card ≤ k) :
    weight w F < 3/10*EF.S w (n+1) (k+1) := by
  obtain ⟨h0, h3, _, hA4⟩ := rate_facts A0 A1 hh
  have np : (0:ℝ) < (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  have kn' : k < n+1 := by
    have : (k:ℝ) < (n+1:ℕ) := by nlinarith
    exact_mod_cast this
  have b := rate_shadow hw hs Fin.le_last cap (by omega) kn.le hf
  let v := z w (n+1) k
  let v' := z w (n+1) (k+1)
  have vh : v < h := lt_of_mul_lt_mul_right
    ((z_bound hw (by omega) k).trans_lt kn) np.le
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have v2 : v' ≤ 2*v := by
    have s := z_step hw (show 0 < n+1 by omega) kn'
    have vn : 0 ≤ v := z_nonneg hw _ _
    change v'*k ≤ v*(k+1) at s
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by linarith)
    nlinarith
  have Sk := S_pos hw (n+1) k
  have Sk' := S_pos hw (n+1) (k+1)
  have id := z_identity hw (show 0 < n+1 by omega) k
  change v'*_ = w*((1-v)*_) at id
  have v0 : 0 < v := by
    have : 0 < v'*EF.S w (n+1) (k+1) := by
      rw [id]; exact mul_pos hw (mul_pos (by linarith) Sk)
    linarith [pos_of_mul_pos_left this Sk'.le]
  have c := raise_cost hw x1 A0 A1 hA hh v0 vh
  have hhA : 0 < h-A := by linarith
  have q : 0 < (h-A)*(w*(1-v)) := mul_pos hhA (mul_pos hw (by linarith))
  apply lt_of_mul_lt_mul_left _ q.le
  change weight w F*(h-A) ≤ _*(h-v) at b
  have c1 := mul_le_mul_of_nonneg_right b (mul_pos hw (show 0 < 1-v by linarith)).le
  have c2 := mul_le_mul_of_nonneg_right v2 (mul_nonneg Sk'.le (sub_nonneg.mpr vh.le))
  have c3 := mul_lt_mul_of_pos_right c Sk'
  have c4 := congrArg (·*(h-v)) id
  linarith

theorem slack_row {F : Family (n+1)} {w A h : ℝ} {k d : ℕ} (hw : 0 < w)
    (A0 : 0 < A) (hA4 : A ≤ 3/4*h) (hs : Right F)
    (hf : deg w F (Fin.last n) ≤ A*weight w F) (kn : (k:ℝ) < h*(n+1:ℕ))
    (cap : ∀ X ∈ F, Thin (h+1/(2*((d:ℝ)+1))) X → X.card ≤ k) :
    weight w F ≤ Real.exp (2*((d:ℝ)+1)*A)*EF.S w (n+1) k := by
  have dp : (0:ℝ) < 2*((d:ℝ)+1) := by positivity
  let e := 1/(2*((d:ℝ)+1))
  have ep : 0 < e := by unfold e; positivity
  have ed : 2*((d:ℝ)+1)*e = 1 := mul_one_div_cancel dp.ne'
  have np : (0:ℝ) < (n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
  have b := rate_shadow hw hs Fin.le_last cap (by omega)
    (kn.le.trans (mul_le_mul_of_nonneg_right (by linarith) np.le)) hf
  change _*(h+e-A) ≤ _*(h+e-_) at b
  have Sk := S_pos hw (n+1) k
  have zn := z_nonneg hw (n+1) k
  have H : 0 < h+e-A := by linarith
  apply le_of_mul_le_mul_right _ H
  apply b.trans
  have t := Real.add_one_le_exp (2*((d:ℝ)+1)*A)
  have t1 := mul_le_mul_of_nonneg_right t H.le
  have t2 : h+e ≤ (2*((d:ℝ)+1)*A+1)*(h+e-A) := by
    have : 2*((d:ℝ)+1)*A*e ≤ 2*((d:ℝ)+1)*A*(h+e-A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : 2*((d:ℝ)+1)*A*e = A := by linear_combination A*ed
    linarith
  have := mul_le_mul_of_nonneg_left (show h+e-z w (n+1) k ≤
    Real.exp (2*((d:ℝ)+1)*A)*(h+e-A) by linarith) Sk.le
  linarith

/-- With unequal rows the largest thin ranks still use the whole union budget. -/
theorem budget_exhausted {G : Fin r → Family (n+1)} {w A h : Fin r → ℝ} {K : Fin r → ℕ} {x : ℝ}
    (hw : ∀ i, 0 < w i) (x1 : x < 27/250) (A0 : ∀ i, 0 < A i) (A1 : ∀ i, A i < 28/125)
    (hA : ∀ i, A i = x*w i*(1-A i)) (tot : ∑ i, A i < 27/100)
    (hh : ∀ i, h i = min (A i/(27/50)) (3/10))
    (hs : ∀ i, Right (G i)) (hd : ∀ i, Downward (G i)) (ne : ∀ i, (G i).Nonempty)
    (hf : ∀ i, deg (w i) (G i) (Fin.last n) ≤ A i*weight (w i) (G i))
    (hu : UnionBound u G)
    (wit : ∀ i, ∃ X ∈ G i, Thin (h i) X ∧ X.card = K i)
    (cap : ∀ i, ∀ X ∈ G i, Thin (h i) X → X.card ≤ K i)
    (dom : ∀ b : Fin r → ℕ, ∑ i, b i ≤ u →
      ∏ i, EF.S (w i) (n+1) (b i) ≤ ∏ i, weight (w i) (G i))
    (star : 1 < ∏ i, weight (w i) (G i)) : ∑ i, K i = u := by
  classical
  choose X hX tX cX using wit
  have fact (i) := rate_facts (A0 i) (A1 i) (hh i)
  have sumh : ∑ i, h i ≤ 1/2 := by
    have : ∑ i, h i ≤ ∑ i, A i/(27/50) := sum_le_sum fun i _ => (fact i).2.2.1
    rw [← sum_div] at this
    linarith
  have le : ∑ i, K i ≤ u := by
    have := thin_budget hs hu X hX h (by linarith) tX
    simpa only [cX] using this
  refine le.antisymm ?_
  by_contra! low
  let d := u-∑ i, K i
  have d0 : 1 ≤ d := by unfold d; omega
  have kn (i) : (K i:ℝ) < h i*(n+1:ℕ) := by rw [← cX i]; exact thin_rank (tX i)
  have wp (i) : 0 < weight (w i) (G i) := positive (hw i) (ne i)
  have zr (i) (hk : K i = 0) : G i ⊆ {∅} := zero_row (hw i) x1 (A0 i) (A1 i) (hA i) (hh i)
    (hs i) (hd i) (hf i) (fun X hX h => (cap i X hX h).trans_eq hk)
  have w1 (i) (hk : K i = 0) : weight (w i) (G i) ≤ 1 := by
    simpa [weight] using mono (hw i) (zr i hk)
  let H := fun i => h i+1/(2*((d:ℝ)+1))
  let E := univ.filter fun i => ∃ X ∈ G i, Thin (H i) X ∧ K i < X.card
  let Q := univ.filter fun i => 0 < K i
  have EQ : E ⊆ Q := by
    intro i hi
    obtain ⟨Y,hY,_,hc⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! h0
    have := mem_singleton.mp (zr i (by omega) hY)
    rw [this, card_empty] at hc
    omega
  have Ed : E.card ≤ d := by
    by_contra! hlt
    obtain ⟨D,hD,cD⟩ := exists_subset_card_eq (show d+1 ≤ E.card from hlt)
    have aux (i) : ∃ Y ∈ G i, Thin (h i+if i ∈ D then 1/(2*((d:ℝ)+1)) else 0) Y ∧
        K i+(if i ∈ D then 1 else 0) ≤ Y.card := by
      by_cases hi : i ∈ D
      · obtain ⟨Y,hY,t,c⟩ := (mem_filter.mp (hD hi)).2
        exact ⟨Y,hY,by rw [ite_eq_left hi]; exact t,by rw [ite_eq_left hi]; exact c⟩
      · exact ⟨X i,hX i,by rw [ite_eq_right hi, add_zero]; exact tX i,by rw [ite_eq_right hi, cX i]; omega⟩
    choose Y hY tY cY using aux
    have dp : (0:ℝ) < (d:ℝ)+1 := by positivity
    have := thin_budget hs hu Y hY _ (by
      rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, cD, nsmul_eq_mul]
      push_cast
      have : ((d:ℝ)+1)*(1/(2*((d:ℝ)+1))) = 1/2 := by field_simp
      linarith) tY
    have c := (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => cY i).trans this
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, cD, smul_eq_mul, mul_one] at c
    unfold d at c
    omega
  have Qn : Q.Nonempty := by
    by_contra! e
    have k0 (i) : K i = 0 := by
      by_contra hk
      have : i ∈ Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
      simp [e] at this
    exact star.not_ge ((prod_le_prod₀ (fun i _ => (wp i).le) fun i _ => w1 i (k0 i)).trans_eq
      prod_const_one)
  obtain ⟨D,ED,DQ,cD⟩ := exists_subsuperset_card_eq EQ (show E.card ≤ min d Q.card from
    le_min Ed (card_le_card EQ)) (min_le_right _ _)
  have D1 : 1 ≤ D.card := by have := card_pos.mpr Qn; omega
  let b := fun i => K i+if i ∈ D then 1 else 0
  have sb : ∑ i, b i ≤ u := by
    unfold b
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one, cD]
    unfold d
    omega
  have up (i) (hi : i ∈ D) : weight (w i) (G i) < 3/10*EF.S (w i) (n+1) (b i) := by
    simp only [b, ite_eq_left hi]
    exact raised_row (hw i) x1 (A0 i) (A1 i) (hA i) (hh i) (hs i) (hf i)
      (mem_filter.mp (DQ hi)).2 (kn i) (cap i)
  have Sp (i) : 0 < EF.S (w i) (n+1) (b i) := S_pos (hw i) _ _
  -- total factor below one contradicts domination
  have fin (c : Fin r → ℝ) (c0 : ∀ i, 0 < c i)
      (hc : ∀ i, weight (w i) (G i) ≤ c i*EF.S (w i) (n+1) (b i)) (c1 : ∏ i, c i < 1) : False := by
    have := prod_le_prod₀ (s := univ) (fun i _ => (wp i).le) fun i _ => hc i
    rw [prod_mul_distrib] at this
    have p : 0 < ∏ i, EF.S (w i) (n+1) (b i) := prod_pos fun i _ => Sp i
    have := (dom b sb).trans this
    nlinarith
  by_cases all : D = Q
  · refine fin (fun i => if i ∈ D then 3/10 else 1) (fun i => by split <;> norm_num)
      (fun i => ?_) ?_
    · by_cases hi : i ∈ D
      · rw [ite_eq_left hi]; exact (up i hi).le
      · have k0 : K i = 0 := by
          by_contra hk
          exact hi (all ▸ mem_filter.mpr ⟨mem_univ _,by omega⟩)
        have : b i = 0 := by simp [b,hi,k0]
        rw [ite_eq_right hi, this, one_mul]
        simpa [EF.S] using w1 i k0
    · rw [prod_ite_mem, univ_inter, prod_const]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  · have cd : D.card = d := by
      by_contra hne
      exact all (eq_of_subset_of_card_le DQ (by omega))
    refine fin (fun i => (if i ∈ D then 3/10 else 1)*Real.exp (2*((d:ℝ)+1)*A i))
      (fun i => mul_pos (by split <;> norm_num) (Real.exp_pos _)) (fun i => ?_) ?_
    · by_cases hi : i ∈ D
      · rw [ite_eq_left hi]
        have : 1 ≤ Real.exp (2*((d:ℝ)+1)*A i) := Real.one_le_exp (by have := A0 i; positivity)
        have := mul_le_mul_of_nonneg_left this (mul_pos (show (0:ℝ) < 3/10 by norm_num) (Sp i)).le
        linarith [up i hi]
      · rw [ite_eq_right hi, one_mul]
        have : b i = K i := by simp [b,hi]
        rw [this]
        refine slack_row (hw i) (A0 i) (fact i).2.2.2 (hs i) (hf i) (kn i) fun Y hY t => ?_
        by_contra! hlt
        exact hi (ED (mem_filter.mpr ⟨mem_univ _,Y,hY,t,hlt⟩))
    · rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, cd, ← Real.exp_sum, ← mul_sum]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        (exp_budget d0)
      have := mul_le_mul_of_nonneg_left tot.le (show (0:ℝ) ≤ 2*((d:ℝ)+1) by positivity)
      linarith

end Unequal
