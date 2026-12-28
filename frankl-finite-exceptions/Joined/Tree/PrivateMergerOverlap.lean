module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Joined.Tree.CapCoins
public import Joined.Tree.MergerHolder
public import Joined.Tree.MergerRankSizes

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

private theorem private_variance_power (θ x y u : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let μ := (1-θ)*x+θ*y
    (1-θ)*(x*(1-x))^u+θ*(y*(1-y))^u ≤ (μ*(1-μ))^u := by
  intro μ
  have hleft : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
  have hxv : 0 ≤ x*(1-x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hyv : 0 ≤ y*(1-y) := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have hsum : (1-θ)+θ = 1 := by ring
  have hvar : (1-θ)*(x*(1-x))+θ*(y*(1-y)) ≤ μ*(1-μ) := by
    have he : μ*(1-μ)-((1-θ)*(x*(1-x))+θ*(y*(1-y))) = θ*(1-θ)*(x-y)^2 := by
      dsimp only [μ]
      ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg hθ.1 hleft) (sq_nonneg _)
  have hconc := (Real.concaveOn_rpow hu hu').2 hxv hyv hleft hθ.1 hsum
  change (1-θ)*(x*(1-x))^u+θ*(y*(1-y))^u ≤
    ((1-θ)*(x*(1-x))+θ*(y*(1-y)))^u at hconc
  exact hconc.trans (Real.rpow_le_rpow (add_nonneg (mul_nonneg hleft hxv) (mul_nonneg hθ.1 hyv)) hvar hu)

/-- An overlap discrepancy with two independent adjacent-cap coins
retains the product of powers of the unconditional survival variances. -/
theorem private_overlap_survival_powers (θ η α β D : ℝ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hD : 0 ≤ D)
    (p q : Bool → ℝ) (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ x, q x ∈ Set.Icc (0 : ℝ) 1) (Δ : Bool → Bool → ℝ)
    (hΔ : ∀ x y, |Δ x y| ≤ D*(p x*(1-p x))^α*(q y*(1-q y))^β) :
    let coin (s : ℝ) (b : Bool) := if b then s else 1-s
    let μ := (1-θ)*p false+θ*p true
    let ν := (1-η)*q false+η*q true
    |∑ x, ∑ y, coin θ x*coin η y*Δ x y| ≤ D*(μ*(1-μ))^α*(ν*(1-ν))^β := by
  intro coin μ ν
  have hc (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ coin s b := by
    cases b <;> simp only [coin,Bool.false_eq_true,ite_false,ite_true]
    · exact sub_nonneg.mpr hs.2
    · exact hs.1
  let P := fun x => (p x*(1-p x))^α
  let Q := fun y => (q y*(1-q y))^β
  have hP x : 0 ≤ P x := Real.rpow_nonneg (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2)) _
  have hQ y : 0 ≤ Q y := Real.rpow_nonneg (mul_nonneg (hq y).1 (sub_nonneg.mpr (hq y).2)) _
  have hp' : (∑ x, coin θ x*P x) ≤ (μ*(1-μ))^α := by
    simpa only [μ,P,coin,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,add_comm] using
      private_variance_power θ (p false) (p true) α hθ (hp false) (hp true) hα.1 hα.2
  have hq' : (∑ y, coin η y*Q y) ≤ (ν*(1-ν))^β := by
    simpa only [ν,Q,coin,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,add_comm] using
      private_variance_power η (q false) (q true) β hη (hq false) (hq true) hβ.1 hβ.2
  calc
    _ ≤ ∑ x, ∑ y, |coin θ x*coin η y*Δ x y| :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => abs_sum_le_sum_abs ..)
    _ ≤ ∑ x, ∑ y, (coin θ x*coin η y)*(D*P x*Q y) := by
      apply sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hc θ hθ x) (hc η hη y))]
      exact mul_le_mul_of_nonneg_left (hΔ x y) (mul_nonneg (hc θ hθ x) (hc η hη y))
    _ = D*(∑ x, coin θ x*P x)*(∑ y, coin η y*Q y) := by
      simp only [Fintype.sum_bool]
      ring
    _ ≤ _ := by
      rw [mul_assoc,mul_assoc D]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hp' hq'
        (sum_nonneg fun x _ => mul_nonneg (hc η hη x) (hQ x))
        ((sum_nonneg fun x _ => mul_nonneg (hc θ hθ x) (hP x)).trans hp')) hD


set_option maxHeartbeats 700000 in
/-- The actual fixed-rank one-overlap law with private cap tests.
The three bounds use the unconditional survival probabilities. -/
theorem greedy_rank_private_overlap {m N a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hbd : b+1+d ≤ N)
    (hsize : 5*(a+c) ≤ 4*m) (hab : a ≤ 6*c) (hba : c ≤ 6*a) (hlarge : 7000 ≤ a+c)
    (θ η : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Bool → Window.Row m → Window.Row N → Prop)
    [∀ b X, DecidablePred (P b X)] [∀ b X, DecidablePred (Q b X)] :
    let f (c : Bool) (X : Window.Row m) (Y : Window.Row N) := if P c X Y then (1 : ℝ) else 0
    let g (c : Bool) (X : Window.Row m) (Y : Window.Row N) := if Q c X Y then (1 : ℝ) else 0
    let p₀ c₁ := 𝔼 X ∈ Window.slice m a, 𝔼 Y ∈ Window.slice N b, f c₁ X Y
    let q₀ c₂ := 𝔼 X ∈ Window.slice m c, 𝔼 Y ∈ Window.slice N d, g c₂ X Y
    let p := (1-θ)*p₀ false+θ*p₀ true
    let q := (1-η)*q₀ false+η*q₀ true
    let H₀ (c₁ c₂ : Bool) (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f c₁ (orderPrefix π.toEmbedding a) (orderPrefix τ.toEmbedding b) *
        g c₂ (orderInterval π.toEmbedding (a-j) c) (orderInterval τ.toEmbedding (b+j) d)
    let H j := ∑ c₁, ∑ c₂, capCoinWeight θ c₁*capCoinWeight η c₂*H₀ c₁ c₂ j
    let D := 2000000/((a : ℝ)+c)
    let v := p*(1-p)
    let w := q*(1-q)
    |H 0-H 1| ≤ D*v^(1/2 : ℝ)*w^(1/2 : ℝ) ∧
    |H 0-H 1| ≤ D*v^(129/256 : ℝ)*w^(127/256 : ℝ) ∧
    |H 0-H 1| ≤ D*v^(127/256 : ℝ)*w^(129/256 : ℝ) := by
  intro f g p₀ q₀ p q H₀ H D v w
  have hp (j : Bool) : p₀ j ∈ Set.Icc (0 : ℝ) 1 := by
    have hA : (Window.slice m a).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    have hB : (Window.slice N b).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by dsimp only [f]; split <;> norm_num
    · refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (expect_const hA _)
      refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun Y _ => ?_).trans_eq (expect_const hB _)
      dsimp only [f]
      split <;> norm_num
  have hq (j : Bool) : q₀ j ∈ Set.Icc (0 : ℝ) 1 := by
    have hC : (Window.slice m c).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    have hD : (Window.slice N d).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by dsimp only [g]; split <;> norm_num
    · refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (expect_const hC _)
      refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun Y _ => ?_).trans_eq (expect_const hD _)
      dsimp only [g]
      split <;> norm_num
  let Δ c₁ c₂ := H₀ c₁ c₂ 0-H₀ c₁ c₂ 1
  have hH : H 0-H 1 = ∑ x, ∑ y, capCoinWeight θ x*capCoinWeight η y*Δ x y := by
    simp only [H,Δ,mul_sub,sum_sub_distrib]
  have hmix (α β : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
      (h : ∀ x y, |Δ x y| ≤ D*(p₀ x*(1-p₀ x))^α*(q₀ y*(1-q₀ y))^β) :
      |H 0-H 1| ≤ D*v^α*w^β := by
    rw [hH]
    exact private_overlap_survival_powers θ η α β D hθ hη hα hβ (by positivity) p₀ q₀ hp hq Δ h
  constructor
  · refine hmix _ _ (by norm_num) (by norm_num) fun x y => ?_
    have hsz : (a : ℝ)+c ≤ (4/5 : ℝ)*m := by
      have h : (5 : ℝ)*((a : ℝ)+c) ≤ 4*m := by exact_mod_cast hsize
      linarith
    have h := greedy_rank_survival_spread ha hc (by omega) (by omega) hsz
      (by exact_mod_cast hab) (by exact_mod_cast hba) (P x) (Q y) hbd
    change |Δ x y| ≤ 200/((a : ℝ)+c)*Real.sqrt (p₀ x*(1-p₀ x))*Real.sqrt (q₀ y*(1-q₀ y)) at h
    simp only [Real.sqrt_eq_rpow] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) ?_)
    · exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · exact Real.rpow_nonneg (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2)) _
    · exact Real.rpow_nonneg (mul_nonneg (hq y).1 (sub_nonneg.mpr (hq y).2)) _
  · have hscale (x y α β : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : α+β=1) :
        1000000/((a : ℝ)+c)*(2*x)^α*(2*y)^β = D*x^α*y^β := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy]
      have h := Real.rpow_add (show (0 : ℝ) < 2 by norm_num) (y := α) (z := β)
      rw [he,Real.rpow_one] at h
      unfold D
      calc
        _ = (1000000/((a : ℝ)+c)) * (2^α*2^β) * x^α*y^β := by ring
        _ = _ := by rw [← h]; ring
    have hb (x y : Bool) := greedy_rank_survival_holder ha hc hbd hsize hab hba hlarge (P x) (Q y)
    constructor
    · refine hmix _ _ (by norm_num) (by norm_num) fun x y => ?_
      have h := (hb x y).1
      change |Δ x y| ≤ 1000000/((a : ℝ)+c)*(2*(p₀ x*(1-p₀ x)))^(129/256 : ℝ)*
        (2*(q₀ y*(1-q₀ y)))^(127/256 : ℝ) at h
      rwa [hscale _ _ _ _ (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2))
        (mul_nonneg (hq y).1 (sub_nonneg.mpr (hq y).2)) (by norm_num)] at h
    · refine hmix _ _ (by norm_num) (by norm_num) fun x y => ?_
      have h := (hb x y).2
      change |Δ x y| ≤ 1000000/((a : ℝ)+c)*(2*(q₀ y*(1-q₀ y)))^(129/256 : ℝ)*
        (2*(p₀ x*(1-p₀ x)))^(127/256 : ℝ) at h
      rw [hscale _ _ _ _ (mul_nonneg (hq y).1 (sub_nonneg.mpr (hq y).2))
        (mul_nonneg (hp x).1 (sub_nonneg.mpr (hp x).2)) (by norm_num)] at h
      refine h.trans_eq ?_
      ring


/-- The private one-overlap law applies at the actual non-root sizes
on the reduced (possibly deleted) populations. -/
theorem merger_private_overlap_at_rank
    (r a b K g L M m N : ℕ) (ha : 0 < a) (hb : 0 < b) (hK : 0 < K)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hLM : L ≤ M) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*K)
    (z w : ℤ) (hz : z ∈ Ioc (-(a : ℤ)*M) ((a : ℤ)*L))
    (hw : w ∈ Icc (-(b : ℤ)*M) ((b : ℤ)*L))
    (θ η : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (P Q : Bool → Window.Row m → Window.Row N → Prop)
    [∀ b X, DecidablePred (P b X)] [∀ b X, DecidablePred (Q b X)] :
    let x := (((a*K : ℕ) : ℤ)+z).toNat
    let y := (((b*K : ℕ) : ℤ)+w).toNat
    let u := (((a*g : ℕ) : ℤ)-z).toNat
    let v := (((b*g : ℕ) : ℤ)-w).toNat
    let f (c : Bool) (X : Window.Row m) (Y : Window.Row N) := if P c X Y then (1 : ℝ) else 0
    let g (c : Bool) (X : Window.Row m) (Y : Window.Row N) := if Q c X Y then (1 : ℝ) else 0
    let p₀ c₁ := 𝔼 X ∈ Window.slice m x, 𝔼 Y ∈ Window.slice N u, f c₁ X Y
    let q₀ c₂ := 𝔼 X ∈ Window.slice m y, 𝔼 Y ∈ Window.slice N v, g c₂ X Y
    let p := (1-θ)*p₀ false+θ*p₀ true
    let q := (1-η)*q₀ false+η*q₀ true
    let H₀ (c₁ c₂ : Bool) (j : ℕ) := 𝔼 π : Equiv.Perm (Fin m), 𝔼 τ : Equiv.Perm (Fin N),
      f c₁ (orderPrefix π.toEmbedding x) (orderPrefix τ.toEmbedding u) *
        g c₂ (orderInterval π.toEmbedding (x-j) y) (orderInterval τ.toEmbedding (u+j) v)
    let H j := ∑ c₁, ∑ c₂, capCoinWeight θ c₁*capCoinWeight η c₂*H₀ c₁ c₂ j
    let D := 2300000/(((a+b : ℕ) : ℝ)*K)
    let V := p*(1-p)
    let W := q*(1-q)

    |H 0-H 1| ≤ D*V^(1/2 : ℝ)*W^(1/2 : ℝ) ∧
    |H 0-H 1| ≤ D*V^(129/256 : ℝ)*W^(127/256 : ℝ) ∧
    |H 0-H 1| ≤ D*V^(127/256 : ℝ)*W^(129/256 : ℝ) := by
  intro x y u v f h p₀ q₀ p q H₀ H D V W
  obtain ⟨hxp,hyp,harea,hxy,hyx,hsum,hOut⟩ :=
    merger_rank_room r a b K g L M m N ha hb hK hab hba hrows hLM hMK hMg hI hO z w hz hw
  have hlarge' : 7000 ≤ x+y := by omega
  have hC : 2000000/((x : ℝ)+y) ≤ D := by
    dsimp only [D]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hr : (7 : ℝ)*(((a+b : ℕ) : ℝ)*K) ≤ 8*((x : ℝ)+y) := by exact_mod_cast hsum
    linarith only [hr,show 0 ≤ (x : ℝ)+y by positivity]
  obtain ⟨h₂,h₁,h₃⟩ := greedy_rank_private_overlap hxp hyp hOut harea hxy hyx hlarge'
    θ η hθ hη P Q
  change |H 0-H 1| ≤ (2000000/((x : ℝ)+y))*V^(1/2 : ℝ)*W^(1/2 : ℝ) at h₂
  change |H 0-H 1| ≤ (2000000/((x : ℝ)+y))*V^(129/256 : ℝ)*W^(127/256 : ℝ) at h₁
  change |H 0-H 1| ≤ (2000000/((x : ℝ)+y))*V^(127/256 : ℝ)*W^(129/256 : ℝ) at h₃
  have hP (j : Bool) : p₀ j ∈ Set.Icc (0 : ℝ) 1 := by
    have hs : (Window.slice m x).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    have ht : (Window.slice N u).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by dsimp only [f]; split <;> norm_num
    · refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (expect_const hs _)
      refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun Y _ => ?_).trans_eq (expect_const ht _)
      dsimp only [f]
      split <;> norm_num
  have hQ (j : Bool) : q₀ j ∈ Set.Icc (0 : ℝ) 1 := by
    have hs : (Window.slice m y).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    have ht : (Window.slice N v).Nonempty := by simp [Window.slice,powersetCard_nonempty]; omega
    constructor
    · exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => by dsimp only [h]; split <;> norm_num
    · refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun X _ => ?_).trans_eq (expect_const hs _)
      refine (expect_le_expect (g := fun _ => (1 : ℝ)) fun Y _ => ?_).trans_eq (expect_const ht _)
      dsimp only [h]
      split <;> norm_num
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [p]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (hP false).1)
      (mul_nonneg hθ.1 (hP true).1), by
      linarith only [mul_le_mul_of_nonneg_left (hP false).2 (sub_nonneg.mpr hθ.2),
        mul_le_mul_of_nonneg_left (hP true).2 hθ.1]⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [q]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hη.2) (hQ false).1)
      (mul_nonneg hη.1 (hQ true).1), by
      linarith only [mul_le_mul_of_nonneg_left (hQ false).2 (sub_nonneg.mpr hη.2),
        mul_le_mul_of_nonneg_left (hQ true).2 hη.1]⟩
  have hV : 0 ≤ V := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hW : 0 ≤ W := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have he (e₁ e₂ : ℝ) : (2000000/((x : ℝ)+y))*V^e₁*W^e₂ ≤ D*V^e₁*W^e₂ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hV _))
      (Real.rpow_nonneg hW _)
  exact ⟨h₂.trans (he ..),h₁.trans (he ..),h₃.trans (he ..)⟩

end WindowTree
