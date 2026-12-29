module
public import Critical.Limits
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology Real
namespace Critical
variable {r n t : ℕ} {p c : Fin r → ℝ}

theorem Parameters.omit (hp : Parameters p) (i : Fin r) : 1-p i ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr (hp.valid i).2, sub_lt_self _ (hp.valid i).1⟩

theorem mass_dual (p : ℝ) (U : Family n) : μ (1-p) (dual U) = μ p U := by
  unfold μ dual
  rw [sum_image (show Set.InjOn (fun X : PointSet n => Xᶜ) ↑U from
    fun X _ Y _ e => by simpa using congrArg (fun A : PointSet n => Aᶜ) e)]
  refine sum_congr rfl fun X _ => ?_
  rw [card_compl,Fintype.card_fin,Nat.sub_sub_self (card_finset_fin_le _),sub_sub_cancel,mul_comm]

theorem block_cross (ht : t ≤ n) {a : Fin r → ℕ} (ha : ∑ i, a i = n-t) :
    Cross t (block n a) := by
  rw [cross_iff ht]
  simp only [block,dual_omissions]
  exact balls_union _ _ (by simp [ha])

theorem rounded_limit (hp : Parameters p) {a : ℕ → Fin r → ℕ} (ha : Rounded p c t a) :
    (∀ᶠ n in atTop, Cross t (block n (a n))) ∧
    Tendsto (fun n => score p (block n (a n))) atTop (𝓝 (gaussian p c)) := by
  obtain ⟨D,hD⟩ := ha
  refine ⟨hD.mono (fun n hn => block_cross hn.1 hn.2.1),?_⟩
  apply tendsto_finsetProd
  intro i _
  have h := cutoff_limit (hp.omit i) (bounded_offset (1-p i) (c i) (y := fun n => a n i)
    (D := D) (hD.mono (fun n hn => hn.2.2 i)))
  simp only [cutoff_eq,normalMass,sigma_compl] at h
  simpa only [block,← mass_dual (p i),dual_omissions,normalMass,sigma_compl] using h

theorem eventually_threshold {q : ℝ} (hq : 0 < q) (b D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D ≤ n*q + b*√n := by
  have h : Tendsto (fun n : ℕ => √n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_ge_atTop ((1-b)/q)),
    h.eventually (eventually_ge_atTop D)] with n hn hd
  have e := (div_le_iff₀ hq).mp hn
  nlinarith [mul_le_mul_of_nonneg_left e (sqrt_nonneg n),sq_sqrt (Nat.cast_nonneg n),
    congrArg (fun z : ℝ => z*q) (sq_sqrt (Nat.cast_nonneg n))]

/-- Subtract t before flooring each cap and put all residual units in a fixed row. -/
theorem rounded_exists (hp : Parameters p) (hc : (∑ i, c i) = 0) (t : ℕ) :
    ∃ a, Rounded p c t a := by
  let j : Fin r := ⟨0,by have := hp.rows; omega⟩
  let y := fun (n : ℕ) i => (n : ℝ)*(1-p i) + c i*√n
  let f := fun n i => ⌊y n i - t⌋₊
  let d := fun n => n-t-∑ i, f n i
  let a := fun n i => f n i + if i = j then d n else 0
  refine ⟨a,(r : ℝ)*(t+1)+t+1,?_⟩
  have H : ∀ᶠ n in atTop, ∀ i, (t : ℝ) ≤ y n i :=
    eventually_all.mpr (fun i => eventually_threshold (hp.omit i).1 (c i) t)
  filter_upwards [H,eventually_ge_atTop t] with n hn ht
  have s : ∑ i, y n i = n := by
    unfold y
    rw [sum_add_distrib,← mul_sum,← sum_mul,hp.critical,hc]
    ring
  have l (i) : (f n i : ℝ) ≤ y n i - t := Nat.floor_le (sub_nonneg.mpr (hn i))
  have u (i) : y n i - t < (f n i : ℝ)+1 := Nat.lt_floor_add_one _
  have r₁ : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from le_trans (by decide) hp.rows)
  have le : ∑ i, f n i ≤ n-t := by
    have b := sum_le_sum (s := univ) fun i _ => l i
    rw [sum_sub_distrib,s,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum] at b
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sub ht]
    nlinarith
  have dl : (d n : ℝ) ≤ (r : ℝ)*(t+1) := by
    have b := sum_le_sum (s := univ) fun i _ => show y n i ≤ (f n i : ℝ) + (t+1) by linarith [u i]
    rw [s,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.cast_sum] at b
    unfold d
    rw [Nat.cast_sub le,Nat.cast_sub ht]
    linarith
  refine ⟨ht,?_,fun i => ?_⟩
  · simp [a,sum_add_distrib,d,Nat.add_sub_of_le le]
  have hl : f n i ≤ a n i := Nat.le_add_right _ _
  have hi : a n i ≤ f n i+d n := Nat.add_le_add_left (by split <;> simp) _
  have hl' : (f n i : ℝ) ≤ a n i := by exact_mod_cast hl
  have hi' : (a n i : ℝ) ≤ f n i + (d n : ℝ) := by exact_mod_cast hi
  change |(a n i : ℝ) - y n i| ≤ _
  exact abs_le.mpr ⟨by nlinarith [u i],by linarith [l i]⟩

end Critical
