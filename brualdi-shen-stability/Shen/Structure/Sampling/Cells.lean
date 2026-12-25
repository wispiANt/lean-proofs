module

public import Shen.Structure.Sampling.Partition
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BrualdiShen.Sampling
open Finset Equiv Staircase Separation Crossing
open scoped Classical
set_option exponentiation.threshold 100000

theorem beat_power (N : ℕ) : ∃ M : ℕ, ∀ d : ℕ, M ≤ d → (d:ℝ)^N * Real.exp (-(d:ℝ)) < 1 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp (h.eventually_lt_const zero_lt_one)
  exact ⟨M,hM⟩

variable {r c : ℕ} {A : Board r c}

theorem half_card (h : Balanced A) (x : Fin c) {z : ℤ} (hz : IsSign z) :
    ((univ.filter fun i => A i x = z).card : ℝ) = r / 2 := by
  have e (i) : ind (A i x = z) = 1/2 + (z:ℝ)/2 * A i x := by
    rcases hz with rfl | rfl <;> rcases h.signs i x with k | k <;> rw [k] <;> norm_num [ind]
  have s : ∑ i, (A i x : ℝ) = 0 := by exact_mod_cast h.cols x
  rw [← ind_card]
  simp only [e,sum_add_distrib,← mul_sum,s,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem split_card (h : Balanced A) (x : Fin c) {z : ℤ} (hz : IsSign z) (S : Finset (Fin r)) :
    ((S.filter fun i => A i x = z).card : ℝ) + ((S.filter fun i => A i x = -z).card : ℝ) = S.card := by
  have e : S.filter (fun i => A i x = -z) = S.filter (fun i => ¬ A i x = z) := by
    apply filter_congr
    intro i _
    rcases hz with rfl | rfl <;> rcases h.signs i x with k | k <;> rw [k] <;> norm_num
  rw [e]
  exact_mod_cast card_filter_add_card_filter_not (s := S) (fun i => A i x = z)

def sg (b : Bool) : ℤ := if b then 1 else -1

theorem sg_surj {z : ℤ} (hz : IsSign z) : ∃ b, sg b = z := by
  rcases hz with rfl | rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

/-- Column patterns, one-ball tests and two-ball tests. -/
theorem signed_test {s d : ℕ} {cell : Fin r → Word s d} {U : Word s d} {x : Fin c} {z : ℤ}
    (S : Finset (Fin r)) {q ε : ℝ} {_ : DecidablePred fun i => cell i = U}
    {_ : DecidablePred fun j => A j x = z}
    (h : |(((S.filter fun j => A j x = z).filter fun i => cell i = U).card : ℝ) - q| ≤ ε) :
    |((signed A cell U x z ∩ S).card : ℝ) - q| ≤ ε := by
  have e : signed A cell U x z ∩ S = (S.filter fun j => A j x = z).filter fun i => cell i = U := by
    ext j
    simp only [signed,mem_inter,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,h.1.2⟩,h.1.1⟩⟩
  rw [e]
  exact h

abbrev Tests (r c : ℕ) := (Fin c × Fin c × Fin c × Bool × Bool × Bool) ⊕
  (Fin c × Bool × Fin r) ⊕ (Fin c × Bool × Fin r × Fin r)

def testSet (A : Board r c) (g : ℝ) : Tests r c → Finset (Fin r)
  | .inl (x,y,z,u,v,w) => univ.filter fun i => A i x = sg u ∧ A i y = sg v ∧ A i z = sg w
  | .inr (.inl (x,z,i)) => (ball A i (3 * eta g)).filter fun j => A j x = sg z
  | .inr (.inr (x,z,i,p)) =>
    (ball A i (3 * eta g) ∪ ball A p (2 * eta g)).filter fun j => A j x = sg z

theorem tests_card (hr : 0 < r) (hc : 0 < c) : Fintype.card (Tests r c) ≤ 12 * c^3 * r^2 := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have h1 : 1 ≤ r^2 := Nat.one_le_pow _ _ hr
  have h2 : r ≤ r^2 := Nat.le_self_pow (by decide) _
  have h3 : c ≤ c^3 := Nat.le_self_pow (by decide) _
  nlinarith [Nat.mul_le_mul (le_refl (c^3)) h1,Nat.mul_le_mul h3 h2,Nat.mul_le_mul h3 (le_refl (r^2))]

/-- Coverage in opposite populations from the global ball bound. -/
theorem coverage (h : Balanced A) {d k : ℕ} {g b : ℝ}
    {cell : Fin r → Word 96000 d} (hr : 0 < r) (hk : 0 < k) (hd : 100 ≤ d) (hg : 1 / (d:ℝ) ≤ g)
    (S : Finset (Fin r)) (hS : (S.card : ℝ) ≤ b * r) (U V : Word 96000 d) (x : Fin c) {z : ℤ}
    (hz : IsSign z) (hb0 : b ≤ 1)
    (half : ∀ U z, IsSign z → |((signed A cell U x z).card : ℝ) - k/2| ≤ k/(d:ℝ)^25)
    (test : ∀ U z, IsSign z → |((signed A cell U x z ∩ S).card : ℝ) -
      (k:ℝ)/r * ((S.filter fun i => A i x = z).card)| ≤ k/(d:ℝ)^25) :
    fraction (signed A cell U x z) S + fraction (signed A cell V x (-z)) S ≤ 2*b + g^2/2 := by
  have hz' : IsSign (-z) := by rcases hz with rfl | rfl <;> simp [IsSign]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hd' : (100:ℝ) ≤ d := by exact_mod_cast hd
  set e := 1/(d:ℝ)^25 with he
  have e0 : 0 < e := by positivity
  have ke : (k:ℝ)/(d:ℝ)^25 = k*e := by rw [he]; ring
  have small : 100 * e ≤ g^2 := by
    have : (1/(d:ℝ))^2 ≤ g^2 := pow_le_pow_left₀ (by positivity) hg 2
    refine le_trans ?_ this
    rw [he,one_div_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      100 * (d:ℝ)^2 ≤ (d:ℝ)^1 * (d:ℝ)^2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); rw [pow_one]; linarith
      _ = (d:ℝ)^3 := by ring
      _ ≤ (d:ℝ)^25 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e1 : e ≤ 1/16 := by
    rw [he]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (16:ℝ) ≤ (d:ℝ)^1 := by rw [pow_one]; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [ke] at half test
  have low (U z) (hz : IsSign z) : k * (1/2 - e) ≤ ((signed A cell U x z).card : ℝ) := by
    have := (abs_le.mp (half U z hz)).1; linarith
  have den : (0:ℝ) < k * (1/2 - e) := mul_pos hk' (by linarith)
  have fr (U z) (hz : IsSign z) : fraction (signed A cell U x z) S ≤
      ((k:ℝ)/r * ((S.filter fun i => A i x = z).card) + k*e) / (k * (1/2 - e)) := by
    unfold fraction
    refine div_le_div₀ (by positivity) ?_ den (low U z hz)
    have := (abs_le.mp (test U z hz)).2; linarith
  refine (add_le_add (fr U z hz) (fr V (-z) hz')).trans ?_
  rw [← add_div,div_le_iff₀ den]
  have sc := split_card h x hz S
  have t : (k:ℝ)/r * ((S.filter fun i => A i x = z).card) +
      (k:ℝ)/r * ((S.filter fun i => A i x = -z).card) ≤ k * b := by
    rw [← mul_add,sc]
    calc
      _ ≤ (k:ℝ)/r * (b*r) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = _ := by field_simp
  have key : b + 2*e ≤ (2*b + g^2/2) * (1/2 - e) := by
    have : g^2/2 * (1/2 - e) ≥ g^2/2 * (7/16) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    nlinarith [mul_le_mul_of_nonneg_right hb0 e0.le]
  have := mul_le_mul_of_nonneg_left key hk'.le
  linarith

theorem cells_exist : CellsExist := by
  obtain ⟨M,hM⟩ := beat_power (96101 * 305)
  obtain ⟨R,hR⟩ := Parameters.uniform_budget (max (max M 1000) (2^96100))
  refine ⟨R,?_⟩
  intro r c hr hc er ec hRr hrc hcr A h hd
  obtain ⟨hC,-,-,hg,-⟩ := hR hRr hrc
  obtain ⟨hC,hbig⟩ := max_le_iff.mp hC
  obtain ⟨hdM,hd1⟩ := max_le_iff.mp hC
  have hup := Parameters.rows_upper hr hbig
  have hsize := Parameters.size_lower hr
  have hlow := Parameters.lower r
  have hkdef : Parameters.size r = r / Fintype.card (Word 96000 (Parameters.alphabet r)) := by
    simp only [Fintype.card_fun,Fintype.card_fin]; rfl
  have hexp := hM _ hdM
  unfold CellsFor
  set d := Parameters.alphabet r with hddef
  set k := Parameters.size r with hkk
  set g := (radius r)^4 with hgg
  have g0 : 0 < g := pow_pos (radius_pos hr) 4
  have g1 : g ≤ 1 := pow_le_one₀ (radius_pos hr).le (radius_le hr)
  have hd1' : (1000:ℝ) ≤ d := by exact_mod_cast hd1
  have dp : (0:ℝ) < d := by linarith
  have hk : (d:ℝ)^100 ≤ k := by exact_mod_cast hsize
  have kp : (1:ℝ) ≤ k := (one_le_pow₀ (by linarith)).trans hk
  have hgd : 1/(d:ℝ) ≤ g := by
    rw [one_div]; exact inv_le_of_inv_le₀ g0 hg
  have : NeZero d := ⟨by omega⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have half_dev : (k:ℝ)/(2*(d:ℝ)^25) + 1 ≤ k/(d:ℝ)^25 := by
    have : 1 ≤ (k:ℝ)/(2*(d:ℝ)^25) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      refine le_trans ?_ hk
      calc 2*(d:ℝ)^25 ≤ (d:ℝ)^1 * (d:ℝ)^25 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); rw [pow_one]; linarith
        _ = (d:ℝ)^26 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e : (k:ℝ)/(d:ℝ)^25 = k/(2*(d:ℝ)^25) + k/(2*(d:ℝ)^25) := by field_simp; ring
    linarith
  have expo : (d:ℝ) ≤ ((k:ℝ)/(2*(d:ℝ)^25))^2 / (2 * (16 * (k+1))) := by
    rw [div_pow,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    calc
      (d:ℝ) * (2 * (16 * (k+1))) * (2*(d:ℝ)^25)^2 ≤ (d:ℝ) * (2 * (16 * (k+k))) * (2*(d:ℝ)^25)^2 := by
        gcongr
      _ = 256 * (d:ℝ)^51 * k := by ring
      _ ≤ (d:ℝ)^1 * (d:ℝ)^51 * k := by gcongr; rw [pow_one]; linarith
      _ = (d:ℝ)^52 * k := by ring
      _ ≤ (d:ℝ)^100 * k := by gcongr <;> first | linarith | norm_num
      _ ≤ k * k := by gcongr
      _ = _ := by ring
  have count : (Fintype.card (Tests r c) : ℝ) * Fintype.card (Word 96000 d) * 2 ≤
      (d:ℝ)^(96101 * 305) := by
    have h1 := tests_card hr hc
    have h2 : Fintype.card (Word 96000 d) ≤ r := by
      simp only [Fintype.card_fun,Fintype.card_fin]
      exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hlow
    have hr24 : 24 ≤ r := by
      have : d ≤ d^96100 := Nat.le_self_pow (by decide) _
      omega
    have h3 : 12 * c^3 * r^2 ≤ 12 * (r^100)^3 * r^2 := by gcongr
    have h4 : Fintype.card (Tests r c) * Fintype.card (Word 96000 d) * 2 ≤ r^305 := by
      calc
        _ ≤ (12 * (r^100)^3 * r^2) * r * 2 := by gcongr; exact h1.trans h3
        _ = 24 * r^303 := by ring
        _ ≤ r * r^303 := by gcongr
        _ = r^304 := by ring
        _ ≤ r^305 := Nat.pow_le_pow_right hr (by norm_num)
    have h5 : r^305 ≤ d^(96101*305) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hup _
    exact_mod_cast h4.trans h5
  obtain ⟨cell,hcell,htest⟩ := partition hr (testSet A g) hkdef
    (show 0 ≤ (k:ℝ)/(2*(d:ℝ)^25) by positivity) (by
      calc
        _ = ((Fintype.card (Tests r c) : ℝ) * Fintype.card (Word 96000 d) * 2) *
          Real.exp (-(((k:ℝ)/(2*(d:ℝ)^25))^2 / (2 * (16 * (k+1))))) := by ring
        _ ≤ (d:ℝ)^(96101 * 305) * Real.exp (-(d:ℝ)) := by
          apply mul_le_mul count _ (Real.exp_pos _).le (by positivity)
          exact Real.exp_le_exp.mpr (neg_le_neg expo)
        _ < 1 := hexp)
  have test (t U) := (htest t U).trans half_dev
  have pat : ∀ U x y z u v w,
      |((univ.filter fun i => cell i = U ∧ A i x = u ∧ A i y = v ∧ A i z = w).card : ℝ) -
      (k:ℝ)/r * (univ.filter fun i => A i x = u ∧ A i y = v ∧ A i z = w).card| ≤
        (k:ℝ)/(d:ℝ)^25 := by
    intro U x y z u v w
    by_cases q : IsSign u ∧ IsSign v ∧ IsSign w
    · obtain ⟨b₁,rfl⟩ := sg_surj q.1
      obtain ⟨b₂,rfl⟩ := sg_surj q.2.1
      obtain ⟨b₃,rfl⟩ := sg_surj q.2.2
      have := test (.inl (x,y,z,b₁,b₂,b₃)) U
      simp only [testSet,filter_filter] at this
      convert this using 6
      first
      | tauto
      | (ext i; simp only [mem_filter,mem_univ,true_and]; tauto)
    · have e (i) : ¬ (A i x = u ∧ A i y = v ∧ A i z = w) := by
        rintro ⟨rfl,rfl,rfl⟩
        exact q ⟨h.signs _ _,h.signs _ _,h.signs _ _⟩
      simp only [e,and_false,filter_false,card_empty,Nat.cast_zero,mul_zero,sub_self,abs_zero]
      positivity
  have half (x : Fin c) : ∀ U z, IsSign z →
      |((signed A cell U x z).card : ℝ) - k/2| ≤ k/(d:ℝ)^25 := by
    intro U z hz
    have p := pat U x x x z z z
    simp only [and_self] at p
    rw [half_card h x hz] at p
    have : (k:ℝ)/r * (r/2) = k/2 := by field_simp
    rw [this] at p
    exact p
  have eta0 : 0 ≤ eta g := div_nonneg (sq_nonneg _) (by norm_num)
  refine ⟨⟨cell,fun U => by convert (hcell U).1; ext; simp [cellOf],
    fun U => by convert (hcell U).2; ext; simp [cellOf],pat,?_,?_⟩⟩
  · intro U V x z i hz
    have hb := one_ball h hc g0.le hd i (show 3 * eta g ≤ 4 * eta g by linarith)
    refine (coverage h hr (by exact_mod_cast kp) (by omega) hgd _ hb U V x hz
      (by nlinarith) (half x) ?_).trans (by linarith)
    intro U z hz
    obtain ⟨b,rfl⟩ := sg_surj hz
    exact signed_test _ (test (.inr (.inl (x,b,i))) U)
  · intro U V x z i p hz
    have hb := two_balls h hc g0.le hd i p (show 3 * eta g ≤ 4 * eta g by linarith)
      (show 2 * eta g ≤ 4 * eta g by linarith)
    refine (coverage h hr (by exact_mod_cast kp) (by omega) hgd _ hb U V x hz
      (by nlinarith) (half x) ?_).trans (by nlinarith)
    intro U z hz
    obtain ⟨b,rfl⟩ := sg_surj hz
    exact signed_test _ (test (.inr (.inr (x,b,i,p))) U)

end BrualdiShen.Sampling
