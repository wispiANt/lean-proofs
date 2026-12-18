module

public import NearHalf.Repair

@[expose] public section

/-! Choosing a single dimension-independent neighborhood. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n k r t a L : ℕ} {p d δ : ℝ} {I : Finset ℕ}

theorem block_value {F : Family n} (h : Shape r t a F) (hp : 0 < p) :
    μ p F = μ p (omissions (univ : PointSet (t+r*a)) a) := by
  have g : Shape r t a (omissions (univ : PointSet (t+r*a)) a) := ⟨univ,by simp,rfl⟩
  have fit : t+r*a ≤ n := by
    obtain ⟨C,hc,_⟩ := h
    rw [← hc]; exact card_finset_fin_le _
  have odds_eq : 1 + odds p = p⁻¹ := by unfold odds; field_simp; ring
  rw [h.measure hp,g.measure hp]
  simp only [single,odds_eq,show t+r*a-t-r*a = 0 by omega,pow_zero,one_mul]
  rw [← mul_assoc,inv_pow,← div_eq_mul_inv]
  have eq : p^n / p^(n-t-r*a) = p^(t+r*a) := by
    rw [div_eq_iff (by positivity),← pow_add,show t+r*a+(n-t-r*a) = n by omega]
  rw [eq]

theorem block_fair {F : Family n} (h : Shape r t a F) : μ (1/2) F = V r t a := by
  rw [h.measure (by norm_num)]
  obtain ⟨C,hc,_⟩ := h
  exact scale_single (hc ▸ card_finset_fin_le C)

theorem V_le_one (r t a : ℕ) : V r t a ≤ 1 := by
  have h : Shape r t a (omissions (univ : PointSet (t+r*a)) a) := ⟨univ,by simp,rfl⟩
  rw [← block_fair h]
  exact mass_le (by norm_num) (by norm_num) _

theorem block_up (C : PointSet n) (a : ℕ) : Up (omissions C a) := by
  intro X Y hx hs
  refine mem_filter.mpr ⟨mem_univ _,le_trans (card_le_card ?_) (mem_filter.mp hx).2⟩
  intro i hi
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (hs h)⟩

def K (r t a : ℕ) : ℝ := 2^(t+r*a)*((t+r*a:ℕ):ℝ)

theorem block_change {F : Family n} (h : Shape r t a F) (hp : 0 < p) (hu : p ≤ 11/20) :
    |μ p F - V r t a| ≤ K r t a * |p-1/2| := by
  rw [← block_fair h,block_value h hp,block_value h (by norm_num),K,mul_assoc]
  exact mass_change hp hu _

theorem diagonal_stability (hr : 3 ≤ r) (ht : 1 ≤ t) (hi : Peaks r t I)
    (ha : a ∈ I) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ H : ℕ, ∀ n ≥ H, ∀ p : ℝ, |p-1/2| < δ →
      ∀ F : Family n, Up F → Intersecting r t F → V r t a - δ ≤ μ p F →
        ∃ b ∈ I, ∃ C : PointSet n, C.card = t+r*b ∧ distMass p F (omissions C b) < ε := by
  obtain ⟨u,hu,H,stab⟩ := stability hr ht hi ha he
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let v := min (1/20) (min u (u/r))
  have hv : 0 < v := by unfold v; positivity
  refine ⟨v,hv,H,?_⟩
  intro n hn p hp F up h big
  have hpp := abs_lt.mp (hp.trans_le (min_le_left _ _))
  have low : 0 < p := by linarith
  have high : p ≤ 11/20 := by linarith
  have vu : v ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have bound : V r t a ^ r-u ≤ productMass p (fun _ : Fin r => F) := by
    simp only [productMass,prod_const,card_univ,Fintype.card_fin]
    rcases le_total (μ p F) (V r t a) with le|le
    · have diff := pow_change ⟨(V_pos r t a).le,V_le_one r t a⟩
        ⟨mass_nn low high F,mass_le low high F⟩ r
      rw [abs_of_nonneg (sub_nonneg.mpr le)] at diff
      have b := (le_div_iff₀ rp).mp (show v ≤ u/r from
        (min_le_right _ _).trans (min_le_right _ _))
      linarith only [(le_abs_self _).trans diff,b,mul_le_mul_of_nonneg_left big rp.le]
    exact (sub_le_self _ hu.le).trans (pow_le_pow_left₀ (V_pos ..).le le r)
  obtain ⟨b,hb,C,hc,err⟩ := stab n hn p (hp.trans_le vu) _ (fun _ => up) h bound
  exact ⟨b,hb,C,hc,err ⟨0,by omega⟩⟩

theorem choose_width (hδ : 0 < δ) (M : ℝ) (hm : 0 ≤ M) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/100 ∧ 2*d < δ ∧ M*(2*d) ≤ δ/4 := by
  let d := min (1/100) (δ/(8*(M+1)))
  have hd : 0 < d := by unfold d; positivity
  have h := (le_div_iff₀ (by positivity : 0 < 8*(M+1))).mp
    (show d ≤ δ/(8*(M+1)) from min_le_right _ _)
  exact ⟨d,hd,min_le_left _ _,by nlinarith,by linarith⟩

theorem window_cutoff (L : ℕ) (hd : 0 < d) {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, L ≤ N ∧ ∀ n > N, 2*(L:ℝ) < d*n ∧
      1 ≤ η*d^2*((n-L:ℕ):ℝ) := by
  obtain ⟨x,hx⟩ := exists_nat_gt (2*(L:ℝ)/d)
  obtain ⟨y,hy⟩ := exists_nat_gt (1/(η*d^2))
  refine ⟨L+x+y,by omega,fun n hn => ⟨?_,?_⟩⟩
  · rw [mul_comm d]; exact (div_lt_iff₀ hd).mp (hx.trans_le (by exact_mod_cast
      (show x ≤ n by omega)))
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp (hy.trans_le
    (show (y:ℝ) ≤ ((n-L:ℕ):ℝ) by exact_mod_cast (show y ≤ n-L by omega)))).le

theorem window_bounds (hd : 0 < d) (du : d ≤ 1/100) (hn : 0 < n)
    (large : 2*(L:ℝ) < d*n) (near : |(k:ℝ)/n-1/2| < d/2) :
    n*(1/2-2*d)+d*n ≤ k ∧ k+d*n ≤ n*(1/2+2*d) ∧
    (∀ h ≤ L, h ≤ k ∧ k+h ≤ n-h ∧ 5*k ≤ 3*(n-h) ∧ n+4*h ≤ 4*k ∧
      4*k+4*h ≤ 3*n ∧ 0 < n-h ∧ k+d*((n-h:ℕ):ℝ) ≤ ((n-h:ℕ):ℝ)*(1/2+2*d)) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have u := (div_lt_iff₀ np).mp (show (k:ℝ)/n < d/2+1/2 by linarith [abs_lt.mp near])
  have l := (lt_div_iff₀ np).mp (show 1/2-d/2 < (k:ℝ)/n by linarith [abs_lt.mp near])
  have dh := mul_le_mul_of_nonneg_right du np.le
  have dp := mul_pos hd np
  refine ⟨by linarith,by linarith,?_⟩
  intro h hh
  have le : (h:ℝ) ≤ L := by exact_mod_cast hh
  have h₁ : h ≤ k := by exact_mod_cast (show (h:ℝ) ≤ k by linarith)
  have h₂ : k+h+h ≤ n := by exact_mod_cast (show (k:ℝ)+h+h ≤ n by linarith)
  have h₃ : 5*k+3*h ≤ 3*n := by exact_mod_cast (show 5*(k:ℝ)+3*h ≤ 3*n by linarith)
  refine ⟨h₁,by omega,by omega,?_,?_,?_,?_⟩
  · exact_mod_cast (show (n:ℝ)+4*h ≤ 4*k by linarith)
  · exact_mod_cast (show 4*(k:ℝ)+4*h ≤ 3*n by linarith)
  · omega
  rw [Nat.cast_sub (by omega)]
  linarith [mul_le_mul_of_nonneg_right du (Nat.cast_nonneg (α := ℝ) h)]
end NearHalf
