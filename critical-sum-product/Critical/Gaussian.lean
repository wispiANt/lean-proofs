module
public import Critical.Maximum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset CrossMany Filter Topology Real
namespace Critical
variable {r n t : ℕ} {p x c : Fin r → ℝ}

def quant (p x : Fin r → ℝ) (i : Fin r) := σ (p i) * Function.invFun Φ (x i)
def ranks (p x : Fin r → ℝ) (n : ℕ) (i : Fin r) := rank n (1-p i) (x i)

structure Profile (p : Fin r → ℝ) (t : ℕ) (x : Fin r → ℝ) : Prop where
  interior : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1
  bound : ∀ᶠ m : ℕ in atTop, ∑ i, ranks p x m i ≤ (m : ℝ)-t

theorem profile_of_cross (hp : Parameters p) (ht : r ≤ t) (hn : t ≤ n)
    {U : Fin r → Family n} (h : Cross t U) (pos : 0 < score p U) :
    Profile p t (fun i => μ (p i) (U i)) := by
  have px (i) : 0 < μ (p i) (U i) := by
    refine lt_of_le_of_ne (mass_mem (hp.valid i) _).1 ?_
    intro e
    exact pos.ne' (prod_eq_zero (mem_univ i) e.symm)
  have ne {m : ℕ} {V : Fin r → Family m} (e : ∀ i, μ (p i) (V i) = μ (p i) (U i))
      (i) : (dual (V i)).Nonempty := by
    by_contra hn'
    have E := (mass_dual (p i) (V i)).trans (e i)
    rw [not_nonempty_iff_eq_empty.mp hn'] at E
    exact (px i).ne (by simpa [μ] using E)
  constructor
  · intro i
    refine ⟨px i,?_⟩
    have hu := (cross_iff hn U).mp h
    have s : dual (U i) ⊂ univ := by
      refine ⟨subset_univ _,fun g => ?_⟩
      have b := row_size (ne (V := U) (fun _ => rfl)) hu i (g (mem_univ univ))
      rw [card_univ,Fintype.card_fin] at b
      have := hp.rows
      omega
    rw [← mass_dual (p i)]
    exact (mass_strict (hp.omit i) s).trans_eq (mass_univ _ _)
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨V,hv,e⟩ := extend_cross h p hm
  have a := rank_bound hp.rows ht (hn.trans hm) (fun i => 1-p i) hp.omit hp.critical
    (fun i => dual (V i)) (ne e) ((cross_iff (hn.trans hm) V).mp hv)
  have l := a.1
  simp only [mass_dual,e,Nat.cast_sub (hn.trans hm)] at l
  exact l

theorem Profile.limit (hp : Parameters p) (P : Profile p t x) (i : Fin r) :
    Tendsto (fun n => offset (1-p i) n (ranks p x n i)) atTop (𝓝 (quant p x i)) := by
  simpa [quant,ranks,sigma_compl] using rank_limit (hp.omit i) (P.interior i)

theorem Profile.total_limit (hp : Parameters p) (P : Profile p t x) :
    Tendsto (fun n : ℕ => ((∑ i, ranks p x n i)-n) / √n) atTop (𝓝 (∑ i, quant p x i)) := by
  have h := tendsto_finsetSum univ (fun i _ => P.limit hp i)
  simpa only [offset,← sum_div,sum_sub_distrib,← mul_sum,hp.critical,mul_one] using h

theorem Profile.nonpos (hp : Parameters p) (P : Profile p t x) :
    ∑ i, quant p x i ≤ 0 := by
  apply le_of_tendsto (P.total_limit hp)
  filter_upwards [P.bound] with m hm
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sqrt_nonneg _)

theorem gaussian_le_G (hc : ∑ i, c i = 0) (p : Fin r → ℝ) :
    gaussian p c ≤ G p := by
  unfold G
  apply le_csSup _ (show gaussian p c ∈ {y | ∃ d : Fin r → ℝ, (∑ i, d i) = 0 ∧ gaussian p d = y}
    from ⟨c,hc,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨d,_,rfl⟩
  exact prod_le_one₀ (fun i _ => (Phi_mem _).1.le) (fun i _ => (Phi_mem _).2.le)

theorem G_pos (p : Fin r → ℝ) : 0 < G p :=
  lt_of_lt_of_le (prod_pos (fun i _ => (Phi_mem _).1))
    (gaussian_le_G (c := fun _ => 0) (by simp) p)

def balance (c : Fin r → ℝ) (i : Fin r) := c i - (∑ j, c j)/r

theorem balance_sum (hr : 0 < r) (c : Fin r → ℝ) : ∑ i, balance c i = 0 := by
  simp only [balance,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0),sub_self]

theorem normal_quant (hp : Parameters p) (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) (i) :
    normalMass (p i) (quant p x i) = x i := by
  rw [normalMass,quant,mul_div_cancel_left₀ _ (sigma_pos (hp.valid i)).ne',Phi_inv (hx i)]

theorem normal_strict (hp : Parameters p) (i) : StrictMono (normalMass (p i)) :=
  fun _ _ h => Phi_strict (div_lt_div_of_pos_right h (sigma_pos (hp.valid i)))

theorem Profile.le_G (hp : Parameters p) (P : Profile p t x) :
    ∏ i, x i ≤ G p := by
  have hr : 0 < r := by have := hp.rows; omega
  refine le_trans ?_ (gaussian_le_G (balance_sum hr (quant p x)) p)
  refine Finset.prod_le_prod₀ (fun i _ => (P.interior i).1.le) fun i _ => ?_
  exact (normal_quant hp P.interior i).ge.trans ((normal_strict hp i).monotone
    (by unfold balance; linarith [div_nonpos_of_nonpos_of_nonneg (P.nonpos hp) (Nat.cast_nonneg (α := ℝ) r)]))

theorem M_eq_G (hp : Parameters p) (ht : r ≤ t) : M p t = G p := by
  refine le_antisymm (ciSup_le fun n => ?_) (G_le_M hp t)
  obtain ⟨U,h,e⟩ := Mn_realized hp t (n+t)
  rw [← e]
  by_cases pos : 0 < score p U
  · exact (profile_of_cross hp ht (Nat.le_add_left _ _) h pos).le_G hp
  exact (le_of_not_gt pos).trans (G_pos p).le

end Critical
