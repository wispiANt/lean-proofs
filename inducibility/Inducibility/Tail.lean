module

public import Inducibility.Cutoff
public import Inducibility.Scalar

@[expose] public section
noncomputable section
namespace Inducibility.Cutoff
open Finset Filter Topology
open scoped Classical

variable {α : Type} [Fintype α] (M : Model α)

lemma prob_delete (m k : ℕ) : prob M m k ≤ prob M (m+1) k + m*M.p := by
  rw [prob, prob, avg_cons, Model.p, mul_sum]
  conv_lhs => rw [← one_mul (avg _ _ _), ← M.total, sum_mul]
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [mul_left_comm (m : ℝ), ← mul_add, ← avg_hits, ← avg_add]
  apply mul_le_mul_of_nonneg_left _ (M.pos v)
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nonneg_mass M x)
  dsimp only
  rw [M.pairs_cons]
  by_cases h : (M.hits v x).card = 0
  · simp [h]
  have ht : (1:ℝ) ≤ (M.hits v x).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  unfold test
  split_ifs <;> linarith

lemma smallhits_exp {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ) :
    let x := (n:ℝ)*d
    (1-d)^n * (1+x+x^2/4) ≤ 1 := by
  let x := (n:ℝ)*d
  change (1-d)^n * (1+x+x^2/4) ≤ 1
  have h : 1+x+x^2/4 ≤ Real.exp x := by
    have h₁ := Real.add_one_le_exp (x/2)
    have h₂ := pow_le_pow_left₀ (by unfold x; positivity) h₁ 2
    rw [sq (Real.exp _), ← Real.exp_add, add_halves] at h₂
    linarith
  have h' : (1-d)^n ≤ Real.exp (-x) := by
    unfold x
    rw [← mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hd') (by linarith [Real.add_one_le_exp (-d)]) _
  exact (mul_le_mul h' h (by unfold x; positivity) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

def smallhits (m : ℕ) (d : ℝ) := (1-d)^m + ((m:ℝ) * d * (1-d)^(m-1))

lemma smallhits_aux {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ) {k : ℝ}
    (hk : k*(1+(n:ℝ)*d) ≤ 1+(n:ℝ)*d+((n:ℝ)*d)^2/4) :
    k * smallhits (n+1) d ≤ 1 := by
  refine le_trans ?_ (smallhits_exp hd hd' n)
  convert mul_le_mul_of_nonneg_left hk (pow_nonneg (sub_nonneg.mpr hd') n) using 1
  simp only [smallhits, pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

lemma smallhits_gap {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {m : ℕ}
    (hm : 3 ≤ m) (he : 0 < e) (he' : e ≤ 1) (hte : e ≤ ((m+1:ℕ):ℝ)*d) :
    (1+e^2/32) * smallhits m d ≤ 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  apply smallhits_aux hd hd'
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  push_cast at hte
  have hx : e/2 ≤ (n:ℝ)*d := by nlinarith
  have hxx := mul_le_mul_of_nonneg_right hx (show 0 ≤ (n:ℝ)*d by positivity)
  have he2 := pow_le_pow_left₀ (by positivity) hx 2
  have hxx' := mul_le_mul_of_nonneg_right hxx he.le
  have hxx'' := mul_le_mul_of_nonneg_left he' (sq_nonneg ((n:ℝ)*d))
  linarith [sq_nonneg e]

lemma smallhits_large {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) {m : ℕ}
    (hm : 3 ≤ m) (hte : 64 ≤ ((m+1:ℕ):ℝ)*d) :
    4 * smallhits m d ≤ 1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  apply smallhits_aux hd hd'
  have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  push_cast at hte
  have hx : 32 ≤ (n:ℝ)*d := by nlinarith
  nlinarith

lemma exp_lb : (27:ℝ)/100 < Real.exp (-1) := by
  have h := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (-(1:ℝ)/3)) 3
  rw [← Real.exp_nat_mul, show (↑(3:ℕ):ℝ)*(-1/3) = -1 by norm_num] at h
  linarith

lemma finite_cutoff_aux {C δ e y L : ℝ} (hc : 27/100 < C) (he : 0 < e)
    (he' : e ≤ 1) (hd : δ = e^2/10000) (hl : C-δ ≤ L)
    (hu : L ≤ y*(C+2*δ) + 4*δ) (hy : (1+e^2/32)*y ≤ 1) : False := by
  have hd0 : 0 < δ := hd.symm ▸ (by positivity : 0 < e^2/10000)
  have h1 : (1+e^2/32) ≤ 2 := by nlinarith
  have h2 : C - 5*δ ≤ y*(C+2*δ) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1+e^2/32))
  have h4 := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ C+2*δ)
  have h5 := mul_le_mul_of_nonneg_right h1 hd0.le
  have h6 := mul_lt_mul_of_pos_right hc (sq_pos_of_pos he)
  linarith

lemma finite_cutoff (v : α) {t : ℕ} (ht : 4 ≤ t)
    {e δ : ℝ} (he : 0 < e) (he' : e ≤ 1) (hd : δ = e^2/10000)
    (hS : M.S t ≤ Real.exp (-1) + δ)
    (hB : M.B t ≤ Real.exp (-1) + δ)
    (hL : Real.exp (-1) - δ ≤ (M.h t v).2)
    (hp : (t:ℝ)*M.p ≤ δ/64)
    (hj : (t:ℝ)*M.d v ≤ 64 → (t:ℝ)^2 * joint M v ≤ δ) :
    (t:ℝ)*M.d v ≤ e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hm : 3 ≤ m := by omega
  let T := ((m+1:ℕ):ℝ)
  obtain ⟨h0,h1⟩ := deg M v
  have hδ : δ ≤ 1/10000 := by nlinarith
  have hδ' : 0 < δ := hd.symm ▸ (by positivity : 0 < e^2/10000)
  have hc : T*M.d v ≤ 64 := by
    by_contra! h
    have h2 := smallhits_large h0 h1 hm h.le
    have large : (M.h (m+1) v).2 ≤ smallhits m (M.d v) := conditional_coarse M v m
    linarith only [exp_lb, hδ, hL, h2, large]
  by_contra! h
  refine finite_cutoff_aux exp_lb he he' hd hL ?_ (smallhits_gap h0 h1 hm he he' h.le)
  have hmT : (m : ℝ) ≤ T := by unfold T; exact_mod_cast Nat.le_succ m
  have hp' := p_pos M
  have hmp := (mul_le_mul_of_nonneg_right hmT hp').trans hp
  have hs1 := prob_delete M m 1
  have hb1 := prob_delete M m 0
  rw [prob_S, prob_S] at hs1
  rw [prob_B, prob_B] at hb1
  have hs : M.S m ≤ Real.exp (-1) + 2*δ := by linarith
  have hb : M.B m ≤ Real.exp (-1) + 2*δ := by linarith
  refine (conditional_upper M v m).trans (add_le_add ?_ ?_)
  · rw [smallhits, add_mul]
    have h2 := sub_nonneg.mpr h1
    exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_le_mul_of_nonneg_left hb (by positivity))
  · have h2 : ((m-1:ℕ) : ℝ) ≤ T := le_trans (by exact_mod_cast Nat.sub_le m 1) hmT
    have h3 := joint_pos M v
    change T*M.p ≤ δ/64 at hp
    have h4 := mul_le_mul hc hp (by unfold T; positivity) (by norm_num)
    calc
      _ ≤ 2*T*(T*(M.d v * M.p + joint M v)) := by gcongr
      _ ≤ 4*δ := by
        have h5 : T^2 * joint M v ≤ δ := hj hc
        linarith

lemma joint_small_aux {δ B g a : ℝ} (hδ : 0 < δ)
    (hb : B ≤ Real.exp (-1) + δ^2/1000000)
    (ha : a ≤ δ^2/1000000)
    (hg : Real.exp (-1) - δ^2/1000000 ≤ g) (hg' : 1/4 ≤ g) :
    (B+a-g)/g * 256/(δ/128) ≤ δ/2 := by
  have h1 : 0 < g := by linarith
  have h2 : (B+a-g)/g ≤ 12 * δ^2/1000000 := by
    rw [div_le_iff₀ h1]
    linarith [mul_le_mul_of_nonneg_left hg' (sq_nonneg δ)]
  rw [div_le_iff₀ (by positivity)]
  linarith [sq_nonneg δ]

lemma lower_cond {s L T δ : ℝ} (ht : 0 < T)
    (hs : Real.exp (-1) - δ/2 ≤ s)
    (hL : T * (s - L) ≤ 2 * Real.sqrt T)
    (hd : 2 / Real.sqrt T ≤ δ/2) : Real.exp (-1) - δ ≤ L := by
  have hr := Real.sqrt_pos_of_pos ht
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hd) hr.le
  rw [mul_assoc, Real.mul_self_sqrt ht.le] at hh
  exact (mul_le_mul_iff_right₀ ht).mp (by linarith [mul_le_mul_of_nonneg_left hs ht.le])


/-- Uniform degree cutoff on the support of a penalized optimizer. -/
theorem small_degree {β : ℕ → Type} [∀ i, Fintype (β i)] (N : ∀ i, Model (β i))
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hp : Tendsto (fun i => (t i : ℝ)^2 * (N i).p) atTop (𝓝 2))
    (hs : Tendsto (fun i => (N i).S (t i)) atTop (𝓝 (Real.exp (-1))))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (N i).B (t i) ≤ Real.exp (-1) + ε)
    (ho : ∀ᶠ i in atTop, ∀ v, 0 < (N i).w v →
      (t i : ℝ) * ((N i).S (t i) - ((N i).h (t i) v).2) ≤ 2 * Real.sqrt (t i))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ v, 0 < (N i).w v → (t i : ℝ) * (N i).d v ≤ ε := by
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have he' : e ≤ 1 := min_le_right ..
  let δ := e^2/10000
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by unfold δ; nlinarith
  let η := δ^2/1000000
  have hη : 0 < η := by unfold η; positivity
  have hlin := Scalar.linear_limit ht (p := fun i => (N i).p) hp
  have hg := Scalar.G_limit ht (p := fun i => (N i).p) hp
  have ha : Tendsto (fun i => (t i : ℝ)^3 * (N i).p^2) atTop (𝓝 0) := by
    have h := hp.mul hlin
    rw [mul_zero] at h
    exact h.congr (fun i => by ring)
  have hr : Tendsto (fun i => 2 / Real.sqrt (t i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ht))
  filter_upwards [ht.eventually (eventually_ge_atTop 8), ho, hb δ hδ, hb η hη,
    hs.eventually_lt_const (lt_add_of_pos_right _ hδ),
    hs.eventually_const_lt (sub_lt_self _ (half_pos hδ)),
    hr.eventually_lt_const (half_pos hδ),
    hlin.eventually_lt_const (show 0 < δ/64 by positivity),
    hg.eventually_const_lt (sub_lt_self _ hη),
    hg.eventually_const_lt (show 1/4 < Real.exp (-1) by linarith [exp_lb]),
    ha.eventually_lt_const hη] with i hti hoi hbi hbi' hsi hsi' hri hpi hgi hgi' hai
  intro v hv
  have ht' : 0 < (t i : ℝ) := by exact_mod_cast (show 0 < t i by omega)
  refine le_trans ?_ (min_le_left ε 1)
  refine finite_cutoff (N i) v (by omega : 4 ≤ t i) he he' rfl hsi.le hbi
    (lower_cond ht' hsi'.le (hoi v hv) hri.le) hpi.le ?_
  intro hv'
  have h1 := joint_tail (N i) v (t i) (δ/128) hti (by linarith) (by positivity) (by linarith)
  have h2 := joint_small_aux hδ hbi' hai.le hgi.le hgi'.le
  have h3 := mul_le_mul_of_nonneg_right hv' (by positivity : 0 ≤ δ/128)
  exact (h1.trans (add_le_add h3 h2)).trans_eq (by change 64 * (δ/128) + δ/2 = δ; ring)

lemma exists_support_max :
    ∃ v, 0 < M.w v ∧ ∀ u, 0 < M.w u → M.d u ≤ M.d v := by
  let s := univ.filter fun v => 0 < M.w v
  have h : s.Nonempty := by
    by_contra h
    have hz (v : α) : M.w v = 0 := by
      refine le_antisymm (le_of_not_gt fun hv => h ?_) (M.pos v)
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
    have h0 := M.total
    simp [hz] at h0
  obtain ⟨v,hv,hm⟩ := exists_max_image s M.d h
  exact ⟨v, (mem_filter.mp hv).2, fun u hu => hm u (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩

/-- The support maximum can be used as a bound for every degree of the trimmed model. -/
theorem exists_degree_bound {β : ℕ → Type} [∀ i, Fintype (β i)] (N : ∀ i, Model (β i))
    {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hp : Tendsto (fun i => (t i : ℝ)^2 * (N i).p) atTop (𝓝 2))
    (hs : Tendsto (fun i => (N i).S (t i)) atTop (𝓝 (Real.exp (-1))))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, (N i).B (t i) ≤ Real.exp (-1) + ε)
    (ho : ∀ᶠ i in atTop, ∀ v, 0 < (N i).w v →
      (t i : ℝ) * ((N i).S (t i) - ((N i).h (t i) v).2) ≤ 2 * Real.sqrt (t i)) :
    ∃ Δ : ℕ → ℝ, (∀ i, 0 ≤ Δ i) ∧ (∀ i v, 0 < (N i).w v → (N i).d v ≤ Δ i) ∧
      Tendsto (fun i => (t i : ℝ) * Δ i) atTop (𝓝 0) := by
  choose v hv hm using fun i => exists_support_max (N i)
  refine ⟨fun i => (N i).d (v i), fun i => (deg (N i) (v i)).1, hm, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [small_degree N ht hp hs hb ho _ (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (deg (N i) (v i)).1)]
  exact lt_of_le_of_lt (hi (v i) (hv i)) (half_lt_self hε)

end Inducibility.Cutoff
