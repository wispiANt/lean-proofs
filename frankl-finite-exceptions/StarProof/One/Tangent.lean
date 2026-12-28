module

public import StarProof.One.Perm

@[expose] public section

/-! The product bound for `t = 1`: tangent lines and rotation of the block sizes. -/
open Finset
namespace One
open StarProofLastStretch
variable {n r d : ℕ} {D : Fin r → Finset ℕ → Prop}

/-- weight of a block size -/
noncomputable def wt (n e : ℕ) : ℝ := - ((1 - (e:ℝ)/n) * Real.log (1 - (e:ℝ)/n))

theorem q_pos {e : ℕ} (h : e < n) : 0 < 1 - (e:ℝ)/n := by
  have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [sub_pos, div_lt_one this]; exact_mod_cast h

theorem q_le {e : ℕ} : 1 - (e:ℝ)/n ≤ 1 := by
  have : (0:ℝ) ≤ (e:ℝ)/n := by positivity
  linarith

theorem q_lt {e : ℕ} (he : 0 < e) (h : e < n) : 1 - (e:ℝ)/n < 1 := by
  have h1 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (0:ℝ) < e := by exact_mod_cast he
  have : (0:ℝ) < (e:ℝ)/n := by positivity
  linarith

theorem wt_nonneg {e : ℕ} (h : e < n) : 0 ≤ wt n e := by
  have := Real.log_nonpos (q_pos h).le q_le
  unfold wt; nlinarith [q_pos h]

theorem wt_pos {e : ℕ} (he : 0 < e) (h : e < n) : 0 < wt n e := by
  have := Real.log_neg (q_pos h) (q_lt he h)
  unfold wt; nlinarith [q_pos h]

/-- shadow bound as a tangent line -/
theorem tangent {D : Finset ℕ → Prop} {e : ℕ} (hd0 : 0 < d) (hd : d < n) (hed : e ≤ d)
    (hD : 0 < avg (range n) d (ch D)) :
    let y := Real.log (avg (range n) d (ch D)) / Real.log (1 - (d:ℝ)/n)
    1 - (e:ℝ)/n + wt n e * (1 - y) ≤ avg (range n) e (ch (Hs n d D)) ∧
    (0 < e → y ≠ 1 → 1 - (e:ℝ)/n + wt n e * (1 - y) < avg (range n) e (ch (Hs n d D))) := by
  intro y
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine ⟨?_, fun h => absurd h (lt_irrefl _)⟩
    rw [hs_sh.full (by omega) (by rw [card_range]; omega) (Or.inl rfl) hD]
    simp [wt]
  have hp0 := q_pos hd
  have hp1 := q_lt hd0 hd
  have hq0 := q_pos (show e < n by omega)
  have hq1 := q_lt he (show e < n by omega)
  have lp := Real.log_neg hp0 hp1
  have lq := Real.log_neg hq0 hq1
  have hpq : 1 - (d:ℝ)/n ≤ 1 - (e:ℝ)/n := by gcongr
  set p := 1 - (d:ℝ)/n
  set q := 1 - (e:ℝ)/n
  set α := Real.log q / Real.log p with hα
  have a0 : 0 < α := div_pos_of_neg_of_neg lq lp
  have a1 : α ≤ 1 := by rw [hα, div_le_one_of_neg lp]; exact Real.log_le_log hp0 hpq
  have hpa : p^α = q := by
    rw [Real.rpow_def_of_pos hp0, hα, mul_div_cancel₀ _ lp.ne, Real.exp_log hq0]
  have h1 := power n (range n) (card_range n) d e D (Hs n d D) α a0 a1 hed hd.le hpa.le hs_sh
  have h2 : avg (range n) d (ch D) ^ α = q * Real.exp (Real.log q * (y - 1)) := by
    rw [Real.rpow_def_of_pos hD]
    conv_rhs => rw [← Real.exp_log hq0, Real.log_exp]
    rw [← Real.exp_add]
    congr 1
    simp only [hα, y]; field_simp; ring
  rw [h2] at h1
  have e1 : q + wt n e * (1 - y) = q * (Real.log q * (y-1) + 1) := by unfold wt; ring
  rw [e1]
  constructor
  · refine le_trans ?_ h1
    gcongr; exact Real.add_one_le_exp _
  · intro _ hy
    refine lt_of_lt_of_le ?_ h1
    refine mul_lt_mul_of_pos_left (Real.add_one_lt_exp ?_) hq0
    exact mul_ne_zero lq.ne (sub_ne_zero.mpr hy)

theorem sum_q (hn : 0 < n) (e : Fin r → ℕ) (he : ∑ i, e i = n) : ∑ i, (1 - (e i:ℝ)/n) = (r:ℝ) - 1 := by
  rw [sum_sub_distrib, ← sum_div]
  have : (∑ i, (e i:ℝ)) = n := by exact_mod_cast he
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [this, div_self h0]; simp

/-- balanced block sizes -/
theorem sizes (hr : 0 < r) (h : n ≤ r * d) :
    ∃ e : Fin r → ℕ, ∑ i, e i = n ∧ (∀ i, e i ≤ d) ∧ (∀ i, n / r ≤ e i ∧ e i ≤ n / r + 1) := by
  refine ⟨fun i => n / r + if i.val < n % r then 1 else 0, ?_, fun i => ?_, fun i => ?_⟩
  · rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter]
    have : (univ.filter fun i : Fin r => i.val < n % r).card = n % r := by
      have h1 : n % r ≤ r := (Nat.mod_lt _ hr).le
      rw [Fin.card_filter_val_lt]; omega
    rw [this]; exact Nat.div_add_mod n r
  · have h1 := Nat.div_add_mod n r
    simp only
    split_ifs with h2
    · by_contra h3
      have : r * d ≤ r * (n/r) := Nat.mul_le_mul_left _ (by omega)
      omega
    · by_contra h3
      have : r * (d+1) ≤ r * (n/r) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add] at this; omega
  · simp only; split_ifs <;> omega

/-- **product bound**, logarithmic form -/
theorem log_bound (hd0 : 0 < d) (hd : d < n) (hn : n ≤ r * d) (hC : NoCover n d D)
    (hD : ∀ i, 0 < avg (range n) d (ch (D i))) :
    let y := fun i => Real.log (avg (range n) d (ch (D i))) / Real.log (1 - (d:ℝ)/n)
    (r:ℝ) ≤ ∑ i, y i ∧ (∑ i, y i ≤ r → ∀ i, y i = 1) := by
  intro y
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨e, he1, he2, -⟩ := sizes hr hn
  have hsum : ∀ s : Fin r, ∑ i, e (i + s) = n := fun s => by
    rw [← he1]; exact Equiv.sum_comp (Equiv.addRight s) e
  have hq : ∀ s : Fin r, ∑ i, (1 - (e (i+s):ℝ)/n) = (r:ℝ) - 1 := fun s => sum_q (by omega) _ (hsum s)
  have hb : ∀ s : Fin r, ∑ i, avg (range n) (e (i+s)) (ch (Hs n d (D i))) ≤ (r:ℝ) - 1 := fun s => by
    obtain ⟨c, hc⟩ := exists_col (fun i => e (i+s)) (hsum s)
    exact (couple hC hc).1
  have hlt : ∀ i, e i < n := fun i => (he2 i).trans_lt hd
  have h1 : ∀ s : Fin r, ∑ i, wt n (e (i+s)) * (1 - y i) ≤ 0 := fun s => by
    have h2 : ∑ i, (1 - (e (i+s):ℝ)/n + wt n (e (i+s)) * (1 - y i)) ≤
      ∑ i, avg (range n) (e (i+s)) (ch (Hs n d (D i))) :=
      sum_le_sum fun i _ => (tangent hd0 hd (he2 _) (hD i)).1
    rw [sum_add_distrib, hq] at h2
    linarith [hb s]
  set W := ∑ s, wt n (e s) with hW
  have hsw : ∑ s : Fin r, ∑ i, wt n (e (i+s)) * (1 - y i) = W * ∑ i, (1 - y i) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul]; congr 1
    exact Equiv.sum_comp (Equiv.addLeft i) fun s => wt n (e s)
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < e j := by
    by_contra hh; push Not at hh
    have : ∑ i, e i = 0 := sum_eq_zero fun i _ => by have := hh i; omega
    omega
  have hWp : 0 < W := sum_pos' (fun i _ => wt_nonneg (hlt i)) ⟨j0, mem_univ _, wt_pos hj0 (hlt j0)⟩
  have hone : ∑ i : Fin r, (1 - y i) = r - ∑ i, y i := by simp
  constructor
  · have := sum_nonpos fun s (_ : s ∈ (univ : Finset (Fin r))) => h1 s
    rw [hsw, hone] at this
    by_contra hh; push Not at hh
    have := mul_pos hWp (sub_pos.mpr hh)
    linarith
  · intro hle i0
    by_contra hy
    have hs : ∑ i, wt n (e (i+(j0-i0))) * (1 - y i) < 0 := by
      have h2 : ∑ i, (1 - (e (i+(j0-i0)):ℝ)/n + wt n (e (i+(j0-i0))) * (1 - y i)) <
        ∑ i, avg (range n) (e (i+(j0-i0))) (ch (Hs n d (D i))) :=
        sum_lt_sum (fun i _ => (tangent hd0 hd (he2 _) (hD i)).1)
          ⟨i0, mem_univ _, (tangent hd0 hd (he2 _) (hD i0)).2 (by rw [add_sub_cancel]; exact hj0) hy⟩
      rw [sum_add_distrib, hq] at h2
      linarith [hb (j0-i0)]
    have := sum_lt_sum (fun s (_ : s ∈ (univ : Finset (Fin r))) => h1 s) ⟨_, mem_univ _, hs⟩
    rw [hsw, hone, sum_const_zero] at this
    have := mul_nonneg hWp.le (sub_nonneg.mpr hle)
    linarith

/-- Equality data shared by the shadow and common-centre arguments. -/
structure Tight (n d : ℕ) (D : Fin r → Finset ℕ → Prop) : Prop where
  noCover : NoCover n d D
  density : ∀ i, avg (range n) d (ch (D i)) = 1 - (d:ℝ)/n

/-- all densities `1 - d/n`: every shadow bound is sharp and every partition has exactly one failure -/
theorem sharp (hd0 : 0 < d) (hd : d < n) (tight : Tight n d D) {e : Fin r → ℕ} (he1 : ∑ i, e i = n)
    (he2 : ∀ i, e i ≤ d) {c : Fin n → Fin r} (hc : ∀ i, (univ.filter fun x => c x = i).card = e i) :
    (∀ i, avg (range n) (e i) (ch (Hs n d (D i))) = 1 - (e i:ℝ)/n) ∧
    ∀ σ, ∑ i, ch (Hs n d (D i)) (bl (univ.filter fun x => c x = i) σ) = (r:ℝ) - 1 := by
  have hp0 := q_pos hd
  have lp := Real.log_neg hp0 (q_lt hd0 hd)
  have h1 : ∀ i ∈ (univ : Finset (Fin r)), 1 - (e i:ℝ)/n ≤ avg (range n) (e i) (ch (Hs n d (D i))) := by
    intro i _
    have := (tangent hd0 hd (he2 i) (by rw [tight.density i]; exact hp0)).1
    rw [tight.density i, div_self lp.ne] at this
    linarith
  have h2 := sum_q (by omega) e he1
  obtain ⟨h3, h4⟩ := couple tight.noCover hc
  have h5 := sum_le_sum h1
  rw [h2] at h5
  refine ⟨fun i => ((sum_eq_sum_iff_of_le h1).mp (by rw [h2]; exact le_antisymm h5 h3) i (mem_univ _)).symm, h4 h5⟩

end One
