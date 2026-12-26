module
public import CrossMany.Shadow
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ : ℝ}

def alpha (p : Fin r → ℝ) (G : Fin r → Family (n+1)) (i : Fin r) :=
  deg (oddsVec p i) (G i) (Fin.last n) / weight (oddsVec p i) (G i)

theorem Obstruction.pos (h : Obstruction p t n G) (hp : Valid p) (i : Fin r) :
    0 < weight (oddsVec p i) (G i) := positive (odds_pos (hp i)) (h.ne i)

theorem Obstruction.last_le (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (hx : Root p θ) (i : Fin r) : alpha p G i ≤ rates p θ i := by
  have hw (i) : 0 < oddsVec p i := odds_pos (hp i)
  obtain ⟨y,y1,hy,m⟩ := (section_ratio hw (by omega) h.size h.prev h.union h.ne h.down h.dom).resolve_left h.bad
  have e (j) : (1+oddsVec p j)*p j = 1 := by
    rw [add_mul,oddsVec,odds,div_mul_cancel₀ _ (hp j).1.ne']; ring
  have f (j) : (1+y*oddsVec p j)*p j = p j+(1-p j)*y := by
    rw [add_mul,mul_assoc,oddsVec,odds,div_mul_cancel₀ _ (hp j).1.ne']; ring
  have l := mul_le_mul_of_nonneg_right hy (prod_pos (s := univ) (f := p) fun j _ => (hp j).1).le
  rw [mul_assoc,← prod_mul_distrib,← prod_mul_distrib] at l
  simp only [e,f,prod_const_one,mul_one] at l
  have b := root_barrier hr hp hx y1 l
  have u := (m i).trans (mul_le_mul_of_nonneg_right b (nonneg (hw i) _))
  have a : rates p θ i = θ*oddsVec p i*(1-rates p θ i) := by
    have := (hp i).1
    have := add_pos (hp i).1 (mul_pos (sub_pos.mpr (hp i).2) hx.1)
    unfold rates rate oddsVec odds
    field_simp
    ring
  have a1 : rates p θ i < 1 :=
    (rate_range (hp i) ⟨hx.1,hx.2.1⟩).2.trans (sub_lt_self _ (hp i).1)
  rw [alpha,div_le_iff₀ (h.pos hp i),deg_last,section_weight]
  linarith only [mul_le_mul_of_nonneg_left u (mul_pos (hw i) (sub_pos.mpr a1)).le,
    congrArg (· * weight (oddsVec p i) (absent (G i))) a]

theorem Obstruction.last_step (h : Obstruction p t n G) (hp : Valid p) (i : Fin r) :
    singleMass (alpha p G) i * total (oddsVec p) G =
      oddsVec p i * total (oddsVec p) (EF.slice G i) := by
  let w := oddsVec p
  have a (j) : alpha p G j * weight (w j) (G j) = w j * weight (w j) (present (G j)) := by
    rw [alpha,div_mul_cancel₀ _ (h.pos hp j).ne',deg_last]
  have b (j) (hj : j ∈ univ.erase i) :
      (1-alpha p G j)*weight (w j) (G j) = weight (w j) (EF.slice G i j) := by
    rw [sub_mul,one_mul,a,section_weight,EF.slice,ite_eq_right (mem_erase.mp hj).1]
    ring
  unfold singleMass total
  rw [← mul_prod_erase _ _ (mem_univ i),mul_mul_mul_comm,a,
    ← prod_mul_distrib,prod_congr rfl b,← mul_prod_erase univ
      (fun j => weight (oddsVec p j) (EF.slice G i j)) (mem_univ i)]
  simp [EF.slice,w,mul_assoc]

theorem rate_single_scale (hp : Valid p) (hx : Root p θ) (i : Fin r) :
    singleMass (rates p θ) i = oddsVec p i * ∏ j, p j := by
  rw [single_rates hp hx,← mul_prod_erase _ p (mem_univ i),← mul_assoc,
    oddsVec,odds,div_mul_cancel₀ _ (hp i).1.ne']


theorem Obstruction.compare (h : Obstruction p t n G) (hp : Valid p) (hx : Root p θ)
    {l : ℕ} {a : Fin r → ℕ} (ha : (l,a) ∈ data r n t)
    (best : ∀ d ∈ data r n t, nval (oddsVec p) n d ≤ nval (oddsVec p) n (l,a))
    (i : Fin r) :
    singleMass (alpha p G) i ≤ (freq p (l+1) a i + 1/((l:ℝ)+1)) *
      ∏ j ∈ univ.erase i, (1-freq p (l+1) a j) := by
  let w := oddsVec p
  have hw (j) : 0 < w j := odds_pos (hp j)
  have tm := h.size
  obtain ⟨hu,hv,hs⟩ := mem_data.mp ha
  dsimp only at hu hv hs
  let b := Function.update a i (a i+1)
  have he : b i = a i+1 := by simp [b]
  have ho (j) (hj : j ≠ i) : b j = a j := by simp [b,hj]
  have hb : ∑ j, b j = (∑ j, a j)+1 := by
    rw [← add_sum_erase _ b (mem_univ i),← add_sum_erase _ a (mem_univ i),
      sum_congr (s₁ := univ.erase i) rfl (show ∀ j ∈ univ.erase i, b j = a j from
        fun j hj => ho j (mem_erase.mp hj).1),he]
    ac_rfl
  have hd : (l+1,b) ∈ data r (n+1) t := mem_data.mpr (by dsimp; omega)
  have u := h.union
  rw [show n+1-t = n-t+1 by omega] at u
  obtain ⟨d,hm,hv'⟩ := Unequal.upper hw tm h.prev (u.sections i)
  have le := hv'.trans (best d hm)
  have step : singleMass (freq p (l+1) b) i * nval w (n+1) (l+1,b) =
      w i * nval w n (l,a) := by
    have step := single_step (m := l) hp hx a b i he ho
    rw [rate_single_scale hp hx,value_eq (n := n+1) (fun j => (hp j).1) (Nat.succ_le_succ hv),
      value_eq (n := n) (fun j => (hp j).1) hv] at step
    simp_rw [pow_succ (p _) n] at step
    rw [prod_mul_distrib] at step
    apply mul_left_cancel₀ (prod_pos (s := univ) (f := fun j => p j^(n+1))
      (fun j _ => pow_pos (hp j).1 _)).ne'
    simp_rw [pow_succ (p _) n]
    rw [prod_mul_distrib]
    unfold w oddsVec
    unfold oddsVec at step
    linarith only [step]
  have hfreq (j) : freq p (l+1) a j < 1 := by
    have bj := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact z_lt (hw j) (by omega : a j < l+1)
  have e (j) (hj : j ∈ univ.erase i) : 1-freq p (l+1) b j = 1-freq p (l+1) a j := by
    simp [freq,ho j (mem_erase.mp hj).1]
  have pos : 0 ≤ ∏ j ∈ univ.erase i, (1-freq p (l+1) a j) :=
    prod_nonneg fun j _ => sub_nonneg.mpr (hfreq j).le
  apply le_trans (b := singleMass (freq p (l+1) b) i)
  · apply le_of_mul_le_mul_right _ (h.dom.pos hw (by omega))
    rw [h.last_step hp]
    apply (mul_le_mul_of_nonneg_left le (hw i).le).trans
    rw [← step]
    apply mul_le_mul_of_nonneg_left (h.dom _ hd)
    rw [singleMass,prod_congr rfl e]
    exact mul_nonneg (z_nonneg (hw i) _ _) pos
  rw [singleMass,prod_congr rfl e]
  apply mul_le_mul_of_nonneg_right _ pos
  have bj := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have g := z_upper (hw i) (Nat.succ_pos l) (show a i < l+1 by omega)
  rw [Nat.cast_succ] at g
  unfold freq
  rw [he]
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ (by positivity : 0 < (l:ℝ)+1)).mpr g)

/-- Comparison with a best block at dimension n. The contraction avoids
a derivative estimate and the denominator l+1 can be enlarged directly. -/
theorem Obstruction.marginal (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (hx : Root p θ) {ε : ℝ} (he : 0 < ε) (hd : ε ≤ drift p)
    :
    (∑ i, alpha p G i)*((n:ℝ)+1) ≤ ((n:ℝ)+1)-t+r*H r ε := by
  obtain ⟨⟨l,a⟩,ha,best⟩ := exists_max_image (data r n t) (nval (oddsVec p) n)
    ⟨_,star_mem h.size⟩
  obtain ⟨hu,hv,hs⟩ := mem_data.mp ha
  dsimp only at hu hv hs
  have hb := (actual_upper hp hx (he.trans_le hd) t).1
  have hs' : ∑ i, alpha p G i ≤ B p θ := sum_le_sum fun i _ => h.last_le hr hp hx i
  have b0 (i) : 0 ≤ alpha p G i :=
    div_nonneg (nonneg (odds_pos (hp i)) _) (h.pos hp i).le
  have a1 (i) : alpha p G i < 1 :=
    (h.last_le hr hp hx i).trans_lt ((rate_range (hp i) ⟨hx.1,hx.2.1⟩).2.trans (sub_lt_self _ (hp i).1))
  have f1 (i) : freq p (l+1) a i < 1 := by
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact z_lt (odds_pos (hp i)) (by omega : a i < l+1)
  have bound := contraction _ _ b0 a1 f1 (hs'.trans hb.le)
    (by positivity : (0:ℝ) ≤ 1/((l:ℝ)+1)) (h.compare hp hx ha best)
  have le := sum_le_sum (s := univ) fun i _ =>
    le_max_left (alpha p G i - freq p (l+1) a i) 0
  rw [sum_sub_distrib] at le
  have u := (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (hs'.trans hb.le))).trans bound
  have p0 := sub_pos.mpr (hs'.trans_lt hb)
  have gap := (one_div_le_one_div_of_le (sub_pos.mpr hb) (sub_le_sub_left hs' 1)).trans
    (cutoff_gaps hr hp hx he hd).2.2
  have v := (le_div_iff₀' p0).mpr u
  rw [mul_one_div,div_eq_mul_one_div _ (1-∑ i, alpha p G i)] at v
  have w := v.trans (mul_le_mul_of_nonneg_left gap (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (l:ℝ)+1)] at w
  have sm := sum_freq hp (Nat.succ_pos l) a
  rw [← Nat.cast_sum,hs,Nat.cast_sub hu,Nat.cast_succ] at sm
  have ln : (l:ℝ) ≤ n := by exact_mod_cast hv
  linarith only [sm,w,mul_nonneg (sub_nonneg.mpr ln) p0.le]
end CrossMany
