module
public import KSUSwitchCore
public import KSUlocalOrient
public import KSLocalClean
@[expose] public section

/-! Switching on a uniformly chosen internal pair.  The signed discrepancy
is its own test function in the switching identity.  Only incident pairs
can contribute a positive off-diagonal term to the variance. -/
namespace Pin
open Finset KS KSRandom KSDouble Filter Topology
noncomputable section
variable {n : ℕ} {p c K ε : ℝ}
local notation "Pair" => Fin n × Fin n

private def score (p : ℝ) (s : Board n) (e : Pair) :=
  (ind (e ∈ s) - p) * ind (inner (s.erase e) e)

private def discrepancy (p : ℝ) (s : Board n) := ∑ e, score p s e

private def gain (f : Board n → ℝ) (s : Board n) :=
  ∑ e, ind (e ∉ s ∧ inner s e) * (f (insert e s) - f s)

private theorem insert_bias (p : ℝ) (e : Pair) (g : Board n → ℝ) :
    avg p (fun s => ind (e ∈ s) * g s) = p * avg p (fun s => g (insert e s)) := by
  rw [← resample p {e},← avg_mul]
  apply avg_congr
  intro s
  conv_rhs => rw [← KSLocal.avg_edge p e,← avg_mul_right]
  apply avg_congr
  intro t
  by_cases h : e ∈ t
  · have m : mix {e} s t = insert e s := by
      ext i; by_cases a : i = e <;> simp [a,h]
    simp [m,h]
  · simp [h,ind]

private theorem duality (p : ℝ) (f : Board n → ℝ) :
    avg p (fun s => discrepancy p s * f s) = p * avg p (gain f) := by
  unfold gain
  simp only [discrepancy,sum_mul,avg_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  change avg p (fun s => (ind (e ∈ s) - p) * ind (inner (s.erase e) e) * f s) = _
  simp only [mul_assoc,sub_mul,avg_sub]
  rw [insert_bias,avg_mul,← mul_sub,← avg_sub]
  congr 1
  apply avg_congr
  intro s
  by_cases a : e ∈ s
  · simp [insert_eq_of_mem a]
  · simp [a,erase_insert a,mul_sub]

private def touches (e b : Pair) :=
  ind (b.1 = e.1) + ind (b.2 = e.1) + ind (b.1 = e.2) + ind (b.2 = e.2)

private theorem touch_nonneg (e b : Pair) : 0 ≤ touches e b :=
  add_nonneg (add_nonneg (add_nonneg (ind_bounds _).1 (ind_bounds _).1)
    (ind_bounds _).1) (ind_bounds _).1

private theorem touch_one {e b : Pair} (h : ¬ apart e b) : 1 ≤ touches e b := by
  simp only [apart,not_and,ne_eq,not_not] at h
  unfold touches
  have a := ind_bounds (b.1 = e.1)
  have b₁ := ind_bounds (b.2 = e.1)
  have d := ind_bounds (b.1 = e.2)
  have g := ind_bounds (b.2 = e.2)
  by_cases i : b.1 = e.1
  · linarith [ind_yes i]
  by_cases j : b.2 = e.1
  · linarith [ind_yes j]
  by_cases k : b.1 = e.2
  · linarith [ind_yes k]
  linarith [ind_yes (h (Ne.symm i) (Ne.symm j) (Ne.symm k)).symm]

private theorem score_change (hp : 0 ≤ p) (hq : p ≤ 1) {e : Pair} {s : Board n}
    (a : e ∉ s) (h : inner s e) (b : Pair) :
    score p (insert e s) b - score p s b ≤ ind (b = e) + ind (b ∈ s)*touches e b := by
  unfold score
  by_cases eq : b = e
  · subst b
    simp [a,h,erase_insert a,ind]
  rw [ind_no eq,zero_add,mem_insert,or_iff_right eq]
  by_cases z : b ∈ s
  · rw [ind_yes z,one_mul]
    by_cases d : apart e b
    · refine le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hq)))
        (touch_nonneg _ _)
      by_cases t : inner ((insert e s).erase b) b
      · rw [erase_insert_of_ne (Ne.symm eq)] at t
        have u := square (s:=s.erase b) d (fun he => a (mem_of_mem_erase he)) (notMem_erase _ _)
          (by rw [insert_erase z]; exact h) t
        rw [ind_yes u.2]
        exact (ind_bounds _).2
      · rw [ind_no t]; exact (ind_bounds _).1
    · refine le_trans ?_ (touch_one d)
      have k := mul_le_mul_of_nonneg_left
        (ind_bounds (inner ((insert e s).erase b) b)).2 (sub_nonneg.mpr hq)
      linarith [mul_nonneg (sub_nonneg.mpr hq) (ind_bounds (inner (s.erase b) b)).1]
  · have w := add_edge h
    have y : b ∉ insert e s := by simp [z,eq]
    rw [ind_no z,zero_mul,erase_eq_of_notMem y,erase_eq_of_notMem z]
    simp [inner,w]

private theorem inds {V : Type} [Fintype V] (e : V) : (∑ x, ind (x = e)) = 1 := by
  rw [sum_eq_single_of_mem e (mem_univ _),ind_yes rfl]
  exact fun x _ ne => ind_no ne

private theorem sum_touch (e : Pair) : (∑ b : Pair, touches e b) = 4*(n:ℝ) := by
  simp [touches,Fintype.sum_prod_type,sum_add_distrib,inds,← mul_sum]
  ring

private theorem gain_le (hp : 0 ≤ p) (hq : p ≤ 1) :
    avg p (gain (n:=n) (discrepancy p)) ≤ n^2 * (1 + 4*(n:ℝ)*p) := by
  unfold gain
  rw [avg_sum]
  have bound (e : Pair) :
      avg p (fun s => ind (e ∉ s ∧ inner s e) *
        (discrepancy p (insert e s) - discrepancy p s)) ≤ 1 + 4*(n:ℝ)*p := by
    refine le_trans (avg_mono hp hq (g:=fun s =>
      ∑ b, (ind (b = e) + ind (b ∈ s)*touches e b)) ?_) ?_
    · intro s
      by_cases t : e ∉ s ∧ inner s e
      · rw [ind_yes t,one_mul,discrepancy,discrepancy,← sum_sub_distrib]
        exact sum_le_sum fun b _ => score_change hp hq t.1 t.2 b
      · rw [ind_no t,zero_mul]
        exact sum_nonneg fun b _ => add_nonneg (ind_bounds _).1
          (mul_nonneg (ind_bounds _).1 (touch_nonneg _ _))
    · simp only [avg_sum,avg_add,avg_const,avg_mul_right,KSLocal.avg_edge,sum_add_distrib,
        ← mul_sum,sum_touch]
      simp [inds,mul_comm]
  refine le_trans (sum_le_sum (s:=univ) fun e _ => bound e) ?_
  simp [sq,mul_add]

private theorem order_le (f : Board n → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ K) (s : Board n) :
    (∑ i ∈ W s, ∑ j ∈ W s, (f (insert (U.key i j) s) - f s)) ≤
    2 * gain f s + (n:ℝ)*K := by
  let g := fun i j : Fin n => if i = j then (0:ℝ) else f (insert (U.key i j) s) - f s
  calc
    _ ≤ ∑ i ∈ W s, ∑ j ∈ W s, (g i j + ind (j = i) * K) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases t : i = j
      · subst j; simp [g,ind]; linarith [(hf s).1,(hf (insert (U.key i i) s)).2]
      · simp [g,t,ind,Ne.symm t]
    _ = 2 * gain f s + ((W s).card:ℝ)*K := by
      simp only [sum_add_distrib,← sum_mul]
      rw [ULocal.ordered_sum _ g (by intro i; simp [g])]
      congr 1
      · unfold gain
        rw [← sum_subset (subset_univ ((W s ×ˢ W s).filter (fun e => e.1 < e.2))),mul_sum]
        · apply sum_congr rfl
          rintro ⟨x,y⟩ he
          obtain ⟨h,l⟩ := mem_filter.mp he
          change x < y at l
          have h' : inner s (x,y) := ⟨l,mem_product.mp h⟩
          have k : U.key x y = (x,y) := by rw [U.key,min_eq_left l.le,max_eq_right l.le]
          dsimp [g]
          rw [U.key_comm y x,k,ite_eq_right l.ne,ite_eq_right l.ne']
          by_cases m : (x,y) ∈ s
          · simp [m,insert_eq_of_mem m]
          · rw [ind_yes ⟨m,h'⟩]; ring
        · intro e _ out
          rw [ind_no (by exact fun h => out (mem_filter.mpr ⟨mem_product.mpr h.2.2,h.2.1⟩)),zero_mul]
      · have t (i) (hi : i ∈ W s) : (∑ j ∈ W s, ind (j = i)) = 1 := by
          rw [sum_eq_single_of_mem i hi,ind_yes rfl]
          exact fun _ _ ne => ind_no ne
        rw [sum_congr rfl t]; simp
    _ ≤ _ := by
      gcongr
      · exact (hf s).1.trans (hf s).2
      · simpa using (card_le_univ (W s))

private theorem gain_small (hp : 0 < p) (hq : p ≤ 1) (he : 0 < ε)
    (h : (1 + 4*(n:ℝ)*p)*K^2 ≤ (ε/4)^2 * (p*n^2))
    (f : Board n → ℝ) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ K) :
    avg p (gain f) ≤ ε/4*n^2 := by
  apply le_of_mul_le_mul_left _ hp
  rw [← duality]
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans (avg_sq hp.le hq _) ?_
  calc
    _ ≤ avg p (fun s : Board n => discrepancy p s * discrepancy p s * K^2) := by
      apply avg_mono hp.le hq
      intro s
      rw [mul_pow,← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf s).1 (hf s).2 _) (sq_nonneg _)
    _ ≤ (p*(n^2*(1 + 4*(n:ℝ)*p)))*K^2 := by
      rw [avg_mul_right,duality]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (gain_le hp.le hq) hp.le) (sq_nonneg _)
    _ = p*n^2*((1 + 4*(n:ℝ)*p)*K^2) := by ring
    _ ≤ p*n^2*((ε/4)^2*(p*n^2)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem switch (hc : 0 < c) (_hk : 0 < K) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Board n → ℝ, (∀ s, 0 ≤ f s ∧ f s ≤ K) →
      avg (c/n) (fun s => ∑ i ∈ live (core (U.net s)), ∑ j ∈ live (core (U.net s)),
        (f (insert (U.key i j) s) - f s)) ≤ ε*n^2 := by
  have ev (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ev c,ev (K/(ε/2)),ev ((1+4*c)*K^2/((ε/4)^2*c))] with n h k m
  have hn := hc.trans_le h
  have hp := div_pos hc hn
  have hq := (div_le_one hn).mpr h
  intro f hf
  have g := gain_small hp hq he (n:=n) (K:=K) (by
    rw [mul_assoc, mul_div_cancel₀ _ hn.ne',sq (n:ℝ),← mul_assoc (c / (n:ℝ)),
      div_mul_cancel₀ _ hn.ne']
    linarith [(div_le_iff₀ (by positivity)).mp m]) f hf
  refine le_trans (avg_mono hp.le hq (order_le f hf)) ?_
  rw [avg_add,avg_mul,avg_const]
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp k) hn.le]

end
end Pin
