module

public import CrossBiased.Eval

@[expose] public section
open Finset
namespace CrossBiased
open Poly
variable {n t k : ℕ} {p q : ℝ} {A B : Family n} {R : Rows n}

theorem six_mass (p : ℝ) (S : Point n) (h : S.card = 6) :
    mu p (cutoffRow S 4) = six p := by
  simpa [mu,h,six,Poly.expect,ite_mul] using cutoff_sum p S 4 (fun _ => 1)

theorem six_lower (hw : Wins 2 p q R) (hn : 6 ≤ n) :
    six p * six q ≤ score p q R := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (s := (univ : Point n))
    (show 6 ≤ (univ : Point n).card by simpa)
  have h : Block 2 (cutoffRow S 4,cutoffRow S 4) :=
    ⟨S,2,2,hs,by rw [cutoff_eq (by omega),hs]⟩
  have hle := hw.2.2 (show score p q (cutoffRow S 4,cutoffRow S 4) ∈ products n 2 p q from
    ⟨_,block_cross h,rfl⟩)
  simpa only [score,six_mass _ _ hs] using hle

theorem excess_bound (hp : 0 < p) (hp' : p < 1/2) (U : Point n) (hU : U.card = 2*k)
    (A : Family n) (r : ℕ) :
    moment p A U - r*mu p A ≤ excess k r p := by
  apply (cutoff_opt hp hp' A U r).trans
  apply le_of_eq
  rw [moment,mu,mul_sum,← sum_sub_distrib]
  have h := cutoff_sum p U r (fun i => (i : ℝ)-r)
  rw [hU] at h
  refine Eq.trans (sum_congr rfl (fun i _ => (sub_mul _ _ _).symm)) (h.trans ?_)
  apply sum_congr rfl
  intro i _
  split
  · rename_i he
    rw [Nat.cast_sub he]
  · rename_i he
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge he)]

theorem even_bounds (hd : Domain n 2 p q) (hw : Wins 2 p q R)
    (r : Representation 2 R) (hk : k = (active R).card / 2) :
    (1+k*(1-2*q))*mu p R.1 ≤ excess k k p ∧
    (1+k*(1-2*p))*mu q R.2 ≤ excess k k q ∧
    k*(1-2*p)*mu q R.2 ≤ excess k (k+1) q := by
  have hs := r.support
  have ht := r.two_tail
  obtain ⟨U,hU,hV,he⟩ := exists_subsuperset_card_eq (core_active hd hw r.coreA)
    (show r.S.card ≤ 2*k by omega) (show 2*k ≤ (active R).card by omega)
  obtain ⟨hx,hy⟩ := means hd hw r U hU hV
  obtain ⟨Z,hz⟩ := r.flat
  have hρ : (1 : ℝ) ≤ components 2 r.S.card r.f := by
    exact_mod_cast (show 1 ≤ components 2 r.S.card r.f from parts_pos hz)
  obtain ⟨_,_,hp,hp',hq,hq'⟩ := hd
  have h₁ := mul_le_mul_of_nonneg_right hρ (mu_nonneg hp hp' R.1)
  have h₂ := mul_le_mul_of_nonneg_right hρ (mu_nonneg hq hq' R.2)
  rw [he] at hx hy
  push_cast at hx hy
  refine ⟨le_trans ?_ (excess_bound hp hp' U he R.1 k),
    le_trans ?_ (excess_bound hq hq' U he R.2 k),le_trans ?_ (excess_bound hq hq' U he R.2 (k+1))⟩
  · linarith only [hx,h₁]
  · linarith only [hy,h₂]
  · push_cast
    linarith only [hy,h₂]

theorem strip_dimension (hd : Domain n t p q) (ht : 2 ≤ t)
    (hw : Wins t p q R) (r : Representation t R) (hδ : 1/10 ≤ 1-p-q) :
    t = 2 ∧ (active R).card ≤ 42 := by
  have h₁ := (size_bounds hd ht hw r).1
  have hp : 0 < 1-p-q := by linarith
  rw [lt_div_iff₀ (by positivity)] at h₁
  let m := ((active R).card : ℝ)
  have hm : 9 ≤ m ∨ t = 2 := by
    by_cases e : t = 2
    · exact .inr e
    left
    unfold m
    exact_mod_cast (show 9 ≤ (active R).card by have := (core_minimum hd hw r).2; omega)
  have hm₀ : 0 ≤ m := by unfold m; positivity
  have hm' : m < 43 := by
    change m * _ < _ at h₁
    nlinarith [mul_le_mul_of_nonneg_left (show (1/10 : ℝ)^2 ≤ (1-p-q)^2 by nlinarith) hm₀]
  refine ⟨?_,by exact_mod_cast (show (active R).card ≤ 42 by
    have : (active R).card < 43 := by unfold m at hm'; exact_mod_cast hm'
    omega)⟩
  by_contra hn
  have ht' : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
  have hm9 := hm.resolve_right hn
  let D := m*(1-p-q)+((t : ℝ)-1)
  have hD : m/10+2 ≤ D := by unfold D; nlinarith
  obtain ⟨Z,hz⟩ := r.flat
  have hρ : (1 : ℝ) ≤ components t r.S.card r.f := by
    exact_mod_cast (show 1 ≤ components t r.S.card r.f from parts_pos hz)
  obtain ⟨hx,hy⟩ := means hd hw r (active R) (core_active hd hw r.coreA) Subset.rfl
  have hp₁ := mu_nonneg hd.2.2.1 hd.2.2.2.1 R.1
  have hp₂ := mu_nonneg hd.2.2.2.2.1 hd.2.2.2.2.2 R.2
  have h : quadratic m D := by
    apply comparison hd hw (show 2 < D by linarith) (S := active R) le_rfl
    · unfold D m
      linarith only [hx,mul_le_mul_of_nonneg_right hρ (mul_nonneg
        (show 0 ≤ (t : ℝ)-1 by linarith) hp₁)]
    · unfold D m
      linarith only [hy,mul_le_mul_of_nonneg_right hρ (mul_nonneg
        (show 0 ≤ (t : ℝ)-1 by linarith) hp₂)]
  unfold quadratic at h
  have h₂ := mul_nonneg (sub_nonneg.mpr hD)
    (show 0 ≤ (7*m-3)*(D+(m/10+2))-8*m by nlinarith)
  linarith only [h,h₂,mul_nonneg hm₀ (sq_nonneg (m-103/14)),hm9]

theorem positive_product {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x < u) (g : y < v) : x*y < u*v :=
  (mul_lt_mul_of_pos_right h hy).trans (mul_lt_mul_of_pos_left g (hx.trans h))

theorem strip_small (hd : Domain n 2 p q) (hw : Wins 2 p q R)
    (r : Representation 2 R) (h : p ≤ 2/5) : False := by
  have hm := (strip_dimension hd le_rfl hw r (by linarith [hd.2.2.2.2.2])).2
  have hl := (core_minimum hd hw r).2
  have hn : 6 ≤ n := hl.trans (card_finset_fin_le _)
  let k := (active R).card/2
  have hk : 3 ≤ k := by unfold k; omega
  have hk' : k ≤ 21 := by unfold k; omega
  have hx := (even_bounds hd hw r (k := k) rfl).1
  have hy := (even_bounds hd hw r (k := k) rfl).2.2
  have hm' := wins_pos hd hw
  obtain ⟨_,_,hp,hp',hq,hq'⟩ := hd
  have hA : 0 < mu p R.1 := pos_of_mul_pos_left hm' (mu_nonneg hq hq' R.2)
  have hB : 0 < mu q R.2 := pos_of_mul_pos_right hm' (mu_nonneg hp hp' R.1)
  have hP : 0 < 1-2*p := by linarith
  have hQ : 0 < 1-2*q := by linarith
  have hK : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx' : 3*mu p R.1 < 20*(1-2*p)*six p := by
    apply lt_of_le_of_lt _ (rectangle_p hk hk' hp h)
    linarith only [hx,mul_pos (mul_pos hK hQ) hA]
  have hy' := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 20))
    (rectangle_q hk hk' hq hq')
  have hlt := positive_product (by positivity) (by positivity) hx' hy'
  have hle : six p*six q ≤ mu p R.1 * mu q R.2 := six_lower hw hn
  linarith only [hlt,mul_le_mul_of_nonneg_left hle (mul_pos hK hP).le]

theorem middle_one {z w X : ℝ} (hz : 2/5 < z) (hz' : z ≤ 19/40)
    (hw : w < 1/2) (_hx : 0 < X) (hk : 3 ≤ k) (hk' : k ≤ 15)
    (he : (1+k*(1-2*w))*X ≤ excess k k z) :
    0 < 32-tilt k z ∧ 0 < 1+k*(1-2*w) ∧
    (32-tilt k z)*((1+k*(1-2*w))*X) < (32+tilt k z)*(1+k*(1-2*z))*six z := by
  have hs : (slope k : ℝ) ≤ 12 := by exact_mod_cast slope_le k
  have ha : 0 < 32-tilt k z := by
    unfold tilt
    nlinarith [Nat.cast_nonneg (α := ℝ) (slope k)]
  have hb : 0 < 1-2*w := by linarith
  exact ⟨ha,by positivity,lt_of_le_of_lt (mul_le_mul_of_nonneg_left he ha.le)
    (middle_bound hk hk' hz hz')⟩

theorem strip_middle (hd : Domain n 2 p q) (hw : Wins 2 p q R)
    (r : Representation 2 R) (h : p+q ≤ 7/8) (h₁ : 2/5 < p) (h₂ : 2/5 < q) : False := by
  have hl := (core_minimum hd hw r).2
  have hn : 6 ≤ n := hl.trans (card_finset_fin_le _)
  have hs := (size_bounds hd le_rfl hw r).1
  have hδ : 1/8 ≤ 1-p-q := by linarith
  have hdpos : 0 < 1-p-q := by linarith
  rw [lt_div_iff₀ (by positivity)] at hs
  have hm : (active R).card < 32 := by
    have hm' := mul_le_mul_of_nonneg_left (show (1/8 : ℝ)^2 ≤ (1-p-q)^2 by nlinarith)
      (Nat.cast_nonneg (α := ℝ) (active R).card)
    exact_mod_cast (show ((active R).card : ℝ) < 32 by linarith)
  let k := (active R).card/2
  have hk : 3 ≤ k := by unfold k; omega
  have hk' : k ≤ 15 := by unfold k; omega
  obtain ⟨hx,hy,_⟩ := even_bounds hd hw r (k := k) rfl
  have hm' := wins_pos hd hw
  obtain ⟨_,_,hp,hp',hq,hq'⟩ := hd
  have hA : 0 < mu p R.1 := pos_of_mul_pos_left hm' (mu_nonneg hq hq' R.2)
  have hB : 0 < mu q R.2 := pos_of_mul_pos_right hm' (mu_nonneg hp hp' R.1)
  obtain ⟨a,b,c⟩ := middle_one h₁ (by linarith) hq' hA hk hk' hx
  obtain ⟨d,e,f⟩ := middle_one h₂ (by linarith) hp' hB hk hk' hy
  have hlt := positive_product (by positivity) (by positivity) c f
  have hle : six p*six q ≤ mu p R.1 * mu q R.2 := six_lower hw hn
  have ht : tilt k p + tilt k q ≤ 0 := by
    unfold tilt
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (slope k))]
  have htilt : (32+tilt k p)*(32+tilt k q) ≤ (32-tilt k p)*(32-tilt k q) := by
    linarith only [ht]
  have hnon : 0 ≤ six p*six q := by
    rw [← six_mass p (univ : Point 6) (card_fin 6),← six_mass q (univ : Point 6) (card_fin 6)]
    exact mul_nonneg (mu_nonneg hp hp' _) (mu_nonneg hq hq' _)
  have huv := mul_le_mul htilt hle hnon (mul_pos a d).le
  linarith only [hlt,mul_le_mul_of_nonneg_left huv (mul_pos b e).le]
end CrossBiased
