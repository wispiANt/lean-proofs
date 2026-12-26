module

public import CrossBiased.Size

@[expose] public section

open Finset
namespace CrossBiased
variable {n t : ℕ} {p q : ℝ} {R T : Rows n}

theorem center_active (R : Rows n) (p : ℝ) :
    moment p R.1 (active R) - (active R).card*p*mu p R.1 =
    moment p R.1 univ - n*p*mu p R.1 := by
  let S := active R
  have h : moment p R.1 (univ \ S) = ((univ \ S).card : ℝ)*p*mu p R.1 := by
    rw [moment_sum,mul_assoc,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j hj
    have e : on j R.1 = R.1 := by
      ext x
      rw [mem_on]
      by_contra he
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,x,fun g => he g.1.symm⟩)
    rw [present_mass,e]
  rw [moment_sum] at h ⊢
  rw [moment_sum]
  have he : ((univ \ S).card : ℝ)+S.card = n := by
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ S)).trans (card_fin n)
  have hu := sum_sdiff (f := fun j => mu p (present j R.1)) (subset_univ S)
  rw [← hu,← he]
  unfold S at *
  linarith

theorem shift_moment (A : Family n) (p : ℝ) (i j : Fin n) :
    moment p (shift i j A) univ = moment p A univ := by
  rw [moment,shift_sum,moment]
  apply sum_congr rfl
  intro x _
  unfold route
  split <;> simp

theorem chain_moments (hi : Relation.ReflTransGen (Inverse t) R T) (p q : ℝ) :
    mu p R.1 = mu p T.1 ∧ mu q R.2 = mu q T.2 ∧
    moment p R.1 univ = moment p T.1 univ ∧ moment q R.2 univ = moment q T.2 univ := by
  induction hi with
  | refl => simp
  | tail _ h ih =>
    obtain ⟨u,v,_,_,huv,ha,hb,_⟩ := h
    rwa [← ha.forward huv.ne,← hb.forward huv.ne,shift_measure,shift_measure,
      shift_moment,shift_moment] at ih

theorem chain_excess (hd : Domain n t p q) (hw : Wins t p q T)
    (hi : Relation.ReflTransGen (Inverse t) R T) :
    let m := ((active R).card : ℝ)
    let D := ((active T).card : ℝ)*(1-p-q)
    (m*p+D)*mu p R.1 ≤ moment p R.1 (active R) ∧
    (m*q+D)*mu q R.2 ≤ moment q R.2 (active R) := by
  intro m D
  obtain ⟨hp,hq,hx,hy⟩ := chain_moments hi p q
  have h₁ := center_active R p
  have h₂ := center_active (R.2,R.1) q
  have h₃ := center_active T p
  have h₄ := center_active (T.2,T.1) q
  rw [active_swap] at h₂ h₄
  have ha := posterior_sum hd hw (Subset.refl (active T))
  have hb := posterior_sum hd.symm (wins_symm hw)
    (show active T ⊆ active (T.2,T.1) by rw [active_swap])
  simp only [hx,hy,hp,hq] at h₁ h₂
  dsimp only [D,m]
  rw [hp,hq]
  constructor
  · linarith only [h₁,h₃,ha]
  · linarith only [h₂,h₄,hb]

theorem support_arith {m N δ : ℝ} (hm : 4 ≤ m) (hint : m ≤ 10 ∨ 11 ≤ m) (hd : 0 < δ) (hu : δ < 1/8)
    (ha : m*δ+1 ≤ 3*m/(Real.sqrt (21*m+7)-4))
    (hb : N*δ ≤ 3*m/(Real.sqrt (21*m+7)-4))
    (hc : m ≤ 10 → N*δ < 4) : N < 1/(2*δ^2) := by
  apply (lt_div_iff₀ (by positivity)).mpr
  rcases hint with h|h
  · have hn := hc h
    nlinarith [mul_lt_mul_of_pos_right hn hd]
  let r := Real.sqrt (21*m+7)
  have hr : r^2 = 21*m+7 := Real.sq_sqrt (by linarith)
  have hpos : 0 < r-4 := by have : 0 ≤ r := Real.sqrt_nonneg _; nlinarith
  have hl : 2*r < 3*m-1 := by
    by_contra! h'
    have h₁ : 0 < m^2-10*m-3 := by nlinarith
    nlinarith
  have h₁ := (le_div_iff₀ hpos).mp ha
  have h₂ := (le_div_iff₀ hpos).mp hb
  have h₃ : δ*(r-4) < (r-4)/ (6*m) * (r-4) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by linarith)]
    nlinarith
  apply lt_of_mul_lt_mul_right _ hpos.le
  have h₄ : δ*(6*m) < r-4 := by
    apply lt_of_mul_lt_mul_right _ hpos.le
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right h₂ hd.le,h₄]

theorem support_bound (hd : Domain n t p q) (ht : 2 ≤ t) (hu : 7/8 < p+q)
    (hw : Wins t p q T) (hn : ¬ Block t T) :
    ((active T).card : ℝ) < 1/(2*(1-p-q)^2) := by
  obtain ⟨R,ha,hb,hr,hi⟩ := (shifted_reduction hd).mp hw
  have hnb : ¬ Block t R := fun h => hn (block_chain hd ht hr h hi)
  obtain ⟨r⟩ := represent_nonblock hd hr ha hb hnb
  let m := ((active R).card : ℝ)
  let δ := 1-p-q
  let D := ((active T).card : ℝ)*δ
  let E := m*δ+(components t r.S.card r.f : ℝ)*((t : ℝ)-1)
  have hδ : 0 < δ := by unfold δ; linarith [hd.2.2.2.1,hd.2.2.2.2.2]
  have hm : 4 ≤ (active R).card := by have := (core_minimum hd hr r).2; omega
  have hm' : 4 ≤ m := by unfold m; exact_mod_cast hm
  have hint : m ≤ 10 ∨ 11 ≤ m := by
    unfold m
    exact_mod_cast (show (active R).card ≤ 10 ∨ 11 ≤ (active R).card by omega)
  obtain ⟨Z,hz⟩ := r.flat
  have hp : (1 : ℝ) ≤ components t r.S.card r.f := by
    exact_mod_cast (show 1 ≤ components t r.S.card r.f from parts_pos hz)
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have he : m*δ+((t : ℝ)-1) ≤ E :=
    add_le_add le_rfl (le_mul_of_one_le_left (by linarith) hp)
  have he' : m*δ+1 ≤ E := by linarith
  have h := cutoff_all hd ht hr r _ (card_le_card (core_active hd hr r.coreA)) le_rfl
  change E ≤ 3*m/(Real.sqrt (21*m+7)-4) ∧ 7*(E-1)^2 < 3*m at h
  apply support_arith hm' hint hδ (by unfold δ; linarith) (he'.trans h.1)
  · by_cases hD : D ≤ E
    · exact hD.trans h.1
    obtain ⟨hx,hy⟩ := chain_excess hd hw hi
    have h₀ : 1 ≤ D := by nlinarith
    exact (mean_cutoff hd hr hm h₀ (he.trans (le_of_not_ge hD)) hx hy).2.2.1
  · intro hsmall
    change D < 4
    by_cases hD : D ≤ E
    · nlinarith [h.2]
    obtain ⟨hx,hy⟩ := chain_excess hd hw hi
    have h₀ : 1 ≤ D := by nlinarith
    have hh : 7*(D-1)^2 < 3*m :=
      (mean_cutoff hd hr hm h₀ (he.trans (le_of_not_ge hD)) hx hy).2.2.2
    nlinarith

theorem exception_formula (hd : Domain n t p q) (hn : ¬ BlockRange t p q) :
    (table n t p q).Finite ∧ ∃ w, IsGreatest (table n t p q) w ∧
      IsGreatest (products n t p q) w ∧
      (∀ T : Rows n, Wins t p q T ↔
        ∃ R, Seed t p q w R ∧ Relation.ReflTransGen (Inverse t) R T) ∧
      ∀ T : Rows n, Wins t p q T → ¬ Block t T →
        ((active T).card : ℝ) < 1/(2*(1-p-q)^2) := by
  unfold BlockRange at hn
  push Not at hn
  have ht : 2 ≤ t := by have := hd.1; omega
  obtain ⟨w,h₁,h₂,h₃⟩ := table_formula hd ht
  exact ⟨table_finite _ _ _ _,w,h₁,h₂,h₃,fun _ => support_bound hd ht hn.2.2.1⟩
end CrossBiased
