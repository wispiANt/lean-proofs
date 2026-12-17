module
public import Spectrum.Interface

@[expose] public section
namespace Spectrum
open CyclicProbability
namespace Local
set_option maxHeartbeats 1000000

def Good {A : Type} [Group A] [Fintype A] (d K : ℕ) (t : A) : Prop :=
    Fractions d (weight d K t) ∧
      ∃ a : A, (Fintype.card A : ℚ) * weight d K t ≤
        (orderOf (t * a ^ K) : ℚ) * factor d

theorem fracMul {m n : ℕ} {x y : ℚ} (hx : Fractions m x) (hy : Fractions n y) :
    Fractions (m*n) (x*y) := by
  obtain ⟨l,hl,rfl⟩ := hx
  obtain ⟨r,hr,rfl⟩ := hy
  refine ⟨l.flatMap fun a => r.map (a * ·), ?_, ?_⟩
  · apply le_trans _ (Nat.mul_le_mul hl hr)
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, one_mul]
      omega
  · clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map,
        List.map_cons, List.sum_cons, add_mul]
      rw [← List.sum_map_mul_left]
      simp [Function.comp_def, mul_inv_rev, mul_comm, List.sum_map_mul_left]

theorem invRatio {b n : ℕ} (hb : 0 < b) (h : b ∣ n) :
    1 / ((n / b : ℕ) : ℚ) = (b:ℚ) / n := by
  rw [Nat.cast_div h (by positivity), one_div, inv_div]

theorem sumSurj {A H : Type} [Group A] [Group H] [Fintype A] [Fintype H]
    (f : A →* H) (hf : Function.Surjective f) (g : H → ℚ) :
    ∑ a, g (f a) = (Fintype.card A : ℚ) / Fintype.card H * ∑ b, g b := by
  classical
  have aux (u : H → ℚ) : ∑ a, u (f a) = (Nat.card f.ker : ℚ) * ∑ b, u b := by
    rw [← Fintype.sum_fiberwise f (fun a => u (f a)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc : Nat.card {a // f a = b} = Nat.card f.ker :=
      Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective hf b)
    rw [Nat.card_eq_fintype_card] at hc
    have eq (a : {a // f a = b}) : f a.val = b := a.property
    simp only [eq, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  have he := aux (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at he
  have := Fintype.card_pos (α := H)
  rw [aux, he, mul_div_cancel_right₀ _ (by positivity)]

theorem shift {p h : ℕ} (hp : p.Prime) (hh : 0 < h) (u : ℕ) :
    (dedekindPsi (p^h * p^u) : ℚ) = (p:ℚ)^h *
      ((dedekindPsi (p^u) : ℚ) + if u = 0 then 1 / (p:ℚ) else 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  cases u with
  | zero =>
    rw [pow_zero, mul_one, dedekindPsi_prime_pow hp (by omega)]
    simp [pow_succ]
    field_simp
  | succ i =>
    rw [← pow_add, dedekindPsi_prime_pow hp (by omega), dedekindPsi_prime_pow hp (by omega)]
    simp [pow_add]
    ring

theorem splitPower {A : Type} [Group A] (t y : A) (d e K : ℕ)
    (hc : e.Coprime (orderOf (t^d))) (hy : y^K = t^(d*e)) :
    ∃ z : A, z^K = t^d := by
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
  exact ⟨y^m, by rw [← pow_mul, Nat.mul_comm, pow_mul, hy, pow_mul, hm]⟩

theorem shiftedSum {H : Type} [Group H] [Fintype H] [IsCyclic H]
    {p h n : ℕ} (hp : p.Prime) (hc : Fintype.card H ∣ p^n) :
    (∑ b : H, (dedekindPsi (p^h * orderOf b) : ℚ)) =
      ((p^h : ℕ) : ℚ) * ((Fintype.card H : ℚ)^2 + if h = 0 then 0 else 1 / (p:ℚ)) := by
  classical
  have he := card_sq_mul_cyclicProb_eq_sum_dedekindPsi H
  rw [(cyclicProb_eq_one_iff H).mpr inferInstance, mul_one] at he
  by_cases hh : h = 0
  · simpa [hh] using he.symm
  rw [ite_eq_right hh, he]
  have hi : (1:ℚ) / p = ∑ b : H, if b = 1 then 1 / (p:ℚ) else 0 := by simp
  rw [hi, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow hp).mp (dvd_trans (orderOf_dvd_card (x := b)) hc)
  have hb : b = 1 ↔ u = 0 := by rw [← orderOf_eq_one_iff, hu, ← pow_zero p, (pow_right_strictMono₀ hp.one_lt).injective.eq_iff]
  rw [hu, shift hp (Nat.pos_of_ne_zero hh), Nat.cast_pow, if_congr hb rfl rfl]

variable {A : Type} [Group A] [Fintype A] [IsCyclic A]

theorem inside {p h n K : ℕ} (hp : p.Prime) (hc : Fintype.card A ∣ p^n)
    (t : A) (H : Subgroup A) [Fintype H] (ht : t ∈ H)
    (f : A →* H) (hf : Function.Surjective f) (hf' : ∀ a, (f a : A) = a^K) :
    Good (p^h) K t := by
  classical
  have hd : Fintype.card H ∣ Fintype.card A := by
    simpa only [Nat.card_eq_fintype_card] using H.card_subgroup_dvd_card
  have hb := Fintype.card_pos (α := H)
  have ha := Fintype.card_pos (α := A)
  have hp' := hp.pos
  let u : H := ⟨t,ht⟩
  let g (b : H) : ℚ := dedekindPsi (p^h * orderOf b)
  have ho (a : A) : orderOf (t * a^K) = orderOf (u * f a) := by
    rw [← Subgroup.orderOf_coe, Subgroup.coe_mul, hf']
  have hw : weight (p^h) K t = (Fintype.card H : ℚ) / Fintype.card A +
      (if h = 0 then 0 else 1 / (p:ℚ)) / (Fintype.card H * (Fintype.card A : ℚ)) := by
    unfold weight
    simp_rw [ho]
    have hg : ∑ b, g (u*b) = ∑ b, g b := Equiv.sum_comp (Equiv.mulLeft u) g
    rw [sumSurj f hf (fun b => g (u*b)), hg]
    unfold g
    rw [shiftedSum (h := h) hp (hd.trans hc)]
    field_simp
  obtain ⟨b,hb'⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  obtain ⟨a,ha'⟩ := hf (u⁻¹ * b)
  have ho' : orderOf (t * a^K) = Fintype.card H := by
    rw [ho, ha', mul_inv_cancel_left, hb', Nat.card_eq_fintype_card]
  unfold Good
  rw [hw]
  by_cases hh : h = 0
  · simp only [hh, pow_zero, ↓reduceIte, zero_div, add_zero]
    refine ⟨⟨[Fintype.card A / Fintype.card H], le_rfl, by simpa using invRatio hb hd⟩, a, ?_⟩
    rw [ho']
    simp [factor, mul_div_cancel₀ _ (show (Fintype.card A : ℚ) ≠ 0 by positivity)]
  rw [ite_eq_right hh]
  refine ⟨⟨[Fintype.card A / Fintype.card H, p * Fintype.card H * Fintype.card A], ?_, ?_⟩, a, ?_⟩
  · exact (show 2 ≤ p from hp.two_le).trans (le_self_pow₀ hp.one_lt.le hh)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      invRatio hb hd, Nat.cast_mul]
    ring
  · rw [ho', factor, Nat.primeFactors_prime_pow hh hp, Finset.prod_singleton]
    have hb1 : (1:ℚ) ≤ Fintype.card H := by exact_mod_cast hb
    field_simp
    nlinarith

theorem outside {p h n K : ℕ} (hp : p.Prime) (hc : Fintype.card A ∣ p^n)
    (t : A) (H : Subgroup A) (ht : t ∉ H) (hf : ∀ a : A, a^K ∈ H)
    (hh : h ≠ 0) : Good (p^h) K t := by
  classical
  have ha := Fintype.card_pos (α := A)
  have hp' := hp.pos
  have hd : orderOf t ∣ Fintype.card A := orderOf_dvd_card
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (hd.trans hc)
  have ho (a : A) : orderOf (t * a^K) = orderOf t := by
    let _ := IsCyclic.commGroup (α := A)
    apply (Commute.all t (a^K)).orderOf_mul_eq_left_of_forall_prime_mul_dvd (isOfFinOrder_of_finite _)
    intro q hq hq'
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp
      ((orderOf_dvd_card (x := a^K)).trans hc)
    rw [hj] at hq'
    have eq := ((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq')).resolve_left hq.ne_one
    have hlt : j < i := by
      by_contra! hij
      apply ht
      have hle : Subgroup.zpowers t ≤ Subgroup.zpowers (a^K) := by
        rw [IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers, Nat.card_zpowers, hi, hj]
        exact pow_dvd_pow p hij
      exact (Subgroup.zpowers_le.mpr (hf a)) (hle (Subgroup.mem_zpowers t))
    rw [eq, hj, hi, ← pow_succ']
    exact pow_dvd_pow p hlt
  have he : (dedekindPsi (p^h * orderOf t) : ℚ) =
      ((p^h : ℕ) : ℚ) * orderOf t * (1 + 1 / (p:ℚ)) := by
    rw [hi, ← pow_add, dedekindPsi_prime_pow hp (by omega)]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh
    rw [Nat.succ_add, Nat.succ_sub_one, pow_add, pow_succ]
    push_cast
    field_simp
  have hw : weight (p^h) K t = (orderOf t : ℚ) / Fintype.card A +
      1 / (p:ℚ) * ((orderOf t : ℚ) / Fintype.card A) := by
    unfold weight
    simp_rw [ho, he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  unfold Good
  rw [hw]
  refine ⟨⟨[Fintype.card A / orderOf t, p * (Fintype.card A / orderOf t)], ?_, ?_⟩, 1, ?_⟩
  · exact hp.two_le.trans (le_self_pow₀ hp.one_lt.le hh)
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_mul,
      Nat.cast_div hd (show (orderOf t : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr (orderOf_pos t).ne'), one_div, inv_div, mul_inv_rev]
    ring
  · rw [ho, factor, Nat.primeFactors_prime_pow hh hp, Finset.prod_singleton]
    apply le_of_eq
    field_simp

def GoalAt (m : ℕ) : Prop :=
  ∀ {G : Type} [Group G] [Fintype G] [IsCyclic G] (d K : ℕ) (t : G),
    Fintype.card G * d = m → 0 < d → (∃ y : G, y ^ K = t ^ d) → Good d K t

theorem primeCase (p n : ℕ) (hp : p.Prime) : GoalAt (p^n) := by
  classical
  intro A _ _ _ d K t he _ hy
  have hc : Fintype.card A ∣ p^n := ⟨d,he.symm⟩
  obtain ⟨h,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show d ∣ p^n by rw [← he]; exact dvd_mul_left _ _)
  let _ := IsCyclic.commGroup (α := A)
  let f : A →* A := powMonoidHom K
  by_cases ht : t ∈ f.range
  · exact inside hp hc t f.range ht f.rangeRestrict f.rangeRestrict_surjective (fun _ => rfl)
  apply outside hp hc t f.range ht (fun a => ⟨a,rfl⟩)
  intro h0
  obtain ⟨y,hy⟩ := hy
  exact ht ⟨y,by change y^K = t; simpa [h0] using hy⟩

variable {B : Type} [Group B] [Fintype B]

omit [IsCyclic A] in
theorem transport (e : A ≃* B) (d K : ℕ) (t : A)
    (h : Good d K (e t)) : Good d K t := by
  have hc := Fintype.card_congr e.toEquiv
  have hw : weight d K t = weight d K (e t) := by
    unfold weight
    rw [hc]
    congr 1
    apply Fintype.sum_equiv e.toEquiv
    intro a
    change (dedekindPsi (d * orderOf (t * a^K)) : ℚ) = dedekindPsi (d * orderOf (e t * (e a)^K))
    simp only [← map_pow, ← map_mul, MulEquiv.orderOf_eq]
  unfold Good
  rw [hw,hc]
  obtain ⟨hf,b,hb⟩ := h
  obtain ⟨a,rfl⟩ := e.surjective b
  exact ⟨hf,a, by simpa only [← map_pow, ← map_mul, MulEquiv.orderOf_eq] using hb⟩

omit [IsCyclic A] in
theorem goodProd {d e K : ℕ} {t : A} {s : B}
    (hd : 0 < d) (he : 0 < e)
    (hc : (Fintype.card A * d).Coprime (Fintype.card B * e))
    (ha : Good d K t) (hb : Good e K s) : Good (d*e) K (t,s) := by
  have ho (a : A) (b : B) : orderOf ((t,s) * (a,b)^K) =
      orderOf (t * a^K) * orderOf (s * b^K) := by
    have hcop : (orderOf (t * a^K)).Coprime (orderOf (s * b^K)) :=
      Nat.Coprime.of_dvd (dvd_mul_of_dvd_left orderOf_dvd_card _)
        (dvd_mul_of_dvd_left orderOf_dvd_card _) hc
    change orderOf (t * a^K, s * b^K) = _
    rw [Prod.orderOf_mk, hcop.lcm_eq_mul]
  have hw : weight (d*e) K (t,s) = weight d K t * weight e K s := by
    unfold weight
    rw [Fintype.sum_prod_type, div_mul_div_comm, Finset.sum_mul_sum, Fintype.card_prod]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hcop : (d * orderOf (t * a^K)).Coprime (e * orderOf (s * b^K)) := by
        rw [mul_comm d, mul_comm e]
        exact Nat.Coprime.of_dvd (Nat.mul_dvd_mul_right orderOf_dvd_card d)
          (Nat.mul_dvd_mul_right orderOf_dvd_card e) hc
      rw [ho, mul_mul_mul_comm d, dedekindPsi_mul hcop, Nat.cast_mul]
    · push_cast
      ring
  have hp : d.Coprime e := Nat.Coprime.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _) hc
  have hf : factor (d*e) = factor d * factor e := by
    rw [factor, Nat.primeFactors_mul hd.ne' he.ne', Finset.prod_union hp.disjoint_primeFactors]
    rfl
  obtain ⟨fa,a,ha⟩ := ha
  obtain ⟨fb,b,hb⟩ := hb
  unfold Good
  rw [hw]
  refine ⟨fracMul fa fb, (a,b), ?_⟩
  rw [ho,hf,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,
    mul_mul_mul_comm (orderOf (t * a^K) : ℚ)]
  apply mul_le_mul ha hb
  · exact mul_nonneg (by positivity) (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

omit [IsCyclic A] in
theorem splitVia {X Y : Type} [Group X] [Group Y] [Fintype X] [Fintype Y]
    [IsCyclic X] [IsCyclic Y] {n m d e K : ℕ}
    (hx : Fintype.card X = n) (hy' : Fintype.card Y = m)
    (hd : 0 < d) (he' : 0 < e) (hc : (n*d).Coprime (m*e))
    (iu : GoalAt (n*d)) (iv : GoalAt (m*e))
    (f : A ≃* X × Y) (t : A) (hy : ∃ z : A, z^K = t^(d*e)) :
    Good (d*e) K t := by
  apply transport f
  obtain ⟨z,hz⟩ := hy
  have hz' : (f z)^K = (f t)^(d*e) := by rw [← map_pow,hz,map_pow]
  apply goodProd (t := (f t).1) (s := (f t).2) hd he' (by rw [hx,hy']; exact hc)
  · apply iu d K (f t).1 (by rw [hx]) hd
    refine splitPower (f t).1 (f z).1 d e K ?_ (congrArg Prod.fst hz')
    exact Nat.Coprime.of_dvd (dvd_mul_left _ _)
      (dvd_mul_of_dvd_left (hx ▸ orderOf_dvd_card) _) hc.symm
  · apply iv e K (f t).2 (by rw [hy']) he'
    rw [mul_comm d] at hz'
    refine splitPower (f t).2 (f z).2 e d K ?_ (congrArg Prod.snd hz')
    exact Nat.Coprime.of_dvd (dvd_mul_left _ _)
      (dvd_mul_of_dvd_left (hy' ▸ orderOf_dvd_card) _) hc

theorem splitCase (u v : ℕ) (hu : 1 < u) (hv : 1 < v)
    (hc : u.Coprime v) (iu : GoalAt u) (iv : GoalAt v) : GoalAt (u*v) := by
  intro G _ _ _ D K t he hD hy
  obtain ⟨n,m,⟨d,rfl⟩,⟨e,rfl⟩,hcard⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show Fintype.card G ∣ u*v from ⟨D,he.symm⟩)
  have hn : NeZero n := ⟨by intro hn; simp [hn] at hu⟩
  have hm : NeZero m := ⟨by intro hm; simp [hm] at hv⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hu)
  have he' : 0 < e := Nat.pos_of_ne_zero (by intro h; simp [h] at hv)
  have eq : D = d*e := by
    apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := G))
    rw [he,hcard,mul_mul_mul_comm n]
  subst D
  let X := Multiplicative (ZMod n)
  let Y := Multiplicative (ZMod m)
  have hx : Fintype.card X = n := by simp [X,ZMod.card]
  have hy' : Fintype.card Y = m := by simp [Y,ZMod.card]
  have hxy : IsCyclic (X × Y) := by
    apply Group.isCyclic_prod_iff.mpr
    refine ⟨inferInstance,inferInstance,?_⟩
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hx,hy']
    exact Nat.Coprime.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _) hc
  let f : G ≃* X × Y := mulEquivOfCyclicCardEq (by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_prod,hx,hy',hcard])
  exact splitVia hx hy' hd he' hc iu iv f t hy

end Local

theorem localBound : LocalBound := by
  have h : ∀ m, Local.GoalAt m := Nat.recOnPrimeCoprime (motive := Local.GoalAt)
    (by
      intro G _ _ _ d K t he hd _
      exact ((Nat.mul_pos Fintype.card_pos hd).ne' he).elim)
    Local.primeCase Local.splitCase
  intro A _ _ _ d K t hd hy
  exact h _ d K t rfl hd hy

end Spectrum
