module
public import CrossMany.Deficit
public import CrossMany.Trade
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}

theorem growth {q ρ : ℝ} (hq : 0 < q ∧ q < 1) (hu : 0 < ρ ∧ ρ < 1)
    {m : ℕ} (hm : 0 < m) (j L : ℕ) (h : (j:ℝ)+L ≤ m*((1-q)-(1-ρ))) :
    S (odds q) m j ≤ ρ^L*S (odds q) m (j+L) := by
  have b : (1-q)-(1-ρ) ≤ rate q ρ := by
    have u := mul_pos (sub_pos.mpr hq.2) hu.1
    have v := mul_pos (sub_pos.mpr hq.2) (sub_pos.mpr hu.2)
    apply le_trans (b := (1-q)*ρ) (by nlinarith [mul_pos hq.1 (sub_pos.mpr hu.2)])
    exact (le_div_iff₀ (add_pos hq.1 u)).mpr (mul_le_of_le_one_right u.le (by linarith))
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.cast_succ] at h
    have z : z (odds q) m (j+L+1) ≤ rate q ρ := by
      have v := z_bound (odds_pos hq) hm (j+L+1)
      push_cast at v
      apply le_of_mul_le_mul_right _ (by exact_mod_cast hm : (0:ℝ) < m)
      linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m)]
    rw [pow_succ,mul_assoc,← Nat.add_assoc]
    exact (ih (by linarith)).trans (mul_le_mul_of_nonneg_left
      (backward hq hu hm z) (pow_pos hu.1 _).le)

theorem fast_row (hr : 2 ≤ r) (hp : Valid p) (hx : Root p θ)
    (he : 0 < ε) (hd : ε ≤ drift p) (c : Caps p θ ε t G a) (hm : H r ε ^ 5 ≤ n+1) :
    ∃ b, ∀ j L : ℕ, j+L ≤ a b+H r ε ^ 3 →
      S (oddsVec p b) (n+1) j ≤ (1-1/(H r ε:ℝ))^L*S (oddsVec p b) (n+1) (j+L) := by
  let K := (H r ε:ℝ)
  have hk := (H_large hr he).1
  have k1 : 1 < K := by unfold K; exact_mod_cast (by omega : 1 < H r ε)
  have k0 : 0 < K := by linarith
  have ex : ∃ b, rates p θ b + 10/K ≤ 1-p b := by
    by_contra! h
    have u := sum_lt_sum (s := univ) (fun i _ => (h i).le)
      ⟨⟨0,by omega⟩,mem_univ _,h _⟩
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc] at u
    change (∑ i, (1-p i)) < B p θ + _ at u
    have d := he.trans_le hd
    unfold drift at d
    have e : 10*(r:ℝ)/K = r*10/K := by ring
    have g : B p θ ≤ 1-10*(r:ℝ)/K := (root_gaps hr he hp hd hx).1
    linarith
  obtain ⟨b,hb⟩ := ex
  refine ⟨b,fun j L h => growth (hp b) ⟨sub_pos.mpr ((div_lt_one k0).mpr k1),
    sub_lt_self _ (one_div_pos.mpr k0)⟩ (Nat.succ_pos n) _ _ ?_⟩
  have v : K^3 ≤ (n+1:ℕ)/K := by
    rw [le_div_iff₀ k0,← pow_succ]
    exact (pow_le_pow_right₀ k1.le (by decide : 4 ≤ 5)).trans (by unfold K; exact_mod_cast hm)
  have u : (j:ℝ)+L ≤ a b+K^3 := by unfold K; exact_mod_cast h
  have e := c.rank b
  change (a b:ℝ) < (rates p θ b + 1/K)*(n+1:ℕ) at e
  change _ ≤ (n+1:ℕ)*((1-p b)-(1-(1-1/K)))
  have g := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (n+1) : (0:ℝ) ≤ (n+1:ℕ))
  simp only [div_eq_mul_inv] at *
  linarith [pow_pos k0 3]


theorem Obstruction.cost (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (c : Caps p θ ε t G a) {b : Fin r} {L : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (growth : ∀ j, j ≤ a b →
      S (oddsVec p b) (n+1) j ≤ u*S (oddsVec p b) (n+1) (j+L)) :
    (u*(∏ i, R p G a i) < 1 → n+1-t < (∑ i, a i)+L) ∧
    ∀ i, L ≤ a i → S (oddsVec p i) (n+1) (a i-L) ≤
      u*(∏ i, R p G a i)*S (oddsVec p i) (n+1) (a i) := by
  have hw (i) : 0 < oddsVec p i := odds_pos (hp i)
  have pos (i) := S_pos (hw i) (n+1) (a i)
  have e : 1 ≤ u*factor p (n+1) a b (a b+L) := by
    rw [factor,← mul_div_assoc,one_le_div (pos b)]
    exact growth _ le_rfl
  constructor
  · intro hu'
    by_contra! h'
    exact hu'.not_ge (e.trans (mul_le_mul_of_nonneg_left (h.raise hr hp a b L h') hu))
  intro i hi
  by_cases eq : i = b
  · subst i
    have g := growth (a b-L) (Nat.sub_le _ _)
    rw [Nat.sub_add_cancel hi] at g
    exact g.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu c.prod) (pos b).le)
  rw [← div_le_iff₀ (pos i)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.transfer hr hp a c.budget eq hi) hu)
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (div_nonneg (S_pos (hw i) _ _).le (pos i).le) e

theorem Obstruction.crude (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (hx : Root p θ) (he : 0 < ε) (hd : ε ≤ drift p) (c : Caps p θ ε t G a)
    (hm : H r ε ^ 5 ≤ n+1) :
    n+1-t < (∑ i, a i)+H r ε^3 ∧
    ∀ i, shortfall (oddsVec p i) (n+1) (a i) ≤ 2*((H r ε^3:ℕ):ℝ) ∧
      (a i:ℝ) ≤ (n+1:ℕ)*alpha p G i + 2*((H r ε^3:ℕ):ℝ) := by
  obtain ⟨b,g⟩ := fast_row hr hp hx he hd c hm
  let K := (H r ε:ℝ)
  let L := H r ε^3
  let u := (1-1/K)^L
  have hk := (H_large hr he).1
  have k1 : 1 ≤ K := by unfold K; exact_mod_cast (by omega : 1 ≤ H r ε)
  have kp := one_pos.trans_le k1
  have p1 : 1 ≤ K^r := one_le_pow₀ k1
  have u0 : 0 ≤ u := pow_nonneg (sub_nonneg.mpr ((div_le_one kp).mpr k1)) L
  have d := decay_trade hk (H_large hr he).2.1
  have z : 2*K^r*(K^r*u) < 1 := d
  let ξ := u*∏ i, R p G a i
  have f : 2*K^r*ξ < 1 := by
    apply lt_of_le_of_lt _ z
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left c.prod_bound u0).trans_eq (mul_comm _ _)
  have x0 : 0 ≤ ξ := mul_nonneg u0 (zero_le_one.trans c.prod)
  have x : ξ ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right p1 x0]
  obtain ⟨slack,drop⟩ := h.cost hr hp c (b := b) (L := L) u0
    (fun j hj => g j L (Nat.add_le_add_right hj _))
  refine ⟨slack (show ξ < 1 by linarith),fun i => ?_⟩
  have hw : 0 < oddsVec p i := odds_pos (hp i)
  have ai := (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (c.budget.trans (Nat.sub_le _ _))
  have e := shortfall_group hw (Nat.succ_pos n) ai x (drop i)
  refine ⟨e,?_⟩
  have j : 2*ξ ≤ R p G a i := by
    apply le_of_mul_le_mul_right _ (pow_pos kp r)
    have l := (c.lower i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ k1 (Nat.sub_le r 1)) (c.pos i).le)
    change 1 ≤ R p G a i * K^r at l
    linarith
  have l := family_shortfall hw (h.right i) Fin.le_last (Nat.succ_pos n) ai e (by
    intro le
    have q := (le_div_iff₀ (S_pos hw (n+1) (a i))).mp j
    have z : S (oddsVec p i) (n+1) (a i-L) ≤ ξ*S (oddsVec p i) (n+1) (a i) := drop i le
    linarith only [q,z])
  apply le_of_mul_le_mul_right _ (h.pos hp i)
  rw [add_mul,mul_assoc _ (alpha _ _ _),alpha,div_mul_cancel₀ _ (h.pos hp i).ne']
  exact sub_le_iff_le_add'.mp l
end CrossMany
