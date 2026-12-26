module
public import CrossMany.Sections
public import CrossMany.Tails
@[expose] public section
noncomputable section
open EF EF.Weighted Finset
namespace CrossMany
variable {r n t : ℕ} {p : Fin r → ℝ} {F : Fin r → Family n}

theorem mass_ball {a : ℝ} (ha : 0 < a) (C : PointSet n) (k : ℕ) :
    μ a (omissions C k) = W a C.card k := by
  rw [measure_dual ha, dual_omissions, weight_ball, ← mul_assoc,
    cancel_free ha (Nat.sub_le _ _), Nat.sub_sub_self (card_finset_fin_le C)]
  rfl

private theorem count_deficit (d k : ℕ) :
    (k:ℝ) ≤ d + ∑ j ∈ range k, if d ≤ j then (1:ℝ) else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    split
    · linarith
    · have h : (k:ℝ)+1 ≤ d := by exact_mod_cast (show k+1 ≤ d by omega)
      exact h.trans (le_add_of_nonneg_right (by positivity))

theorem fill_low {a : ℝ} (ha : 0 < a ∧ a < 1) (C : PointSet n) (U : Family n) (k : ℕ) :
    (k:ℝ)*μ a U ≤ (∑ x ∈ C, μ a (U.filter fun X => x ∉ X)) +
      ∑ j ∈ range k, W a C.card j := by
  let w := fun X : PointSet n => a^X.card*(1-a)^(n-X.card)
  have wn (X) : 0 ≤ w X := mul_nonneg (pow_nonneg ha.1.le _) (pow_nonneg (sub_nonneg.mpr ha.2.le) _)
  have le (j) : μ a (U.filter fun X => (C \ X).card ≤ j) ≤ W a C.card j := by
    rw [← mass_ball ha.1 C]
    exact mass_mono ha fun X h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  refine le_trans ?_ (add_le_add (le_refl _) (sum_le_sum (fun j _ => le j)))
  unfold μ
  simp only [sum_filter]
  rw [mul_sum, sum_comm (s := C),sum_comm (s := range k),← sum_add_distrib]
  apply sum_le_sum
  intro X _
  have e : (∑ x ∈ C, if x ∉ X then w X else 0) = ((C \ X).card:ℝ)*w X := by
    rw [← sum_filter, show C.filter (fun x => x ∉ X) = C \ X by ext; simp]
    simp
  have h := mul_le_mul_of_nonneg_right (count_deficit (C \ X).card k) (wn X)
  rw [add_mul,sum_mul] at h
  change _ ≤ (∑ x ∈ C, if x ∉ X then w X else 0) + _
  rw [e]
  simpa only [ite_mul,one_mul,zero_mul] using h

theorem larger_ball (hr : 2 ≤ r) (hp : Valid p) (hn : t ≤ n) (hf : Best p t F)
    {θ : ℝ} (ht : Root p θ) (i : Fin r) (k : ℕ) (hs : 0 < (support F).card)
    (hk : (support F).card * rate (p i) θ < mean (p i) (support F).card k) :
    μ (p i) (F i) < μ (p i) (omissions (support F) k) := by
  let C := support F
  let a := p i
  let s := C.card
  have h := fill_low (hp i) C (F i) k
  have u := sum_le_sum (s := C) (fun x hx => (posterior hr hp hn hf ht hx i).2)
  rw [sum_const,nsmul_eq_mul] at u
  have v := h.trans (add_le_add_left u _)
  have e : (∑ j ∈ range k, W a s j) = (k-mean a s k)*W a s k := by
    have sp := S_pos (odds_pos (hp i)) s k
    unfold W
    have ma : 0 < a ∧ a < 1 := hp i
    have ns : 0 < s := hs
    rw [← mul_sum, deficit_sum, mean_z ma ns, z]
    have sn : (0:ℝ) < s := by exact_mod_cast hs
    change 0 < S (odds a) s k at sp
    field_simp
  rw [mass_ball (hp i).1]
  change (s:ℝ) * rate a θ < mean a s k at hk
  have kl : mean a s k ≤ k := by
    rw [mean_z (hp i) hs]
    exact z_bound (odds_pos (hp i)) hs k
  have wp : 0 < W a s k := mul_pos (pow_pos (hp i).1 _) (S_pos (odds_pos (hp i)) _ _)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hk.trans_le kl).le)
  change (k:ℝ)*μ a (F i) ≤ s*(rate a θ * μ a (F i)) + ∑ j ∈ range k, W a s j at v
  rw [e] at v
  change ((k:ℝ)-s*rate a θ)*μ a (F i) < ((k:ℝ)-s*rate a θ)*W a s k
  linarith only [v,mul_lt_mul_of_pos_right hk wp]

theorem support_ge (hr : 2 ≤ r) (hp : Valid p) (hn : t ≤ n) (hf : Best p t F) :
    t ≤ (support F).card := by
  choose X hX using rows_nonempty (score_pos hp hn hf)
  have h := hf.1 _ (fun i => restrict_support (hX i))
  exact h.trans (card_le_card (fun _ hx =>
    (mem_inter.mp ((mem_filter.mp hx).2 ⟨0,by omega⟩)).2))

theorem crossing_budget (hr : 2 ≤ r) (hp : Valid p) (hn : t ≤ n) (hf : Best p t F)
    {θ : ℝ} (ht : Root p θ) (hs : 0 < (support F).card)
    (k : Fin r → ℕ) (hk : ∀ i, (support F).card * rate (p i) θ <
      mean (p i) (support F).card (k i)) :
    (support F).card-t < ∑ i, k i := by
  by_contra! h
  let G := fun i => omissions (support F) (k i)
  have hc : Cross t G := by
    apply (cross_iff hn G).mpr
    simp only [G,dual_omissions]
    apply balls_union
    have := support_ge hr hp hn hf
    have := card_finset_fin_le (support F)
    omega
  have m (j : Fin r) : 0 < μ (p j) (F j) :=
    sum_pos (fun _ _ => mul_pos (pow_pos (hp j).1 _) (pow_pos (sub_pos.mpr (hp j).2) _))
      (rows_nonempty (score_pos hp hn hf) j)
  have le (i) := larger_ball hr hp hn hf ht i (k i) hs (hk i)
  exact (hf.2 G hc).not_gt (prod_lt_prod₀ (fun j _ => m j) (fun j _ => (le j).le)
    ⟨⟨0,by omega⟩,mem_univ _,le _⟩)
end CrossMany
