module
public import CrossMany.Window
@[expose] public section
noncomputable section
open EF EF.Weighted Unequal Finset
namespace CrossMany
variable {r m t : ℕ} {p : Fin r → ℝ} {a : Fin r → ℕ}

def Top (p : Fin r → ℝ) (m t : ℕ) (a : Fin r → ℕ) :=
  ∀ b : Fin r → ℕ, ∑ i, b i = m-t → value p (m,b) ≤ value p (m,a)

def Ordered (p : Fin r → ℝ) (m : ℕ) (a : Fin r → ℕ) :=
  ∀ i j, ∀ u ∈ Icc 1 (a i), ∀ v ∈ Icc (a j+1) m, ratio (p j) m v ≤ ratio (p i) m u

theorem ratio_pos {q : ℝ} (hq : 0 < q ∧ q < 1) (m j : ℕ) : 0 < ratio q m j :=
  div_pos (W_pos hq _ _) (W_pos hq _ _)

theorem ratio_id {q : ℝ} (hq : 0 < q ∧ q < 1) (hm : 0 < m) {j : ℕ} (hj : 1 ≤ j) :
    z (odds q) m j * ratio q m j = odds q * (1-z (odds q) m (j-1)) := by
  obtain _|j := j
  · omega
  simp only [ratio,W,Nat.add_sub_cancel]
  rw [mul_div_mul_left _ _ (pow_pos hq.1 m).ne',← mul_div_assoc,z_identity (odds_pos hq) hm,
    ← mul_assoc,mul_div_cancel_right₀ _ (S_pos (odds_pos hq) m j).ne']

theorem ratio_strict {q : ℝ} (hq : 0 < q ∧ q < 1) {u v : ℕ}
    (hu : 1 ≤ u) (h : u < v) (hv : v ≤ m) : ratio q m v < ratio q m u := by
  have hm : 0 < m := by omega
  have w := odds_pos hq
  have l := (sub_pos.mp (z_gap w (show u < m by omega))).trans_le (z_mono w hm h)
  have g := z_mono w hm (Nat.sub_le_sub_right h.le 1)
  have e := ratio_id hq hm hu
  have f := ratio_id hq hm (show 1 ≤ v by omega)
  by_contra! b
  linarith only [e,f,mul_le_mul_of_nonneg_left g w.le,
    mul_lt_mul_of_pos_right l (ratio_pos hq m u),
    mul_le_mul_of_nonneg_left b (z_nonneg w m v)]

theorem ratio_anti {q : ℝ} (hq : 0 < q ∧ q < 1) {u v : ℕ}
    (hu : 1 ≤ u) (h : u ≤ v) (hv : v ≤ m) : ratio q m v ≤ ratio q m u := by
  rcases h.eq_or_lt with rfl|e
  · exact le_rfl
  exact (ratio_strict hq hu e hv).le

def bump (a : Fin r → ℕ) (i : Fin r) := Function.update a i (a i+1)

theorem sum_bump (a : Fin r → ℕ) (i : Fin r) :
    ∑ j, bump a i j = (∑ j, a j)+1 := by
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ a (mem_univ i)]
  have e : ∑ j ∈ univ.erase i, bump a i j = ∑ j ∈ univ.erase i, a j :=
    sum_congr rfl fun j h => by simp [bump,(mem_erase.mp h).1]
  rw [e,show bump a i i = a i+1 by simp [bump]]
  ac_rfl

theorem value_bump (hp : Valid p) (m : ℕ) (a : Fin r → ℕ) (i : Fin r) :
    value p (m,bump a i) = ratio (p i) m (a i+1) * value p (m,a) := by
  unfold value
  dsimp only
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => W (p j) m (a j)) (mem_univ i),
    ← mul_assoc,ratio,Nat.add_sub_cancel,div_mul_cancel₀ _ (W_pos (hp i) _ _).ne']
  congr 1
  · simp [bump]
  exact prod_congr rfl fun j h => by simp [bump,(mem_erase.mp h).1]

theorem top_ordered (hp : Valid p) (ht : 1 ≤ t) (hm : t ≤ m)
    (ha : ∑ i, a i = m-t) (h : Top p m t a) : Ordered p m a := by
  intro i j u hu v hv
  obtain ⟨u0,ui⟩ := mem_Icc.mp hu
  obtain ⟨jv,vm⟩ := mem_Icc.mp hv
  by_cases e : i = j
  · subst j; exact ratio_anti (hp i) u0 (by omega) vm
  apply (ratio_anti (hp j) (by omega : 1 ≤ a j+1) jv vm).trans
  apply le_trans _ (ratio_anti (hp i) u0 ui (cap_lt ht hm ha i).le)
  let c := Function.update a i (a i-1)
  have eq : bump c i = a := by
    funext l
    by_cases hl : l = i
    · subst l; simp [bump,c]; omega
    simp [bump,c,hl]
  have s := sum_bump c i
  rw [eq,ha] at s
  have b := h (bump c j) (by rw [sum_bump,s])
  conv_rhs at b => rw [← eq]
  rw [value_bump hp,value_bump hp,show c j = a j by simp [c,Ne.symm e],
    show c i+1 = a i by simp [c]; omega] at b
  exact le_of_mul_le_mul_right b (value_pos hp m c)

private theorem scaled_max {q R : ℝ} (hq : 0 < q ∧ q < 1) (hr : 0 < R)
    (a : ℕ) (low : ∀ j ∈ Icc 1 a, R ≤ ratio q m j)
    (high : ∀ j ∈ Icc (a+1) m, ratio q m j ≤ R)
    (b : ℕ) (hb : b ≤ m) :
    W q m b * R^a ≤ W q m a * R^b := by
  let f := fun j => W q m j / R^j
  have eq (i j) : f i ≤ f j ↔ W q m i * R^j ≤ W q m j * R^i :=
    div_le_div_iff₀ (pow_pos hr i) (pow_pos hr j)
  apply (eq b a).mp
  rcases le_total a b with h|h
  · induction b, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans _ (ih (by omega))
      apply (eq _ _).mpr
      have u := high (j+1) (mem_Icc.mpr ⟨by omega,hb⟩)
      rw [ratio,Nat.add_sub_cancel,div_le_iff₀ (W_pos hq _ _)] at u
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right u (pow_pos hr j).le]
  · suffices ∀ j, b ≤ j → j ≤ a → f b ≤ f j from this _ h le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j hj ih =>
      intro hu
      apply le_trans (ih (by omega))
      apply (eq _ _).mpr
      have u := low (j+1) (mem_Icc.mpr ⟨by omega,hu⟩)
      rw [ratio,Nat.add_sub_cancel,le_div_iff₀ (W_pos hq _ _)] at u
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right u (pow_pos hr j).le]

theorem ordered_top (hr : 2 ≤ r) (hp : Valid p) (ht : 1 ≤ t) (hm : t ≤ m)
    (ha : ∑ i, a i = m-t) (h : Ordered p m a) : Top p m t a := by
  let f := fun j => ratio (p j) m (a j+1)
  obtain ⟨i,_,hi⟩ := exists_max_image univ f ⟨⟨0,by omega⟩,mem_univ _⟩
  have pos : 0 < f i := ratio_pos (hp i) m _
  intro b hb
  have l (j) : W (p j) m (b j)*f i^a j ≤ W (p j) m (a j)*f i^b j := by
    refine scaled_max (hp j) pos _ (fun u hu => h j i u hu _
      (mem_Icc.mpr ⟨le_rfl,cap_lt ht hm ha i⟩)) ?_ _ (cap_lt ht hm hb j).le
    intro v hv
    exact (ratio_anti (hp j) (by omega : 1 ≤ a j+1) (mem_Icc.mp hv).1
      (mem_Icc.mp hv).2).trans (hi j (mem_univ _))
  have e := prod_le_prod₀ (s := univ) (fun j _ => (mul_pos (W_pos (hp j) m (b j))
    (pow_pos pos (a j))).le) (fun j _ => l j)
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,ha,hb] at e
  exact le_of_mul_le_mul_right e (pow_pos pos _)

theorem window : Window := by
  intro r n t hr ht hn ε he p hp hd θ hx
  constructor
  · rintro ⟨m,a⟩ ha hw
    obtain ⟨u,v,w⟩ := mem_data.mp ha
    exact length_window hr hp he hd hx ht u v w hw
  · intro m hm a ha
    exact ⟨top_ordered hp ht (mem_Icc.mp hm).1 ha,
      ordered_top hr hp ht (mem_Icc.mp hm).1 ha⟩

theorem top_close (hp : Valid p) (ht : 1 ≤ t) (hm : t ≤ m)
    {b : Fin r → ℕ} (ha : ∑ i, a i = m-t) (hb : ∑ i, b i = m-t)
    (u : Top p m t a) (v : Top p m t b) (i : Fin r) : a i ≤ b i+1 := by
  by_contra! h
  have e : ∃ j, a j < b j := by
    by_contra! e
    have bad := sum_lt_sum (s := univ) (fun j _ => e j)
      ⟨i,mem_univ _,show b i < a i by omega⟩
    omega
  obtain ⟨j,hj⟩ := e
  have l := top_ordered hp ht hm ha u i j (a i) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (b j) (mem_Icc.mpr ⟨hj,(cap_lt ht hm hb j).le⟩)
  have w := top_ordered hp ht hm hb v j i (b j) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (b i+1) (mem_Icc.mpr ⟨le_rfl,cap_lt ht hm hb i⟩)
  exact (w.trans l).not_gt (ratio_strict (hp i) (by omega) h (cap_lt ht hm ha i).le)

open scoped Classical in
def topCaps (p : Fin r → ℝ) (m t : ℕ) :=
  (piAntidiag univ (m-t)).filter (Top p m t)

theorem top_count (hp : Valid p) (ht : 1 ≤ t) (hm : t ≤ m) :
    (topCaps p m t).card ≤ 2^r := by
  classical
  let f := fun a : Fin r → ℕ => fun i => (⟨a i % 2, by omega⟩ : Fin 2)
  have inj : Set.InjOn f (topCaps p m t) := by
    intro a ha b hb e
    obtain ⟨ua,va⟩ := mem_filter.mp ha
    obtain ⟨ub,vb⟩ := mem_filter.mp hb
    have sa := (mem_piAntidiag.mp ua).1
    have sb := (mem_piAntidiag.mp ub).1
    funext i
    have eq : a i % 2 = b i % 2 := congrArg Fin.val (congrFun e i)
    have := top_close hp ht hm sa sb va vb i
    have := top_close hp ht hm sb sa vb va i
    omega
  rw [← card_image_of_injOn inj]
  exact (card_le_card (subset_univ _)).trans_eq (by simp)
end CrossMany
