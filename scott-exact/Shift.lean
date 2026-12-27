module

public import Correction

@[expose] public section

noncomputable section
open Finset Function TwoColours
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I]

lemma slice (a : I → ℝ) (i : I) (f : Cube I → ℝ) :
    2 * expect a f = ∑ x, (∏ j ∈ univ.erase i, atom (curve a) x j 0) * avg a i f x := by
  let p := mass (curve a)
  let F := fun (g : Cube I → ℝ) x => p x 0 * g x
  have aux (g : Cube I → ℝ) (x : Cube I) :
      F g x + F g (toggle i x) =
      (∏ j ∈ univ.erase i, atom (curve a) x j 0) * avg a i g x := by
    have eq (b : Bool) : F g (update x i b) =
        (∏ j ∈ univ.erase i, atom (curve a) x j 0) * ((1+a i*spin b)/2) * g (update x i b) := by
      unfold F p mass
      rw [← prod_erase_mul _ _ (mem_univ i)]
      congr 2
      · apply prod_congr rfl
        intro j hj
        simp [atom,update_of_ne (mem_erase.mp hj).1]
      · simp [atom,curve]
    have h : F g x + F g (toggle i x) = F g (update x i true) + F g (update x i false) := by
      change _ + F g (update x i (!(x i))) = _
      cases hx : x i
      · have he : update x i false = x := by rw [← hx]; simp
        simp [he,add_comm]
      · have he : update x i true = x := by rw [← hx]; simp
        simp [he]
    rw [h,eq,eq]
    simp [avg,spin]
    ring
  simp_rw [← aux]
  rw [sum_add_distrib,(toggle i).sum_comp,two_mul]
  rfl

lemma change_one {a b : I → ℝ} (i : I) (hab : ∀ j, j ≠ i → a j = b j) (f : Cube I → ℝ) :
    expect a f - expect b f = (a i - b i)/2 * expect b (grad i f) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_sub,mul_left_comm 2,slice a i,slice b i,slice b i,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  have eq : (∏ j ∈ univ.erase i, atom (curve a) x j 0) =
      ∏ j ∈ univ.erase i, atom (curve b) x j 0 := by
    apply prod_congr rfl
    intro j hj
    simp [atom,curve,hab j (mem_erase.mp hj).1]
  rw [eq]
  simp only [avg,grad,update_idem]
  ring

theorem shift {t : ℝ} (ht : 0 ≤ t) (f : Cube I → ℝ) (L : I → ℝ)
    (hb : ∀ b : I → ℝ, (∀ j, |b j| ≤ t) → ∀ i, |expect b (grad i f)| ≤ L i)
    (a : I → ℝ) (ha : ∀ j, |a j| ≤ t) :
    |expect a f - common 0 f| ≤ t * ∑ i, L i := by
  let w := fun (S : Finset I) j => if j ∈ S then a j else 0
  suffices h : ∀ S, |expect (w S) f - common 0 f| ≤ t * ∑ i ∈ S, L i by
    simpa [w] using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [common,w]
  | @insert i S hi ih =>
    have h := hb (w S) (fun j => by unfold w; split; exact ha j; simpa using ht) i
    rw [sum_insert hi,mul_add]
    apply (abs_sub_le _ (expect (w S) f) _).trans
    apply add_le_add _ ih
    rw [change_one i (by intro j hj; simp [w,hj]),abs_mul]
    apply mul_le_mul _ h (abs_nonneg _) ht
    simp [w,hi,abs_div]
    linarith [ha i]

lemma exp_bound {a : I → ℝ} (ha : ∀ i, |a i| ≤ 1) {f : Cube I → ℝ} {c : ℝ}
    (h : ∀ x, |f x| ≤ c) : |expect a f| ≤ c := by
  rw [abs_le]
  exact ⟨(exp_const a (-c)).symm.le.trans (exp_le ha fun x => (abs_le.mp (h x)).1),
    (exp_le ha fun x => (abs_le.mp (h x)).2).trans_eq (exp_const a c)⟩

variable (r : ℕ) (H : Family I)

def codeg (i j : I) := if j = i then (0:ℝ) else degree H {i,j}

theorem codeg_sum (hu : ∀ e ∈ H, e.card = r) (i : I) :
    ∑ j, codeg H i j ≤ (r:ℝ)*deg H i := by
  apply le_trans _ (total_deg (H.filter (i ∈ ·)) (fun e he => hu e (mem_filter.mp he).1) univ)
  apply sum_le_sum
  intro j _
  unfold codeg
  split
  · unfold deg; positivity
  · unfold degree deg
    rw [filter_filter]
    simp [insert_subset_iff]

theorem codeg_square :
    ∑ i, ∑ j, codeg H i j ^ 2 ≤ 4 * Wsq H := by
  let P := (univ : Finset (Finset I)).filter fun T => T.card = 2
  have h (i j : I) : codeg H i j ^ 2 ≤
      ∑ T ∈ P, if i ∈ T ∧ j ∈ T then degree H T ^ 2 else 0 := by
    by_cases he : j = i
    · simp only [codeg,ite_eq_left he]
      norm_num
      apply sum_nonneg
      intro T _
      split <;> positivity
    have ht : ({i,j} : Finset I) ∈ P := by simp [P,Ne.symm he]
    apply le_trans _ (single_le_sum (f := fun T => if i ∈ T ∧ j ∈ T then degree H T ^ 2 else 0)
      (fun T _ => by split <;> positivity) ht)
    simp [codeg,he]
  apply le_trans (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j)))
  simp_rw [sum_comm (s := (univ : Finset I)) (t := P)]
  unfold Wsq
  rw [mul_sum]
  apply sum_le_sum
  intro T hT
  have hc := (mem_filter.mp hT).2
  rw [← sum_product', ← sum_filter]
  rw [show ((univ : Finset I) ×ˢ univ).filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) = T ×ˢ T by
    ext; simp]
  simp [hc]

lemma support_grad (e : Finset I) (i : I) (hi : i ∉ e) (x : Cube I) :
    grad i (Kedge r e) x = 0 := by
  apply sub_eq_zero.mpr
  apply support
  intro j hj
  have h : j ≠ i := by rintro rfl; contradiction
  simp [h]

lemma mixed (hu : ∀ e ∈ H, e.card = r) (i j : I) (x : Cube I) :
    |grad j (grad i (K r H)) x| ≤ 4 * big r * codeg H i j := by
  unfold codeg
  by_cases hj : j = i
  · simp [hj,grad]
  rw [ite_eq_right hj]
  have eq (y : Cube I) : grad i (K r H) y = ∑ e ∈ H, grad i (Kedge r e) y := by
    unfold grad
    rw [K_sum,K_sum,sum_sub_distrib]
  unfold grad at eq ⊢
  rw [eq,eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold degree
  rw [← sum_boole,mul_sum]
  apply sum_le_sum
  intro e he
  by_cases hi : i ∈ e
  · by_cases h : j ∈ e
    · rw [ite_eq_left (show ({i,j} : Finset I) ⊆ e by simp [insert_subset_iff,hi,h]),mul_one]
      have b (y : Cube I) := abs_le.mp (edge_bound r e (hu e he) y)
      rw [abs_le]
      constructor <;> linarith only [b (update (update x j true) i true),
        b (update (update x j true) i false),b (update (update x j false) i true),
        b (update (update x j false) i false)]
    · simp only [update_comm hj]
      have b (y : Cube I) := sub_eq_zero.mp (support_grad r e j h y)
      simp [b, h,insert_subset_iff]
  · change |grad i (Kedge r e) _ - grad i (Kedge r e) _| ≤ _
    simp [support_grad r e i hi,insert_subset_iff,hi]

theorem K_zero (hu : ∀ e ∈ H, e.card = r) : common 0 (K r H) = 0 := by
  unfold common
  rw [funext (K_sum r H),exp_sum]
  exact sum_eq_zero fun e he => Kedge_zero r e (hu e he)

theorem K_linear (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) (i : I) :
    common 0 (grad i (K r H)) = 0 := by
  have eq (y : Cube I) : grad i (K r H) y = ∑ e ∈ H, grad i (Kedge r e) y := by
    unfold grad
    rw [K_sum,K_sum,sum_sub_distrib]
  unfold common
  rw [funext eq,exp_sum]
  exact sum_eq_zero fun e he => Kedge_linear r hr e (hu e he) i

lemma big_pos : 0 < big r := by unfold big; positivity

lemma shift_grad (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) {t : ℝ} (ht : |t| ≤ 1)
    (a : I → ℝ) (ha : ∀ j, |a j| ≤ |t|) (i : I) :
    |expect a (grad i (K r H))| ≤ |t| * (4 * big r * r) * deg H i := by
  have h := shift (abs_nonneg t) (grad i (K r H)) (fun j => 4 * big r * codeg H i j)
    (fun _ hb j => exp_bound (fun l => (hb l).trans ht) (mixed r H hu i j)) a ha
  rw [K_linear r H hr hu,sub_zero,← mul_sum] at h
  apply h.trans
  have := big_pos r
  linarith only [mul_le_mul_of_nonneg_left (codeg_sum r H hu i)
    (show 0 ≤ |t| *(4*big r) by positivity)]

lemma shift_K (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) {t : ℝ} (ht : |t| ≤ 1) :
    |common t (K r H)| ≤ t^2 * (4 * big r * r * r) * H.card := by
  have h := shift (abs_nonneg t) (K r H) _ (shift_grad r H hr hu ht)
    (fun _ => t) (fun _ => le_rfl)
  rw [K_zero r H hu,sub_zero,← mul_sum] at h
  apply h.trans
  have := big_pos r
  rw [← sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (total_deg H hu univ)
    (show 0 ≤ |t|^2*(4*big r*r) by positivity)]

theorem second_K (hr : 4 ≤ r) (hu : ∀ e ∈ H, e.card = r) {t : ℝ} (ht : |t| ≤ 1) :
    common t (fun x => K r H x ^ 2) ≤ (t^2 * (4 * big r * r * r) * H.card)^2 +
    ((|t| * (4 * big r * r))^2 * Dsq H + (4 * big r)^2 * (4 * Wsq H)) := by
  let a : I → ℝ := fun _ => t
  have ha : ∀ i, |a i| ≤ 1 := fun _ => ht
  apply (poincare ha (K r H)).trans
  apply add_le_add
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (shift_K r H hr hu ht) _
  · apply le_trans (b := ∑ i, ((|t| * (4*big r*r))^2 * deg H i^2 +
        (4*big r)^2 * ∑ j, codeg H i j ^ 2))
    · apply sum_le_sum
      intro i _
      have h := bounded_variance ha _ _ (mixed r H hu i)
      have hn : 0 ≤ expect a (fun x => grad i (K r H) x ^ 2) :=
        (exp_const a 0).symm.le.trans (exp_le ha fun _ => sq_nonneg _)
      apply (mul_le_of_le_one_left hn (weight_bounds ha i).2).trans
      apply h.trans
      apply add_le_add
      · rw [← mul_pow,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (shift_grad r H hr hu ht a (fun _ => le_rfl) i) _
      · simp only [mul_pow,mul_sum,le_refl]
    · rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (codeg_square H) (sq_nonneg _))

end ExactSplit
