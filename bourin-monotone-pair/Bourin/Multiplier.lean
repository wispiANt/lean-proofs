module

public import Bourin.KyFan
public import Bourin.Scalar

@[expose] public section

noncomputable section
namespace Bourin
open Matrix Complex Finset
open scoped Matrix ComplexConjugate
variable {n : ℕ}
set_option maxHeartbeats 1200000

def charge (A : Mat n) (d f : Fin n → ℝ) (j : Fin n) :=
  ∑ i, f i * (d i)^2 * normSq (A i j)

lemma charge_add (A : Mat n) (d f g : Fin n → ℝ) (j) :
    charge A d (fun i => f i + g i) j = charge A d f j + charge A d g j := by
  simp [charge,add_mul,sum_add_distrib]

lemma charge_scale (A : Mat n) (d f : Fin n → ℝ) (c : ℝ) (j) :
    charge A d (fun i => c * f i) j = c * charge A d f j := by
  simp [charge,mul_assoc,mul_sum]

lemma charge_sq (A : Mat n) (d f : Fin n → ℝ) (j) :
    mass (D (fun i => d i * f i) * A) j = charge A d (fun i => f i ^ 2) j := by
  apply sum_congr rfl
  intro i _
  rw [dl,normSq_mul,normSq_ofReal]
  ring

/-- The cost of a multiplier with squared symbol coordinates f. -/
def bill (R S U V : Mat n) (d e s : Fin n → ℝ) (t a b : ℝ) (f : Fin n → ℝ) :=
  t * ((∑ j, charge R d f j) + ∑ j, charge S e f j) +
    ∑ j, max (s j-t) 0 * (a * charge U d f j + b * charge V e f j)

lemma bill_add (R S U V : Mat n) (d e s : Fin n → ℝ) (t a b) (f g : Fin n → ℝ) :
    bill R S U V d e s t a b (fun i => f i + g i) =
      bill R S U V d e s t a b f + bill R S U V d e s t a b g := by
  simp only [bill,charge_add,mul_add,sum_add_distrib]
  ring

lemma bill_scale (R S U V : Mat n) (d e s : Fin n → ℝ) (t a b) (f : Fin n → ℝ) (c) :
    bill R S U V d e s t a b (fun i => c * f i) =
      c * bill R S U V d e s t a b f := by
  simp only [bill,charge_scale,← mul_sum]
  rw [mul_add c _ (∑ _, _)]
  conv_rhs => arg 2; rw [mul_sum]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i _
    ring

lemma atom_bound {A U V : Mat n} {s} (h : Expansion A U V s)
    {R S : Mat n} (r : Frame R) (z : Frame S)
    (d e f : Fin n → ℝ) {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hab : a*b = 1) :
    2 * test R S (D (fun i => d i*f i) * A * D (fun i => e i*f i)) ≤
      bill R S U V d e s t a b (fun i => f i ^ 2) := by
  let P := D (fun i => d i*f i)
  let Q := D (fun i => e i*f i)
  have eq : test R S (P * A * Q) = test (P*R) (Q*S) A := by
    simp [test,P,Q,Matrix.mul_assoc]
  rw [eq]
  apply (split h _ _ t a b ht ha hab).trans
  unfold bill
  apply add_le_add
  · simp [total,P,Q,charge_sq]
  · apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
    have hb : 0 < b := pos_of_mul_pos_right (by linarith : 0 < a*b) ha.le
    simp only [P,Q,conjTranspose_mul,ds,Matrix.mul_assoc]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ ha.le
      simpa only [P,charge_sq] using r (P*U) j
    · apply mul_le_mul_of_nonneg_left _ hb.le
      simpa only [Q,charge_sq] using z (Q*V) j

def G (d w : ℝ) := d * Real.sqrt w / (d^2+w)

lemma Gsq {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) :
    G d w ^ 2 = F (d^2) w * L (d^2) w := by
  unfold G F L
  rw [div_pow,mul_pow,Real.sq_sqrt hw]
  field_simp

lemma reconstruct {d e w : ℝ} (hd : 0 < d) (he : 0 < e) (hw : 0 ≤ w) :
    d * F (d^2) w * F (e^2) w + e * G d w * G e w = d * F (e^2) w := by
  unfold G F
  field_simp
  rw [Real.sq_sqrt hw]

def output (Z : Mat n) (p d e : Fin n → ℝ) (H : ℝ → ℝ) :=
  D (fun i => d i * p i) * Z * D (fun i => e i * H (p i ^ 2))

lemma identity (Z : Mat n) (p d e : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (w : ℝ) (hw : 0 ≤ w) :
    output Z p d e (fun x => F x w) =
      D (fun i => d i * F (p i^2) w) * (D p * Z) * D (fun i => e i * F (p i^2) w) +
      D (fun i => d i * G (p i) w) * (Z * D p) * D (fun i => e i * G (p i) w) := by
  ext i j : 1
  simp only [output,Matrix.add_apply,dr,dl,ofReal_mul]
  have h := congrArg Complex.ofReal (reconstruct (hp i) (hp j) hw)
  push_cast at h
  linear_combination -(d i : ℂ) * (e j : ℂ) * Z i j * h

theorem mix_bound {Z R S U V W : Mat n} {p d e s : Fin n → ℝ}
    (hp : ∀ i, 0 < p i)
    (x : Expansion (D p * Z) W U s) (y : Expansion (Z * D p) V W s)
    (r : Frame R) (z : Frame S) {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hab : a*b = 1)
    {u H P} (h : Mix u H P) :
    2 * test R S (output Z p d e H) ≤
      bill R S W U d e s t a b (fun i => H (p i^2) - P (p i^2)) +
      bill R S V W d e s t b a (fun i => P (p i^2)) := by
  induction h with
  | atom w hw _ =>
    have hb : 0 < b := pos_of_mul_pos_right (by linarith : 0 < a*b) ha.le
    have c : ∀ i, F (p i^2) w - F (p i^2) w * L (p i^2) w = F (p i^2) w ^ 2 := by
      intro i
      have := hp i
      unfold F L
      field_simp
      ring
    rw [identity Z p d e hp w hw,test_add,mul_add]
    simp_rw [c,← Gsq (hp _) hw]
    exact add_le_add (atom_bound x r z d e _ ht ha hab)
      (atom_bound y r z d e _ ht hb (by rwa [mul_comm]))
  | @add H P J K m n ih ij =>
    have eq : output Z p d e (fun x => H x + J x) =
        output Z p d e H + output Z p d e J := by
      ext i j : 1
      simp [output,mul_add]
    rw [eq,test_add]
    simp_rw [add_sub_add_comm,bill_add]
    linarith
  | @scale H P c hc _ ih =>
    have eq : output Z p d e (fun x => c * H x) = c • output Z p d e H := by
      ext i j : 1
      simp [output,Complex.real_smul]
      ring
    rw [eq,test_scale]
    simp_rw [← mul_sub,bill_scale]
    linarith [mul_le_mul_of_nonneg_left ih hc]

lemma charge_le (A : Mat n) (d f : Fin n → ℝ) (j) (c : ℝ)
    (h : ∀ i, f i * d i ^ 2 ≤ c) : charge A d f j ≤ c * mass A j := by
  unfold charge mass
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (normSq_nonneg _)

lemma two_charge (A : Mat n) (d e f g : Fin n → ℝ) (j) (c : ℝ)
    (h : ∀ i, f i * d i ^ 2 + g i * e i ^ 2 ≤ c) :
    charge A d f j + charge A e g j ≤ c * mass A j := by
  unfold charge mass
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (h i) (normSq_nonneg _)

lemma combined {R S U V W : Mat n} {d e s f g : Fin n → ℝ} {k : ℕ}
    (cost : ∀ i, Costs (f i*d i^2) (g i*d i^2) (f i*e i^2) (g i*e i^2))
    (u : Frame U) (v : Frame V) (w : Frame W) (r : total R ≤ k) (z : total S ≤ k)
    {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) :
    bill R S W U d e s t a b f + bill R S V W d e s t b a g ≤
      4 * t*k + (a*(4/3)+b*(9/4)) * ∑ j, max (s j - t) 0 := by
  have aux : ∀ (M : Mat n) (p : Fin n → ℝ), total M ≤ k →
      (∀ i, f i*p i^2 + g i*p i^2 ≤ 2) →
      (∑ j, charge M p f j) + ∑ j, charge M p g j ≤ 2*k := by
    intro M p h l
    rw [← sum_add_distrib]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    unfold total
    rw [mul_sum]
    exact sum_le_sum fun j _ => two_charge M p p f g j 2 l
  unfold bill
  rw [add_add_add_comm]
  apply add_le_add
  · nlinarith [aux R d r (fun i => (cost i).left),aux S e z (fun i => (cost i).right)]
  · rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_add,mul_comm (a * _ + _)]
    apply mul_le_mul_of_nonneg_left _ (le_max_right ..)
    have c : charge W d f j + charge W e g j ≤ 4/3 := by
      linarith [two_charge W d e f g j (4/3) (fun i => (cost i).shared),w.col j]
    have m : charge U e f j + charge V d g j ≤ 9/4 := by
      linarith [charge_le U e f j (9/8) (fun i => (cost i).outer₁),
        charge_le V d g j (9/8) (fun i => (cost i).outer₂),u.col j,v.col j]
    nlinarith

def middle (a b : Fin n → ℝ) (Z : Mat n) := D a * Z * D b
def source (a b : Fin n → ℝ) (Z : Mat n) := Z * D (fun i => a i*b i)

theorem positive_split (a b : Fin n → ℝ) (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (Z : Mat n) (normal : Z * Zᴴ = Zᴴ * Z) (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ky k (middle a b Z) ≤ 2*t*k + Real.sqrt 3 *
      ∑ j, max (singular (source a b Z) j - t) 0 := by
  let p := fun i => a i*b i
  have hp : ∀ i, 0 < p i := fun i => mul_pos (ha i) (hb i)
  obtain ⟨H,P,h,f⟩ : ∃ H P, (∃ u, Mix u H P) ∧
      ∀ i, 0 < H (p i^2) ∧ Costs
        ((H (p i^2)-P (p i^2))*(1/b i)^2) (P (p i^2)*(1/b i)^2)
        ((H (p i^2)-P (p i^2))*(b i/H (p i^2))^2) (P (p i^2)*(b i/H (p i^2))^2) := by
    cases n with
    | zero => exact ⟨_,_,⟨0,Mix.atom 0 le_rfl le_rfl⟩,fun i => Fin.elim0 i⟩
    | succ n =>
      obtain ⟨H,P,m,e⟩ := construction a b ma mb ha hb (Fin.last n)
      refine ⟨H,P,⟨_,m⟩,fun i => ?_⟩
      have l := e i
      dsimp only at l
      rw [min_eq_left (Fin.le_last i)] at l
      exact l.cost (hb i)
  obtain ⟨u,h⟩ := h
  let d := fun i => 1/b i
  let e := fun i => b i/H (p i^2)
  have eq : middle a b Z = output Z p d e H := by
    have l : (fun i => d i*p i) = a := by
      funext i
      have := hb i
      dsimp [d,p]
      field_simp
    have m : (fun i => e i*H (p i^2)) = b := by
      funext i
      exact div_mul_cancel₀ _ (f i).1.ne'
    rw [output,l,m]
    rfl
  obtain ⟨U,V,W,y,x,_⟩ := paired (source a b Z) (D p * Z) (by
    change _ = (Z * D p)ᴴ * (Z * D p)
    rw [conjTranspose_mul,conjTranspose_mul,ds,Matrix.mul_assoc,
      ← Matrix.mul_assoc Z,normal]
    simp only [Matrix.mul_assoc])
  let a₀ := 3*Real.sqrt 3/4
  let b₀ := 4*Real.sqrt 3/9
  have h₁ : 0 < a₀ := by unfold a₀; positivity
  have h₂ : 0 < b₀ := by unfold b₀; positivity
  have h₃ : a₀*b₀ = 1 := by
    unfold a₀ b₀
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [eq]
  apply ky_le
  intro R S r z m n
  have l := (mix_bound (d := d) (e := e) hp x y r z ht h₁ h₃ h).trans
    (combined (fun i => (f i).2) x.right y.left x.left m n ht h₁ h₂)
  rw [show a₀*(4/3)+b₀*(9/4) = 2*Real.sqrt 3 by unfold a₀ b₀; ring] at l
  linarith
