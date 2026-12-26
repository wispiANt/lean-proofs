module
public import CrossMany.Proposal
@[expose] public section
noncomputable section
open EF Finset Unequal EMC Real
namespace CrossMany.Prefix
variable {m k j N : ℕ} {p : Fin m} {f : PointSet m → ℝ}

def Reads (k : ℕ) (f : PointSet m → ℝ) :=
  ∀ X Y, X ∩ suffix m k = Y ∩ suffix m k → f X = f Y

theorem Reads.mono {s : ℕ} (h : Reads k f) (l : k ≤ s) : Reads s f := by
  intro X Y e
  apply h
  have u := congrArg (· ∩ suffix m k) e
  simpa only [inter_assoc,inter_eq_right.mpr (suffix_mono l)] using u

def bit (i : Fin m) (X : PointSet m) : ℝ := if i ∈ X then 1 else 0

theorem edge_read (hp : Edge k p) : Reads (k+1) (bit p) := by
  intro X Y e
  have u : p ∈ suffix m (k+1) := mem_suffix.mpr (by unfold Edge at hp; omega)
  have v := Finset.ext_iff.mp e p
  simp [u] at v
  simp [bit,v]

theorem weighted_bit (hp : Edge k p) (hf : Reads k f) (nn : ∀ X, 0 ≤ f X)
    (j : ℕ) : ((m:ℝ)-k)*(∑ X ∈ layer j univ, f X * bit p X) ≤
      j*(∑ X ∈ layer j univ, f X) := by
  let T := (suffix m k)ᶜ
  have out : p ∉ suffix m k := by rw [mem_suffix]; unfold Edge at hp; omega
  have same (i) (hi : i ∈ T) : ∑ X ∈ layer j univ, f X * bit i X =
      ∑ X ∈ layer j univ, f X * bit p X := by
    let σ := Equiv.swap i p
    have si := mem_compl.mp hi
    rw [← layer_im σ j (fun X => f X * bit p X)]
    refine sum_congr rfl fun X _ => ?_
    have e : im σ X ∩ suffix m k = X ∩ suffix m k := by
      ext y
      by_cases v : y ∈ suffix m k
      · have yi : y ≠ i := by rintro rfl; contradiction
        have yp : y ≠ p := by rintro rfl; contradiction
        simp [σ,Equiv.swap_apply_def,yi,yp]
      simp [v]
    rw [hf _ _ e]
    simp [bit,σ]
  have km : k ≤ m := by unfold Edge at hp; omega
  have ct : (T.card:ℝ) = (m:ℝ)-k := by
    unfold T
    rw [card_compl,Fintype.card_fin,card_suffix km,Nat.cast_sub km]
  have u := sum_congr (s₁ := T) rfl same
  rw [sum_const,nsmul_eq_mul,ct,sum_comm] at u
  rw [← u,mul_sum]
  apply sum_le_sum
  intro X hx
  rw [← mul_sum,mul_comm (j:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (nn X)
  unfold bit
  rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_le_card inter_subset_right).trans_eq (mem_powersetCard.mp hx).2

theorem log_lower {x : ℝ} (hx : -(1/2) ≤ x) : x-2*x^2 ≤ log (1+x) := by
  have p : 0 < 1+x := by linarith
  have e := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv,← one_div] at e
  have v : 1/(1+x) ≤ 1-(x-2*x^2) := by
    rw [div_le_iff₀ p]
    linarith [mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1+2*x)]
  linarith

variable {v : ℕ → Fin m} {A : ℕ → Family m} {b δ : ℝ}
def signal (v : ℕ → Fin m) (A : ℕ → Family m) (b δ : ℝ) (k : ℕ) (X : PointSet m) :=
  if X ∈ A k then 1+δ*(bit (v k) X-b) else 1

def capital (v : ℕ → Fin m) (A : ℕ → Family m) (b δ : ℝ) (k : ℕ) (X : PointSet m) :=
  ∏ i ∈ range k, signal v A b δ i X

structure Test (v : ℕ → Fin m) (A : ℕ → Family m) (j N : ℕ) (b δ : ℝ) : Prop where
  edge : ∀ k < N, Edge k (v k)
  sees : ∀ k < N, ∀ X Y, X ∩ suffix m k = Y ∩ suffix m k → (X ∈ A k ↔ Y ∈ A k)
  rate : ∀ k < N, (j:ℝ) ≤ ((m:ℝ)-k)*b
  b0 : 0 ≤ b
  b1 : b ≤ 1
  d0 : 0 < δ
  d1 : δ ≤ 1/2

namespace Test
variable (h : Test v A j N b δ)
include h
theorem range_bit (i) (X : PointSet m) : -δ ≤ δ*(bit i X-b) ∧ δ*(bit i X-b) ≤ δ := by
  have t := mul_le_mul_of_nonneg_left h.b1 h.d0.le
  have u := mul_nonneg h.d0.le h.b0
  unfold bit
  split <;> constructor <;> linarith [h.d0]

theorem positive (k : ℕ) (X : PointSet m) : 0 < signal v A b δ k X := by
  unfold signal
  split
  · linarith [(h.range_bit (v k) X).1,h.d1]
  exact one_pos

theorem read (l : k ≤ N) : Reads k (capital v A b δ k) := by
  intro X Y eq
  apply prod_congr rfl
  intro i hi
  have ik := mem_range.mp hi
  have u := ik.trans_le l
  have w := (edge_read (h.edge i u)).mono ik X Y eq
  have e : X ∩ suffix m i = Y ∩ suffix m i := by
    have t := congrArg (· ∩ suffix m i) eq
    simpa only [inter_assoc,inter_eq_right.mpr (suffix_mono ik.le)] using t
  simp only [signal,w,h.sees i u X Y e]

theorem bound (l : k ≤ N) :
    ∑ X ∈ layer j univ, capital v A b δ k X ≤ ThreeWise.bin m j := by
  induction k with
  | zero => simp [capital,layer,ThreeWise.bin]
  | succ k ih =>
    let C := capital v A b δ k
    let f := fun X => if X ∈ A k then C X else 0
    have r : Reads k f := by
      intro X Y e
      simp only [f,C,h.read (Nat.le_of_succ_le l) X Y e,h.sees k l X Y e]
    have nn (X) : 0 ≤ f X := by
      unfold f C capital
      split
      · exact (prod_pos fun i _ => h.positive i X).le
      exact le_rfl
    have u := weighted_bit (h.edge k l) r nn j
    have g := u.trans (mul_le_mul_of_nonneg_right (h.rate k l)
      (sum_nonneg (fun X _ => nn X)))
    have kp : (k:ℝ) < m := by
      have e := h.edge k l
      unfold Edge at e
      exact_mod_cast (show k < m by omega)
    rw [mul_assoc] at g
    have y := le_of_mul_le_mul_left g (sub_pos.mpr kp)
    have e (X) : capital v A b δ (k+1) X =
        C X + δ*(f X*bit (v k) X-b*f X) := by
      unfold f C capital
      rw [prod_range_succ]
      unfold signal
      split_ifs <;> ring
    simp_rw [e]
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos h.d0.le
      (sub_nonpos.mpr y))).trans (ih (by omega))

theorem benefit (k : ℕ) (F : Family m)
    (u : (b+4*δ)*(F ∩ A k).card ≤ ThreeWise.degree (F ∩ A k) (v k)) :
    2*δ^2*(F ∩ A k).card ≤ ∑ X ∈ F, log (signal v A b δ k X) := by
  have e : (∑ X ∈ F, log (signal v A b δ k X)) =
      ∑ X ∈ F ∩ A k, log (1+δ*(bit (v k) X-b)) := by
    simp only [signal,apply_ite log,log_one,sum_ite_mem]
  rw [e]
  let B := F ∩ A k
  trans ∑ X ∈ B, (δ*(bit (v k) X-b)-2*δ^2)
  · have g : ∑ X ∈ B, bit (v k) X = ThreeWise.degree B (v k) := by
      simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,ThreeWise.degree]
    rw [sum_sub_distrib,← mul_sum,sum_sub_distrib,g,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    change (b+4*δ)*B.card ≤ (ThreeWise.degree B (v k):ℝ) at u
    change 2*δ^2*B.card ≤ _
    linarith only [mul_le_mul_of_nonneg_left u h.d0.le]
  apply sum_le_sum
  intro X _
  obtain ⟨f,g⟩ := h.range_bit (v k) X
  apply le_trans _ (log_lower (by linarith [h.d1] : -(1/2) ≤ δ*(bit (v k) X-b)))
  nlinarith

theorem information (F : Family m) (sub : F ⊆ layer j univ)
    (u : ∀ k < N, (b+4*δ)*(F ∩ A k).card ≤ ThreeWise.degree (F ∩ A k) (v k)) (B : ℝ) :
    2*δ^2*(∑ k ∈ range N, ((F ∩ A k).card:ℝ)) ≤
      exp (-B)*ThreeWise.bin m j+(B-1)*F.card := by
  rw [mul_sum]
  apply (sum_le_sum (fun k hk => h.benefit k F (u k (mem_range.mp hk)))).trans
  rw [sum_comm]
  let C := capital v A b δ N
  have pos (X) : 0 < C X := prod_pos fun i _ => h.positive i X
  have e : ∑ X ∈ F, C X ≤ ThreeWise.bin m j :=
    (sum_le_sum_of_subset_of_nonneg sub (fun X _ _ => (pos X).le)).trans (h.bound le_rfl)
  trans ∑ X ∈ F, (exp (-B)*C X+(B-1))
  · apply sum_le_sum
    intro X _
    have y := log_le_sub_one_of_pos (mul_pos (exp_pos (-B)) (pos X))
    rw [log_mul (exp_pos _).ne' (pos X).ne',log_exp] at y
    rw [← log_prod (fun i _ => (h.positive i X).ne')]
    change log (C X) ≤ _
    linarith
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm _ (B-1)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left e (exp_pos _).le) _
end Test
end CrossMany.Prefix
