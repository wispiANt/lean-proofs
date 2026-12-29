module
public import Critical.NormalEstimates
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real
namespace Critical.One
variable {r : ℕ} {p : Fin r → ℝ}

def rest (i j : Fin r) := (univ.erase i).erase j

theorem rest_sum {i j : Fin r} (h : i ≠ j) (f : Fin r → ℝ) :
    f i + (f j + ∑ a ∈ rest i j, f a) = ∑ a, f a := by
  rw [rest,add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),add_sum_erase _ _ (mem_univ _)]

theorem rest_prod {i j : Fin r} (h : i ≠ j) (f : Fin r → ℝ) :
    f i * (f j * ∏ a ∈ rest i j, f a) = ∏ a, f a := by
  rw [rest,mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),mul_prod_erase _ _ (mem_univ _)]

theorem rest_ne (hr : 3 ≤ r) (i j : Fin r) : (rest i j).Nonempty := by
  apply card_pos.mp
  unfold rest
  have d := card_le_card (show univ.erase i ⊆ insert j ((univ.erase i).erase j) from fun x hx => by by_cases h : x = j <;> simp [h,hx])
  have w := card_insert_le j ((univ.erase i).erase j)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at d
  omega

theorem pair (hp : Parameters p) {i j : Fin r} (e : i ≠ j) : 1-p i ≤ p j := by
  have a := (rest_sum e (fun a => 1-p a)).trans hp.critical
  linarith [sum_nonneg (s := rest i j) (fun a _ => (hp.omit a).1.le)]

theorem triangle (hp : Parameters p) {i j : Fin r} (e : i ≠ j) :
    σ (p i) ≤ σ (p j) + ∑ a ∈ rest i j, σ (p a) := by
  let S := univ.erase i
  have u : ∑ a ∈ S, (1-p a) = p i := by
    have d := (add_sum_erase univ (fun b => 1-p b) (mem_univ i)).trans hp.critical
    unfold S; linarith
  have z : σ (p i)^2 ≤ (∑ a ∈ S, σ (p a))^2 := by
    refine le_trans ?_ (sum_sq_le_sq_sum_of_nonneg fun a _ => (sigma_pos (hp.valid a)).le)
    rw [sigma_sq (hp.valid i),← u,sum_mul]
    apply sum_le_sum
    intro a ha
    rw [sigma_sq (hp.valid a),mul_comm,u]
    exact mul_le_mul_of_nonneg_right (pair hp (mem_erase.mp ha).1.symm) (hp.omit a).1.le
  rw [rest,add_sum_erase _ (fun j => σ (p j)) (mem_erase.mpr ⟨e.symm,mem_univ _⟩)]
  exact le_of_sq_le_sq z (sum_nonneg fun a _ => (sigma_pos (hp.valid a)).le)

theorem least_pair (hr : 3 ≤ r) (z : Fin r → ℝ) :
    ∃ i j, i ≠ j ∧ (∀ a, z i ≤ z a) ∧ ∀ a, a ≠ i → z j ≤ z a := by
  have : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨i,_,h⟩ := exists_min_image univ z univ_nonempty
  obtain ⟨j,g,l⟩ := exists_min_image (univ.erase i) z
    (card_pos.mp (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega))
  exact ⟨i,j,(mem_erase.mp g).1.symm,fun a => h a (mem_univ _),
    fun a ha => l a (mem_erase.mpr ⟨ha,mem_univ _⟩)⟩

theorem two_small (hp : Parameters p) (hr : 3 ≤ r) :
    G p < 1/4 ∧ (15/64 < G p → ∃ i j, i ≠ j ∧
      (∑ a ∈ rest i j, σ (p a)) < 8*(1/4-G p)*σ (p j)) := by
  obtain ⟨_,_,_,_,c,s,g,_⟩ := large p hp (t := r) le_rfl
  let z := fun i => c i / σ (p i)
  let y := fun i => Φ (z i)
  have l (i) : 0 < y i := (Phi_mem _).1
  have h (i) : y i < 1 := (Phi_mem _).2
  have u (i) := sigma_pos (hp.valid i)
  obtain ⟨i,j,e,b,d⟩ := least_pair hr z
  have c' (a) : σ (p a)*z a = c a := mul_div_cancel₀ _ (u a).ne'
  let S := ∑ a ∈ rest i j, σ (p a)
  have sp : 0 < S := sum_pos (fun a _ => u a) (rest_ne hr i j)
  have sum := rest_sum e (fun a => σ (p a)*z a)
  have tot : ∑ a, σ (p a)*z a = 0 := by simp_rw [c',s]
  rw [tot] at sum
  have tri : σ (p i) ≤ σ (p j) + S := triangle hp e
  have low (w : ℝ) (hw : ∀ a ∈ rest i j, w ≤ z a) :
      S*w ≤ ∑ a ∈ rest i j, σ (p a)*z a := by
    unfold S; rw [sum_mul]; exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hw a ha) (u a).le
  have ni : z i ≤ 0 := by
    by_contra! a
    exact (sum_pos (s := univ) (fun m _ => mul_pos (u m) (a.trans_le (b m))) ⟨i,mem_univ _⟩).ne' tot
  have jle : z j ≤ -z i := by
    by_contra! v
    have f := low (z j) (fun a ha => d a (mem_erase.mp (mem_erase.mp ha).2).1)
    linarith only [f,sum,mul_le_mul_of_nonpos_right tri ni,
      mul_lt_mul_of_pos_left v (add_pos (u j) sp)]
  have pr : y i * (y j * ∏ a ∈ rest i j, y a) = G p := (rest_prod e y).trans g
  have sm : y i * y j ≤ y i*(1-y i) := by
    have a := Phi_strict.monotone jle
    apply mul_le_mul_of_nonneg_left _ (l i).le
    unfold y; linarith [Phi_symm (z i)]
  have f : y i*(1-y i) ≤ 1/4 := by nlinarith [sq_nonneg (y i-1/2)]
  have gap : G p < y i*y j := by
    rw [← pr,← mul_assoc]
    obtain ⟨a,ha⟩ := rest_ne hr i j
    apply mul_lt_of_lt_one_right (mul_pos (l i) (l j))
    rw [← mul_prod_erase _ _ ha]
    exact (mul_le_of_le_one_right (l a).le (prod_le_one₀ (fun m _ => (l m).le)
      (fun m _ => (h m).le))).trans_lt (h a)
  refine ⟨gap.trans_le (sm.trans f),fun high => ⟨i,j,e,?_⟩⟩
  have yi : 3/8 < y i := by nlinarith [high.trans (gap.trans_le sm)]
  have zi := Phi_strict.lt_iff_lt.mp (Phi_low.trans yi)
  have big (a) (ha : a ∈ rest i j) : 7/5 ≤ z a := by
    apply Phi_strict.le_iff_le.mp
    apply Phi_high.le.trans
    have g' : G p ≤ (1/4)*y a := by
      rw [← pr,← mul_assoc,← mul_prod_erase _ _ ha]
      exact mul_le_mul (sm.trans f) (mul_le_of_le_one_right (l a).le
        (prod_le_one₀ (fun m _ => (l m).le) (fun m _ => (h m).le)))
        (mul_nonneg (l a).le (prod_nonneg (fun m _ => (l m).le))) (by norm_num)
    change _ ≤ y a; linarith
  have v : S ≤ (-z i-z j)*σ (p j) := by
    linarith only [low _ big,sum,mul_le_mul_of_nonpos_right tri ni,mul_lt_mul_of_pos_left zi sp]
  have a := Phi_gap (zi.le.trans (b j)) (by linarith : -z i ≤ 2/5) jle
  have m : -z i-z j < 8*(1/4-G p) := by
    have w : (1/8)*(-z i-z j) ≤ y i * (Φ (-z i)-y j) := by
      have t := mul_le_mul_of_nonneg_left a (l i).le
      change y i * _ ≤ y i * (Φ (-z i)-y j) at t
      rw [← mul_assoc] at t
      exact (mul_le_mul_of_nonneg_right (by linarith : 1/8 ≤ y i*(9/25)) (sub_nonneg.mpr jle)).trans t
    have eq : Φ (-z i) = 1-y i := by unfold y; linarith [Phi_symm (z i)]
    rw [eq] at w
    linarith only [gap,w,f]
  exact v.trans_lt (mul_lt_mul_of_pos_right m (u j))
end Critical.One
