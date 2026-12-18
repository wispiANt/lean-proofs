module

public import Strong.Sections

@[expose] public section

open EF Finset
noncomputable section
namespace Tokushige
variable {n t : ℕ} {p : ℝ}

def diffMass (p : ℝ) (x : Fin (n+1)) (A : Family (n+1)) :=
  μ p (hi x A) - μ p (lo x A)

def Small (p : ℝ) (t : ℕ) (x : Fin (n+1)) (F : Fin 3 → Family (n+1)) :=
  ∀ i, diffMass p x (F i) ≤ μ p (F i) * (p^(t+3)/4)

theorem factor (u : Fin 3 → ℝ) {m : ℝ} (nn : ∀ i, 0 ≤ u i) (le : ∀ i, u i ≤ m)
    (j : Fin 3) : (∏ i, u i) ≤ u j * m^2 := by
  rw [← mul_prod_erase _ _ (mem_univ j)]
  apply mul_le_mul_of_nonneg_left _ (nn j)
  have h := prod_le_prod₀ (s := univ.erase j) (fun i _ => nn i) (fun i _ => le i)
  simpa [card_erase_of_mem] using h

theorem row_pos (hp : 0 < p) (hu : p ≤ 1/2) (F : Fin 3 → Family n) (j : Fin 3) :
    (∏ i, μ p (F i)) ≤ μ p (F j) := by
  simpa using factor _ (fun i => mass_nn hp hu (F i)) (fun i => mass_le hp hu (F i)) j

theorem gain {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (hu : p ≤ 1/2) :
    1 ≤ (1-p*d)*(1+(1-p)*d)^2 := by
  have a : 1-d/2 ≤ 1-p*d := by nlinarith
  have b : 1+d/2 ≤ 1+(1-p)*d := by nlinarith
  have c : 0 ≤ 1-d/2-(d/2)^2 := by nlinarith
  have e : 1 ≤ (1-d/2)*(1+d/2)^2 := by nlinarith [mul_nonneg hd c]
  exact e.trans (mul_le_mul a (pow_le_pow_left₀ (by linarith) b 2)
    (sq_nonneg _) (by linarith))

theorem improve (_ht : 4 ≤ t) (hp : 0 < p) (hu : p ≤ 1/2)
    (x : Fin (n+1)) {F : Fin 3 → Family (n+1)} (up : ∀ i, Up (F i))
    (pos : 0 < ∏ i, μ p (F i)) (sm : Small p t x F) :
    ∃ j, (∏ i, μ p (F i)) ≤ ∏ i, μ p (chooseRows x F j i) := by
  let M := fun i => μ p (F i)
  let d := fun i => diffMass p x (F i) / M i
  have hm (i) : 0 < M i := pos.trans_le (row_pos hp hu F i)
  obtain ⟨j,_,hj⟩ := exists_min_image univ d univ_nonempty
  refine ⟨j,?_⟩
  have hd : 0 ≤ d j := div_nonneg
    (sub_nonneg.mpr (mono_mass hp hu (nested x (up j)))) (hm j).le
  have hd' : d j ≤ 1 := by
    apply (div_le_iff₀ (hm j)).mpr
    have h : p^(t+3) ≤ 1 := pow_le_one₀ hp.le (by linarith)
    exact (sm j).trans (by rw [one_mul]; exact mul_le_of_le_one_right (hm j).le (by linarith))
  let R := fun i : Fin 3 => if i = j then 1-p*d j else 1+(1-p)*d j
  have rpos (i) : 0 ≤ R i := by
    unfold R
    split <;> nlinarith
  have r (i) : M i * R i ≤ μ p (chooseRows x F j i) := by
    have eq : M i = (1-p)*μ p (lo x (F i)) + p*μ p (hi x (F i)) := mix p x _
    have low : d j * M i ≤ diffMass p x (F i) := (le_div_iff₀ (hm i)).mp (hj i (mem_univ _))
    unfold R chooseRows
    by_cases e : i = j
    · subst i
      simp only [if_true]
      have he : d j * M j = diffMass p x (F j) := div_mul_cancel₀ _ (hm j).ne'
      unfold diffMass at he
      linarith only [eq,congrArg (fun z => p*z) he]
    simp only [if_neg e]
    unfold diffMass at low
    linarith only [eq,mul_le_mul_of_nonneg_left low (show 0 ≤ 1-p by linarith)]
  have rg : 1 ≤ ∏ i, R i := by
    rw [← mul_prod_erase _ _ (mem_univ j)]
    have e : (∏ i ∈ univ.erase j, R i) = ∏ _i ∈ (univ.erase j), (1+(1-p)*d j) :=
      prod_congr rfl fun i h => if_neg (mem_erase.mp h).1
    rw [e,prod_const,card_erase_of_mem (mem_univ _)]
    simpa [R] using gain hd hd' hu
  apply (le_mul_of_one_le_right pos.le rg).trans
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (hm i).le (rpos i)) (fun i _ => r i)

theorem restore (ht : 4 ≤ t) (hp : 0 < p) (hu : p ≤ p₀ t)
    (x : Fin (n+1)) {F : Fin 3 → Family (n+1)} (up : ∀ i, Up (F i))
    (hf : Cross t F) (sm : Small p t x F) (j : Fin 3)
    (near : (p^t)^3 - (p^t)^2 * (p^(t+3)/4) < ∏ i, μ p (chooseRows x F j i))
    (inside : Inside t p (chooseRows x F j)) : Inside t p F := by
  obtain ⟨C,a,ha,hs⟩ := inside
  have hh := hu.trans (half ht)
  have em := model_mass ht hp hu ha
  let G := chooseRows x F j
  have sub (i) : lo x (F i) ⊆ G i := by
    unfold G chooseRows
    split
    · exact Subset.rfl
    exact nested x (up i)
  have close (i) : μ p (omissions C a) - μ p (lo x (F i)) < p^(t+3)/2 := by
    have h := near.trans_le (factor (fun l => μ p (G l)) (fun l => mass_nn hp hh _)
      (fun l => (mono_mass hp hh (hs l)).trans em.le) i)
    have gap : p^t - μ p (G i) < p^(t+3)/4 := by
      apply lt_of_mul_lt_mul_left _ (sq_nonneg (p^t))
      linarith only [h]
    have loss : μ p (G i) - μ p (lo x (F i)) ≤ p^(t+3)/4 := by
      have d := (sm i).trans (mul_le_of_le_one_left (by positivity) (mass_le hp hh (F i)))
      unfold G chooseRows
      split
      · rw [sub_self]; positivity
      exact d
    rw [em]
    linarith
  refine ⟨lift x C,a,by simpa [Allowed] using ha,?_⟩
  intro i X hx
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
    simp [card_erase_of_mem])
  have m := other_rows hf x (Ne.symm (mem_erase.mp hb).1) (Ne.symm (mem_erase.mp hc).1) hbc hx
  have h := outsider ht hp hh ha ((sub b).trans (hs b)) ((sub c).trans (hs c))
    (by linarith only [close b,close c]) m
  have e : lift x C \ X = lift x (C \ proj x X) := by
    ext z
    by_cases he : z = x
    · simp [he]
    obtain ⟨y,rfl⟩ := Fin.exists_succAbove_eq he
    simp
  simpa [omissions,e] using (show (lift x C \ X).card ≤ a by
    rw [e,lift_size]; exact (mem_filter.mp h).2)
end Tokushige
