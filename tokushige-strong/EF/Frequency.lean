module

public import EF.Induction
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace EF

private theorem scale_growth {r : ℕ} (hr : 4 ≤ r) : 8*(r : ℝ) ≤ 2^(r+1 : ℕ) := by
  induction r,hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have : (4:ℝ) ≤ r := by exact_mod_cast hr
    rw [pow_succ]
    push_cast
    linarith

/-- Frequency bound without calculus. In the induction step first transfer the
inequality to the preceding multiplicity. Use Bernoulli twice, first
with the inherited bound, then with the improved one. -/
theorem small_root {p : ℝ} (hp : 0 ≤ p) (hh : p < 1/2)
    {r : ℕ} (hr : 4 ≤ r) (h : 2^r*p*(1-p)^(r-1) ≤ 1) :
    3 * 2^(r-2) * p < 1 := by
  induction r,hr using Nat.le_induction with
  | base =>
    by_contra! hb
    norm_num at hb h
    let z := 1 - 2*p
    have hz : 0 < z := by unfold z; linarith
    have hz' : z ≤ 5/6 := by unfold z; linarith
    have sq := pow_le_pow_left₀ hz.le hz' 2
    have cb := pow_le_pow_left₀ hz.le hz' 3
    have he : 0 < z*(2-2*z^2-z^3) := mul_pos hz (by linarith)
    unfold z at he
    linarith
  | succ r hr ih =>
    have hpow : 2^r*p*(1-p)^(r-1) ≤ 1 := by
      calc
        _ ≤ 2^r*p*(1-p)^(r-1) * (2*(1-p)) :=
          le_mul_of_one_le_right (by have : 0 ≤ 1-p := (by linarith); positivity) (by linarith)
        _ = 2^(r+1)*p*(1-p)^(r+1-1) := by
          rw [pow_succ,Nat.add_sub_cancel]
          conv_rhs => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega),pow_succ]
          ring
        _ ≤ 1 := h
    have s := ih hpow
    let q := (2:ℝ)^(r+1) * p
    have eq : q = 8 * 2^(r-2)*p := by
      unfold q
      rw [show r+1 = r-2+3 by omega,pow_add]
      ring
    have hl : 8*((r:ℝ)*p) ≤ q := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_growth hr) hp
    have h1 : 1-(r:ℝ)*p ≤ (1-p)^r := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -p) (by linarith) r
    have pq : 0 ≤ q := by unfold q; positivity
    rw [Nat.add_sub_cancel] at h
    change q*(1-p)^r ≤ 1 at h
    have h2 : q*(2/3) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : (2:ℝ)/3 ≤ (1-p)^r) pq).trans h
    have h3 : q*(13/16) ≤ 1 := (mul_le_mul_of_nonneg_left (by linarith : (13:ℝ)/16 ≤ (1-p)^r) pq).trans h
    rw [show r+1-2 = r-2+1 by omega,pow_succ]
    linarith

variable {n r t : ℕ}
noncomputable def freq (F : Family (n+1)) : ℝ := ((present F).card : ℝ) / F.card

theorem section_frequency {G : Fin r → Family (n+1)}
    (ht : t ≤ n) (ih : Upper r n t) (hu : UnionBound (n+1-t) G)
    (hbig : M r (n+1) t ≤ ∏ i, (G i).card) (hn : ∀ i, (G i).Nonempty)
    (j : Fin r) (hj : ∀ i, freq (G i) ≤ freq (G j)) :
    2^r * freq (G j) * (1 - freq (G j))^(r-1) ≤ 1 := by
  have pos (i) : 0 < ((G i).card : ℝ) := by exact_mod_cast card_pos.mpr (hn i)
  let q := fun i => if i = j then freq (G j) else 1 - freq (G j)
  have bound (i) (_ : i ∈ univ) : q i * ((G i).card : ℝ) ≤ (slice G j i).card := by
    by_cases hi : i = j
    · subst i
      simp [q,slice,freq,div_mul_cancel₀ _ (pos j).ne']
    have he : ((G i).card : ℝ) = (absent (G i)).card + ((present (G i)).card : ℝ) := by
      exact_mod_cast section_card (G i)
    have hv := mul_le_mul_of_nonneg_right (hj i) (pos i).le
    have hm : freq (G i) * (G i).card = ((present (G i)).card : ℝ) :=
      div_mul_cancel₀ _ (pos i).ne'
    simp only [q,slice,if_neg hi]
    linarith
  have hnn : 0 ≤ freq (G j) := by unfold freq; positivity
  have hle : freq (G j) ≤ 1 := by
    apply (div_le_iff₀ (pos j)).mpr
    rw [one_mul]
    exact_mod_cast (show (present (G j)).card ≤ (G j).card by
      have := section_card (G j); omega)
  have hprod := prod_le_prod₀ (s := univ) (f := fun i => q i * ((G i).card : ℝ))
    (fun i _ => mul_nonneg (by unfold q; split; exact hnn; exact sub_nonneg.mpr hle) (pos i).le) bound
  have hh : (∏ i, 2 * ((slice G j i).card : ℝ)) ≤ ∏ i, ((G i).card : ℝ) := by
    exact_mod_cast slice_bound ht ih hu hbig j
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  rw [prod_mul_distrib] at hprod
  have eq : (∏ i, q i) = freq (G j) * (1-freq (G j))^(r-1) := by
    rw [← mul_prod_erase _ q (mem_univ j)]
    have he : (∏ i ∈ univ.erase j, q i) = ∏ _i ∈ univ.erase j, (1-freq (G j)) := by
      exact prod_congr rfl fun i hi => if_neg (show i ≠ j from (mem_erase.mp hi).1)
    rw [he,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp [q]
  rw [eq] at hprod
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) fun i _ => pos i)
  rw [one_mul]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hprod
    (show (0:ℝ) ≤ 2^r by positivity)).trans hh

/-- A large tuple either has a common-block cover or every last frequency
is strictly below the small-root cutoff. -/
theorem cover_or_small (hr : 4 ≤ r) (ht : t ≤ n) (ih : CoverGoal r n t)
    {G : Fin r → Family (n+1)} (hu : UnionBound (n+1-t) G)
    (hn : ∀ i, (G i).Nonempty) (hd : ∀ i, Downward (G i))
    (hbig : M r (n+1) t ≤ ∏ i, (G i).card) :
    HasCover t G ∨ ∀ i, 3 * 2^(r-2) * freq (G i) < 1 := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => freq (G i))
    ⟨⟨0,by omega⟩,mem_univ _⟩
  by_cases h : (absent (G j)).card ≤ (present (G j)).card
  · exact Or.inl (free_induction (by omega) ht ih hu hn hd hbig j h)
  right
  have hs := section_frequency ht (ih.upper (by omega)) hu hbig hn j (fun i => hj i (mem_univ _))
  have hh : freq (G j) < 1/2 := by
    have pos : 0 < ((G j).card : ℝ) := by exact_mod_cast card_pos.mpr (hn j)
    apply (div_lt_iff₀ pos).mpr
    have lt : 2*((present (G j)).card : ℝ) < (G j).card := by
      exact_mod_cast (show 2*(present (G j)).card < (G j).card by rw [section_card];omega)
    linarith
  intro i
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hj i (mem_univ _)) (by positivity))
    (small_root (by unfold freq;positivity) hh hr hs)
end EF
