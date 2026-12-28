module

public import StarProof.LargeK.Statement
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace StarProofLargeK
open UniformCross (fullStar)
variable {n k : ℕ}

theorem mem_star {T X : Finset (Fin n)} : X ∈ fullStar k T ↔ X.card = k ∧ T ⊆ X := by simp [fullStar]

theorem card_star {T : Finset (Fin n)} (h : T.card ≤ k) :
    (fullStar k T).card = (n - T.card).choose (k - T.card) := by
  have hTc : Tᶜ.card = n - T.card := by rw [card_compl, Fintype.card_fin]
  rw [← hTc, ← card_powersetCard]
  refine card_nbij' (fun X => X \ T) (fun Y => Y ∪ T) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨h1, h2⟩ := mem_star.mp (mem_coe.mp hX)
    exact mem_coe.mpr (mem_powersetCard.mpr ⟨fun z hz => mem_compl.mpr (mem_sdiff.mp hz).2,
      show (X \ T).card = _ by rw [card_sdiff_of_subset h2, h1]⟩)
  · intro Y hY
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp (mem_coe.mp hY)
    refine mem_coe.mpr (mem_star.mpr ⟨?_, subset_union_right⟩)
    have hd : Disjoint Y T := disjoint_left.mpr fun x hx => mem_compl.mp (h1 hx)
    show (Y ∪ T).card = k
    rw [card_union_of_disjoint hd, h2]; omega
  · intro X hX
    exact sdiff_union_of_subset (mem_star.mp (mem_coe.mp hX)).2
  · intro Y hY
    obtain ⟨h1, -⟩ := mem_powersetCard.mp (mem_coe.mp hY)
    have hd : Disjoint Y T := disjoint_left.mpr fun x hx => mem_compl.mp (h1 hx)
    exact union_sdiff_cancel_right hd

/-- `C(n,k) ≤ (1+w)^t C(n-t,k-t)` with `w = d/(k-t+1)`; here `k = a + t`, `n = a + t + d`. -/
theorem choose_le_pow (a d t : ℕ) (w : ℝ) (hw : w = d/((a:ℝ)+1)) :
    ((a+t+d).choose (a+t) : ℝ) ≤ (1+w)^t * (a+d).choose a := by
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : ((a+t+d+1).choose (a+t+1) : ℝ) * (a+t+1) = (a+t+d+1) * (a+t+d).choose (a+t) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (a+t+d) (a+t)).symm
    have h2 : (a:ℝ)+t+d+1 ≤ (1+w)*(a+t+1) := by
      have : (d:ℝ) ≤ w*(a+t+1) := by
        rw [hw, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        gcongr; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
      linarith
    have h3 : ((a+t+d+1).choose (a+t+1) : ℝ) ≤ (1+w) * (a+t+d).choose (a+t) := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < a+t+1 by positivity)
      rw [h1, mul_right_comm]
      gcongr
    rw [show a+(t+1)+d = a+t+d+1 by omega, show a+(t+1) = a+t+1 by omega]
    refine h3.trans ?_
    rw [pow_succ', mul_assoc]
    gcongr

/-- Successive star sizes: `C(n-i-1,k-i-1) (n-i) = C(n-i,k-i) (k-i)`. -/
theorem star_succ {i : ℕ} (hik : i < k) (hkn : k ≤ n) :
    ((n-(i+1)).choose (k-(i+1)) : ℝ) * ((n:ℝ)-i) = (n-i).choose (k-i) * ((k:ℝ)-i) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = i+1+a := ⟨k-(i+1), by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = i+1+a+b := ⟨n-(i+1+a), by omega⟩
  rw [show i+1+a+b-(i+1) = a+b by omega, show i+1+a-(i+1) = a by omega,
    show i+1+a+b-i = a+b+1 by omega, show i+1+a-i = a+1 by omega]
  have := Nat.add_one_mul_choose_eq (a+b) a
  have h : ((a:ℝ)+b+1) * (a+b).choose a = (a+b+1).choose (a+1) * (a+1) := by exact_mod_cast this
  push_cast
  linarith

/-- The estimate of Lemma 2 for a stuck set of size `r - m`, `m ≥ 1`. -/
theorem stuck_lt {r t m : ℕ} (hm : 1 ≤ m) (hr : t + m < r) (htk : t + m ≤ k) (hkn : k < n) :
    (n-(t+m)).choose (k-(t+m)) ^ (r-m) * n.choose k ^ m < (n-t).choose (k-t) ^ r := by
  let R : ℕ → ℝ := fun i => (n-i).choose (k-i)
  have hkt : (t:ℝ)+1 ≤ k := by exact_mod_cast (by omega : t+1 ≤ k)
  have hnk : (k:ℝ) + 1 ≤ n := by exact_mod_cast hkn
  set y : ℝ := ((k:ℝ)-t)/((n:ℝ)-t) with hy
  have hnt : 0 < (n:ℝ)-t := by linarith
  have hy0 : 0 < y := div_pos (by linarith) hnt
  have hy1 : y < 1 := by rw [hy, div_lt_one hnt]; linarith
  have hyt : y * ((n:ℝ)-t) = k-t := by rw [hy]; field_simp
  have hR0 (i) : 0 ≤ R i := by positivity
  have hS : 0 < R t := by
    change (0:ℝ) < ((n-t).choose (k-t) : ℕ)
    exact_mod_cast Nat.choose_pos (by omega : k-t ≤ n-t)
  -- below `t`
  have h1 : ∀ i ≤ t, y^i * R 0 ≤ R i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      have h3 := star_succ (n := n) (k := k) (i := i) (by omega) hkn.le
      have hit : (i:ℝ) ≤ t := by exact_mod_cast (by omega : i ≤ t)
      have h4 : y * ((n:ℝ)-i) ≤ k-i := by
        have := mul_le_mul_of_nonneg_right hy1.le (sub_nonneg.mpr hit)
        linarith
      have h5 : y * R i ≤ R (i+1) := by
        refine le_of_mul_le_mul_right ?_ (show 0 < (n:ℝ)-i by linarith)
        change _ ≤ ((n-(i+1)).choose (k-(i+1)) : ℝ) * ((n:ℝ)-i)
        rw [h3]
        calc y * R i * ((n:ℝ)-i) = R i * (y*((n:ℝ)-i)) := by ring
          _ ≤ R i * (k-i) := mul_le_mul_of_nonneg_left h4 (hR0 i)
      calc y^(i+1) * R 0 = y * (y^i * R 0) := by ring
        _ ≤ y * R i := by gcongr
        _ ≤ _ := h5
  -- above `t`
  have h2 : ∀ i, t + i ≤ k → R (t+i) ≤ y^i * R t := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      have h3 := star_succ (n := n) (k := k) (i := t+i) (by omega) hkn.le
      have hik : ((t+i:ℕ):ℝ) + 1 ≤ k := by exact_mod_cast hi
      push_cast at h3 hik
      have h4 : (k:ℝ)-(t+i) ≤ y * ((n:ℝ)-(t+i)) := by
        have := mul_le_mul_of_nonneg_right hy1.le (Nat.cast_nonneg i : (0:ℝ) ≤ i)
        linarith
      have h5 : R (t+(i+1)) ≤ y * R (t+i) := by
        refine le_of_mul_le_mul_right ?_ (show 0 < (n:ℝ)-(t+i) by linarith)
        change ((n-(t+i+1)).choose (k-(t+i+1)) : ℝ) * ((n:ℝ)-(t+i)) ≤ _
        rw [h3]
        calc R (t+i) * ((k:ℝ)-(t+i)) ≤ R (t+i) * (y * ((n:ℝ)-(t+i))) :=
              mul_le_mul_of_nonneg_left h4 (hR0 _)
          _ = _ := by ring
      calc R (t+(i+1)) ≤ y * R (t+i) := h5
        _ ≤ y * (y^i * R t) := by gcongr
        _ = _ := by ring
  have h3 := h1 t le_rfl
  have h4 := h2 m htk
  obtain ⟨j, hj⟩ : ∃ j, r - m = t + j := ⟨r-m-t, by omega⟩
  have hj0 : j ≠ 0 := by omega
  have key : R (t+m) ^ (r-m) * R 0 ^ m < R t ^ r := by
    refine lt_of_mul_lt_mul_left ?_ (pow_nonneg hy0.le (t*m))
    calc y^(t*m) * (R (t+m) ^ (r-m) * R 0 ^ m) = R (t+m)^(r-m) * (y^t * R 0)^m := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (y^m * R t)^(r-m) * (R t)^m := by
          gcongr
      _ = y^(t*m) * (y^(m*j) * R t ^ r) := by
          rw [mul_pow, ← pow_mul, hj, show r = t+j+m by omega, pow_add (R t) (t+j) m]; ring
      _ < y^(t*m) * (1 * R t ^ r) := by
          gcongr
          exact pow_lt_one₀ hy0.le hy1 (by positivity)
      _ = _ := by rw [one_mul]
  have e : R 0 = n.choose k := by simp [R]
  rw [e] at key
  change ((n-(t+m)).choose (k-(t+m)) : ℝ) ^ (r-m) * (n.choose k : ℝ) ^ m <
    ((n-t).choose (k-t) : ℝ) ^ r at key
  exact_mod_cast key

end StarProofLargeK
