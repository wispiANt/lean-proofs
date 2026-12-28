module

public import Joined.Recover.StarExtraRows
public import Joined.Recover.StarMonotone

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- The zero- and one-exception portions of the benchmark star. -/
theorem star_choose_increment (P b d : ℕ) (hd : 1 ≤ d) :
    P.choose d + b * P.choose (d-1) ≤ (P+b).choose d := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hm : P.choose (d-1) ≤ (P+b).choose (d-1) :=
      Nat.choose_le_choose _ (by omega)
    have hd0 : d-1+1=d := by omega
    have hp : (P+b+1).choose d = (P+b).choose (d-1)+(P+b).choose d := by
      simpa only [hd0] using Nat.choose_succ_succ' (P+b) (d-1)
    calc
      _ = P.choose d + b*P.choose (d-1) + P.choose (d-1) := by rw [Nat.succ_mul]; omega
      _ ≤ (P+b).choose d + (P+b).choose (d-1) := Nat.add_le_add ih hm
      _ = _ := by rw [Nat.add_comm ((P+b).choose d), ← hp, Nat.add_assoc]

/-- The benchmark star is larger than the zero-rank population by at
least the factor 1+b/r. -/
theorem star_benchmark (P b d r : ℕ) (hd : 1 ≤ d) (hdP : d ≤ P) (hP : P ≤ r*d) :
    (1 + (b : ℝ)/r) * P.choose d ≤ ((P+b).choose d : ℝ) := by
  have hr : 0 < r := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hP; omega
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hd0 : d-1+1=d := by omega
  have hP0 : P-(d-1) = P-d+1 := by omega
  have hid := Nat.choose_succ_right_eq P (d-1)
  rw [hd0,hP0] at hid
  have hidR : (P.choose d : ℝ) * d = (P.choose (d-1) : ℝ) * (P-d+1 : ℕ) := by
    exact_mod_cast hid
  have hden : (P-d+1 : ℕ) ≤ r*d := by omega
  have hden' : ((P-d+1 : ℕ) : ℝ) ≤ (r : ℝ)*d := by exact_mod_cast hden
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlink : (P.choose d : ℝ)/(r : ℝ) ≤ P.choose (d-1) := by
    rw [div_le_iff₀ hr']
    apply (mul_le_mul_iff_of_pos_right hd').mp
    calc
      (P.choose d : ℝ)*d = _ := hidR
      _ ≤ (P.choose (d-1) : ℝ) * ((r : ℝ)*d) :=
        mul_le_mul_of_nonneg_left hden' (by positivity)
      _ = _ := by ring
  have hbcast : (P.choose d : ℝ) + b * P.choose (d-1) ≤ (P+b).choose d := by
    exact_mod_cast star_choose_increment P b d hd
  calc
    _ = (P.choose d : ℝ) + b*(P.choose d / (r : ℝ)) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hlink (Nat.cast_nonneg b)) _
    _ ≤ _ := hbcast

/-- The finite counting inputs for (8.1), normalized against the zero-rank
population. The bound uses the actual passing count on the whole universe. -/
theorem star_counting_lower {I O : Finset ℕ} {d r b : ℕ} (hd : 0 < d)
    (hI : I.Nonempty) (hO : d < O.card) (hOr : O.card ≤ r*d)
    (hIO : Disjoint I O) (cap : ℝ)
    (hcap : (I.card : ℝ)*d/(O.card-d) ≤ cap) (G : Finset ℕ → Prop)
    (hshift : ∀ A ⊆ I, ∀ B ⊆ O, ∀ x ∈ A, ∀ y ∈ O \ B,
      G (A ∪ B) → G (A.erase x ∪ insert y B))
    (hlarge : ((O.card+b).choose d : ℝ) ≤
      ∑ X ∈ (I ∪ O).powersetCard d, passRow G X) :
    let β := avg I 1 (fun A => avg O (d-1) (fun B => passRow G (A ∪ B)))
    let δ := avg O d (ms (fun _ : Unit => G) ())
    Real.exp (-cap) * ((b : ℝ)/r + δ) ≤ β := by
  classical
  dsimp only
  let β := avg I 1 (fun A => avg O (d-1) (fun B => passRow G (A ∪ B)))
  let δ := avg O d (ms (fun _ : Unit => G) ())
  have hβ : 0 ≤ β := avg_nonneg fun A _ _ => avg_nonneg fun B _ _ => by
    by_cases h : G (A ∪ B) <;> simp [passRow,h]
  have h0 : avg O d (passRow G) = 1-δ := avg_passRow_compl hO.le G
  have hh := star_extra_row_count hd hI hO hIO G hshift
  change _ ≤ _ + β * _ * _ at hh
  rw [h0] at hh
  change Real.exp (-cap) * ((b : ℝ)/r + δ) ≤ β
  apply extra_density_lower (choose_pos' hO.le)
    ((star_benchmark O.card b d r (by omega) hO.le hOr).trans hlarge)
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcap)
    (show 0 ≤ β * (O.card.choose d : ℝ) by positivity)
  exact hh.trans (by nlinarith only [he])

end Window.Recover
