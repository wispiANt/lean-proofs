module

public import FixedProof.LargeT.Weights
public import FixedProof.LargeT.Params
public import FixedProof.LargeT.Atoms

@[expose] public section

open Finset
namespace LargeT

/-- number of labels of `A` below `j` -/
def sz (j : ℕ) (A : Finset ℕ) : ℕ := (A ∩ range j).card

/-- the `d`-subsets of `[n]` -/
def Cn (n d : ℕ) : Finset (Finset ℕ) := (range n).powersetCard d

/-- probability `a` below `v`, `b` from `v` on -/
noncomputable def pv (a b : ℝ) (v x : ℕ) : ℝ := if x < v then a else b

/-- the weighted sum over one row, normalised by `√(n+1)` -/
noncomputable def rowE (n d : ℕ) (a b : ℝ) (v : ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  √((n:ℝ) + 1) * ∑ A ∈ Cn n d, pw (range n) (pv a b v) A * f A

/-- the normalising constant of Lemma 2, divided by `√(n+1)` -/
noncomputable def unit (n t d : ℕ) (ρ b : ℝ) : ℝ :=
  Real.exp (-(Real.log ρ * t)) / (b ^ d * (1 - b) ^ (n - d) * √((n:ℝ) + 1))

variable {r : ℕ} {c : ℝ} {n t d v j : ℕ} {ρ a b w : ℝ} {A : Finset ℕ}

theorem sz_mono {i j : ℕ} (h : i ≤ j) (A : Finset ℕ) : sz i A ≤ sz j A :=
  card_le_card (inter_subset_inter_left (range_subset_range.mpr h))

theorem sz_le (j : ℕ) (A : Finset ℕ) : sz j A ≤ j := by
  have := card_le_card (inter_subset_right : A ∩ range j ⊆ range j)
  rwa [card_range] at this

theorem sz_add {i j : ℕ} (h : i ≤ j) (A : Finset ℕ) : sz j A = sz i A + (A ∩ Ico i j).card := by
  unfold sz
  rw [← card_union_of_disjoint, ← inter_union_distrib_left]
  · congr 2; ext x; simp only [mem_range, mem_union, mem_Ico]; omega
  · refine Disjoint.mono inter_subset_right inter_subset_right (disjoint_left.mpr fun x h1 h2 => ?_)
    have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega

theorem sz_le_add {i j : ℕ} (h : i ≤ j) (A : Finset ℕ) : sz j A ≤ sz i A + (j - i) := by
  rw [sz_add h]
  have := card_le_card (inter_subset_right : A ∩ Ico i j ⊆ Ico i j)
  rw [Nat.card_Ico] at this; omega

theorem mem_Cn : A ∈ Cn n d ↔ A ⊆ range n ∧ A.card = d := mem_powersetCard

theorem sz_top (h : A ∈ Cn n d) : sz n A = d := by
  obtain ⟨h1, h2⟩ := mem_Cn.mp h
  rw [sz, inter_eq_left.mpr h1, h2]

theorem sz_le_card (h : A ∈ Cn n d) : sz j A ≤ d := by
  rw [← (mem_Cn.mp h).2]; exact card_le_card inter_subset_left

theorem range_split (h : v ≤ n) : range n = range v ∪ Ico v n := by
  ext x; simp only [mem_range, mem_union, mem_Ico]; omega

theorem range_disj (v n : ℕ) : Disjoint (range v) (Ico v n) :=
  disjoint_left.mpr fun x h1 h2 => by have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega

namespace Par
variable (P : Par r c n t d ρ a b w)
include P

theorem b0 : 0 < b := lt_of_lt_of_le P.c0 P.bc
theorem b1 : b < 1 := by linarith [P.bhi, P.c0]
theorem pv01 (v x : ℕ) : 0 ≤ pv a b v x ∧ pv a b v x ≤ 1 := by
  have := P.a0; have := P.b0; have := P.b1; have := P.ab
  unfold pv; split <;> constructor <;> linarith

theorem beta_pos : 0 < b ^ d * (1 - b) ^ (n - d) := by
  have := P.b0; have := P.b1
  have : 0 < 1 - b := by linarith
  positivity

theorem unit_pos : 0 < unit n t d ρ b := by
  have := P.beta_pos
  unfold unit; positivity

theorem rowE_nonneg (v : ℕ) {f : Finset ℕ → ℝ} (hf : ∀ A, 0 ≤ f A) : 0 ≤ rowE n d a b v f :=
  mul_nonneg (Real.sqrt_nonneg _) (sum_nonneg fun A _ => mul_nonneg (pw_nonneg (fun x _ => P.pv01 v x) _) (hf A))

/-- **Lemma 2**, for one set -/
theorem tilt (hv : v ≤ n) (hA : A ∈ Cn n d) :
    pw (range n) (pv a b v) A * Real.exp (Real.log ρ * (r * sz v A - v)) = b ^ d * (1 - b) ^ (n - d) := by
  obtain ⟨hA1, hA2⟩ := mem_Cn.mp hA
  have hρ : 0 < ρ := by linarith [P.rho1]
  have h1b : 0 < 1 - b := by linarith [P.b1]
  set s := sz v A with hs
  have hd : s + (A ∩ Ico v n).card = d := by rw [← sz_add hv, sz_top hA]
  have hsv := sz_le v A
  have ho : (A ∩ Ico v n).card ≤ n - v := by
    have := card_le_card (inter_subset_right : A ∩ Ico v n ⊆ Ico v n)
    rwa [Nat.card_Ico] at this
  set o := (A ∩ Ico v n).card with hoo
  have e1 : pw (range n) (pv a b v) A = (a ^ s * (1 - a) ^ (v - s)) * (b ^ o * (1 - b) ^ (n - v - o)) := by
    rw [range_split hv, pw_union (range_disj v n),
      pw_const (q := a) (fun x hx => by simp [pv, mem_range.mp hx]) inter_subset_right,
      pw_const (q := b) (fun x hx => by simp [pv, (mem_Ico.mp hx).1]) inter_subset_right,
      card_range, Nat.card_Ico]
    rfl
  have e2 : Real.exp (Real.log ρ * (r * s - v)) = (ρ ^ r) ^ s / ρ ^ v := by
    rw [mul_sub, Real.exp_sub, ← pow_mul]
    congr 1
    · rw [← Real.exp_log hρ, ← Real.exp_nat_mul, Real.log_exp]; push_cast; ring_nf
    · rw [mul_comm, Real.exp_nat_mul, Real.exp_log hρ]
  rw [e1, e2, mul_div_assoc', div_eq_iff (by positivity)]
  refine mul_right_cancel₀ (pow_pos h1b s).ne' ?_
  have x1 : (b * (1 - a)) ^ s = (ρ ^ r * (a * (1 - b))) ^ s := by rw [P.ratio]
  have x2 : (1 - a) ^ v = (ρ * (1 - b)) ^ v := by rw [P.top]
  have y1 : (1 - a) ^ v = (1 - a) ^ s * (1 - a) ^ (v - s) := by rw [← pow_add]; congr 1; omega
  have y2 : b ^ d = b ^ s * b ^ o := by rw [← pow_add, hd]
  have y3 : (1 - b) ^ v * (1 - b) ^ (n - v - o) = (1 - b) ^ (n - d) * (1 - b) ^ s := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  simp only [mul_pow] at x1 x2
  calc _ = ((ρ ^ r) ^ s * (a ^ s * (1 - b) ^ s)) * (1 - a) ^ (v - s) * (b ^ o * (1 - b) ^ (n - v - o)) := by ring
    _ = (b ^ s * b ^ o) * ((1 - a) ^ s * (1 - a) ^ (v - s)) * (1 - b) ^ (n - v - o) := by rw [← x1]; ring
    _ = b ^ d * ρ ^ v * ((1 - b) ^ v * (1 - b) ^ (n - v - o)) := by rw [← y1, ← y2, x2]; ring
    _ = _ := by rw [y3]; ring

/-- **(3.1)**: tuples counted by tilted weights -/
theorem count_rows (hv : v ≤ n) (Q : Finset (Fin r → Finset ℕ)) (hQ : ∀ A ∈ Q, ∀ i, A i ∈ Cn n d)
    {K : ℝ} (hK : 0 ≤ K) (f : Fin r → Finset ℕ → ℝ) (hf : ∀ i A, 0 ≤ f i A)
    (h : ∀ A ∈ Q, Real.exp (Real.log ρ * r * (∑ i, (sz v (A i) : ℝ) - v + t)) ≤ K * ∏ i, f i (A i)) :
    (Q.card : ℝ) ≤ unit n t d ρ b ^ r * K * ∏ i, rowE n d a b v (f i) := by
  unfold rowE
  have hβ := P.beta_pos
  have hs : (0:ℝ) < √((n:ℝ) + 1) := by positivity
  obtain ⟨β, hβd⟩ : ∃ β, β = b ^ d * (1 - b) ^ (n - d) := ⟨_, rfl⟩
  rw [← hβd] at hβ
  have e : unit n t d ρ b ^ r * K * ∏ i, (√((n:ℝ) + 1) * ∑ A ∈ Cn n d, pw (range n) (pv a b v) A * f i A) =
      ∑ A ∈ Fintype.piFinset (fun _ : Fin r => Cn n d), (Real.exp (-(Real.log ρ * t)) / β) ^ r * K *
        ∏ i, (pw (range n) (pv a b v) (A i) * f i (A i)) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum, ← mul_sum, unit, ← hβd, div_pow,
      div_pow, mul_pow]
    field_simp
  rw [e]
  have hsub : Q ⊆ Fintype.piFinset (fun _ : Fin r => Cn n d) := fun A hA => Fintype.mem_piFinset.mpr (hQ A hA)
  have nn : ∀ (A : Fin r → Finset ℕ), 0 ≤ ∏ i, pw (range n) (pv a b v) (A i) := fun A =>
    prod_nonneg fun i _ => pw_nonneg (fun x _ => P.pv01 v x) _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun A _ _ => ?_)
  · rw [← nsmul_one, ← sum_const]
    refine sum_le_sum fun A hA => ?_
    have h1 : ∏ i, (pw (range n) (pv a b v) (A i) * Real.exp (Real.log ρ * (r * sz v (A i) - v))) = β ^ r := by
      rw [prod_congr rfl fun i _ => P.tilt hv (hQ A hA i), ← hβd, prod_const, card_univ, Fintype.card_fin]
    rw [prod_mul_distrib, ← Real.exp_sum] at h1
    rw [prod_mul_distrib]
    have h2 : Real.exp (∑ i, Real.log ρ * (r * (sz v (A i) : ℝ) - v)) * Real.exp (Real.log ρ * t) ^ r =
        Real.exp (Real.log ρ * r * (∑ i, (sz v (A i) : ℝ) - v + t)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h3 : Real.exp (-(Real.log ρ * t)) ^ r * Real.exp (Real.log ρ * t) ^ r = 1 := by
      rw [← mul_pow, ← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left (h A hA) (nn A)
    rw [div_pow]
    calc (1:ℝ) = Real.exp (-(Real.log ρ * t)) ^ r / β ^ r * ((∏ i, pw (range n) (pv a b v) (A i)) *
          Real.exp (Real.log ρ * r * (∑ i, (sz v (A i) : ℝ) - v + t))) := by
          rw [← h2, ← mul_assoc (∏ i, _), h1]; field_simp; linarith
      _ ≤ Real.exp (-(Real.log ρ * t)) ^ r / β ^ r * ((∏ i, pw (range n) (pv a b v) (A i)) *
          (K * ∏ i, f i (A i))) := by gcongr
      _ = _ := by ring
  · rw [prod_mul_distrib]
    have := nn A
    have : 0 ≤ ∏ i, f i (A i) := prod_nonneg fun i _ => hf i _
    positivity

/-- one row -/
theorem count_one (hv : v ≤ n) (Q : Finset (Finset ℕ)) (hQ : ∀ A ∈ Q, A ∈ Cn n d)
    (f : Finset ℕ → ℝ) (hf : ∀ A, 0 ≤ f A)
    (h : ∀ A ∈ Q, Real.exp (Real.log ρ * (r * sz v A - v + t)) ≤ f A) :
    (Q.card : ℝ) ≤ unit n t d ρ b * rowE n d a b v f := by
  unfold rowE
  have hβ := P.beta_pos
  have hs : (0:ℝ) < √((n:ℝ) + 1) := by positivity
  obtain ⟨β, hβd⟩ : ∃ β, β = b ^ d * (1 - b) ^ (n - d) := ⟨_, rfl⟩
  rw [← hβd] at hβ
  have e : unit n t d ρ b * (√((n:ℝ) + 1) * ∑ A ∈ Cn n d, pw (range n) (pv a b v) A * f A) =
      ∑ A ∈ Cn n d, Real.exp (-(Real.log ρ * t)) / β * (pw (range n) (pv a b v) A * f A) := by
    rw [← mul_sum, unit, ← hβd]; field_simp
  rw [e]
  have nn : ∀ A : Finset ℕ, 0 ≤ pw (range n) (pv a b v) A := fun A => pw_nonneg (fun x _ => P.pv01 v x) _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hQ fun A _ _ => ?_)
  · rw [← nsmul_one, ← sum_const]
    refine sum_le_sum fun A hA => ?_
    have h1 := P.tilt hv (hQ A hA)
    rw [← hβd] at h1
    have h2 : Real.exp (Real.log ρ * (r * sz v A - v + t)) =
        Real.exp (Real.log ρ * (r * sz v A - v)) * Real.exp (Real.log ρ * t) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-(Real.log ρ * t)) * Real.exp (Real.log ρ * t) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left (h A hA) (nn A)
    calc (1:ℝ) = Real.exp (-(Real.log ρ * t)) / β * (pw (range n) (pv a b v) A *
          Real.exp (Real.log ρ * (r * sz v A - v + t))) := by
          rw [h2, ← mul_assoc (pw _ _ _), h1]; field_simp; linarith
      _ ≤ _ := by gcongr
  · have := nn A
    have := hf A
    positivity

end Par

theorem one_label {p l : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : |l| ≤ 1) :
    1 - p + p * Real.exp l ≤ Real.exp (p * l + l ^ 2) := by
  have h2 : Real.exp l ≤ 1 + l + l ^ 2 := by
    have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hl)).2; linarith
  have h3 := Real.add_one_le_exp (p * l + l ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left h2 h0, mul_le_mul_of_nonneg_right h1 (sq_nonneg l)]

/-- exponential moments of `s_v` and `s_j - s_v`, with the size fixed -/
theorem row_bound (r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n t d (ρ a b w : ℝ), Par r c n t d ρ a b w →
    ∀ v j : ℕ, v ≤ j → j ≤ n → ∀ l m : ℝ, |l| ≤ 1 → |m| ≤ 1 → ∀ q : ℝ, (n:ℝ) + 1 ≤ q * (n - j + 1) →
    rowE n d a b v (fun A => Real.exp (l * sz v A + m * ((sz j A : ℝ) - sz v A))) ≤
      C * √q * Real.exp (v * (a * l + l ^ 2) + (j - v) * (b * m + m ^ 2)) := by
  obtain ⟨C, hC, hb⟩ := bin_upper hc
  refine ⟨max C 1, le_max_right _ _, fun n t d ρ a b w P v j hvj hjn l m hl hm q hq => ?_⟩
  unfold rowE
  have hM0 : (0:ℝ) ≤ C / √(((n - j : ℕ) : ℝ) + 1) := by positivity
  have hM : ∀ i, atom (Ico j n) (pv a b v) i ≤ C / √(((n - j : ℕ) : ℝ) + 1) := fun i => by
    rw [atom_const (q := b) (fun x hx => by
      have := (mem_Ico.mp hx).1
      simp [pv, show ¬ x < v by omega]), Nat.card_Ico]
    exact hb b P.bc P.bhi _ _
  let u : ℕ → ℝ := fun x => if x < v then Real.exp l else Real.exp m
  have hu : ∀ x, 0 < u x := fun x => by simp only [u]; split <;> exact Real.exp_pos _
  have h1 := cond (range_disj j n) (fun x _ => P.pv01 v x) hM hM0 d (fun J => ∏ x ∈ J, u x)
    (fun J => prod_nonneg fun x _ => (hu x).le)
  rw [← range_split hjn, sum_pw_mul] at h1
  have h2 : ∀ A, Real.exp (l * sz v A + m * ((sz j A : ℝ) - sz v A)) = ∏ x ∈ A ∩ range j, u x := by
    intro A
    rw [range_split hvj, inter_union_distrib_left, prod_union
      ((range_disj v j).mono inter_subset_right inter_subset_right),
      prod_congr (s₁ := A ∩ range v) (g := fun _ => Real.exp l) rfl
        (fun x hx => by simp [u, mem_range.mp (mem_inter.mp hx).2]),
      prod_congr (s₁ := A ∩ Ico v j) (g := fun _ => Real.exp m) rfl
        (fun x hx => by simp [u, not_lt.mpr (mem_Ico.mp (mem_inter.mp hx).2).1]),
      prod_const, prod_const, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [sz_add hvj]; push_cast; unfold sz; ring
  have h3 : ∏ x ∈ range j, (1 - pv a b v x + pv a b v x * u x) ≤
      Real.exp (v * (a * l + l ^ 2) + (j - v) * (b * m + m ^ 2)) := by
    rw [range_split hvj, prod_union (range_disj v j),
      prod_congr (s₁ := range v) (g := fun _ => 1 - a + a * Real.exp l) rfl
        (fun x hx => by simp [u, pv, mem_range.mp hx]),
      prod_congr (s₁ := Ico v j) (g := fun _ => 1 - b + b * Real.exp m) rfl
        (fun x hx => by simp [u, pv, not_lt.mpr (mem_Ico.mp hx).1]),
      prod_const, prod_const, card_range, Nat.card_Ico, Real.exp_add]
    have a0 := P.a0; have b0 := P.b0; have b1 := P.b1; have ab := P.ab
    have k1 := one_label a0.le (by linarith) hl
    have k2 := one_label b0.le b1.le hm
    have n1 : 0 ≤ 1 - a + a * Real.exp l := by have := mul_pos a0 (Real.exp_pos l); linarith
    have n2 : 0 ≤ 1 - b + b * Real.exp m := by have := mul_pos b0 (Real.exp_pos m); linarith
    rw [show ((j:ℝ) - v) = ((j - v : ℕ) : ℝ) by rw [Nat.cast_sub hvj], Real.exp_nat_mul, Real.exp_nat_mul]
    gcongr
  simp only [h2]
  have hjn' : (((n - j : ℕ) : ℝ) + 1) = n - j + 1 := by rw [Nat.cast_sub hjn]
  have hp : (0:ℝ) < n - j + 1 := by rw [← hjn']; positivity
  have hq0 : 0 < q := by
    by_contra h; push Not at h
    have : q * ((n:ℝ) - j + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hp.le
    have : (0:ℝ) ≤ n := by positivity
    linarith
  have h4 : √((n:ℝ) + 1) * (C / √(((n - j : ℕ) : ℝ) + 1)) ≤ max C 1 * √q := by
    rw [hjn', mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr hp), mul_assoc, ← Real.sqrt_mul hq0.le, mul_comm]
    have := Real.sqrt_le_sqrt hq
    gcongr
    exact le_max_left _ _
  have pn : 0 ≤ ∏ x ∈ range j, (1 - pv a b v x + pv a b v x * u x) := prod_nonneg fun x _ => by
    have := P.pv01 v x
    have := mul_nonneg this.1 (hu x).le
    linarith [(P.pv01 v x).2]
  calc _ ≤ √((n:ℝ) + 1) * (C / √(((n - j : ℕ) : ℝ) + 1) * ∏ x ∈ range j, (1 - pv a b v x + pv a b v x * u x)) := by
        gcongr; exact h1
    _ = (√((n:ℝ) + 1) * (C / √(((n - j : ℕ) : ℝ) + 1))) * ∏ x ∈ range j, (1 - pv a b v x + pv a b v x * u x) := by ring
    _ ≤ _ := by gcongr

end LargeT
