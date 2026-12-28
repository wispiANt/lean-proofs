module

public import BoundProof.First45.Rare
public import BoundProof.First45.Slopes

@[expose] public section

open Finset LastStretch One31
namespace First45

/-- the error of `X` with respect to the block `[P, n)` is at most `s` -/
def GoodG (γ : ℝ) (r n N P : ℕ) (s : ℝ) (X : Finset ℕ) : Prop :=
  ∀ h ≤ n, γ * |(h:ℝ) - P| / r - s ≤ (X \ range h).card - ((N:ℝ) - h)/r

variable {γ : ℝ} {r t n d N P a g : ℕ} {D : Finset (Finset ℕ)} {X X' : Finset ℕ}

theorem GoodG.mono {s s' : ℝ} (g : GoodG γ r n N P s X) (h : s ≤ s') : GoodG γ r n N P s' X :=
  fun c hc => by have := g c hc; linarith

theorem goodG_top (hγ : γ ≤ 1) (P : ℕ) (X : Finset ℕ) (hr : 1 ≤ r) (hN : N ≤ n) (hP : P ≤ n) :
    GoodG γ r n N P (2*n) X := by
  intro h hh
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (h:ℝ) ≤ n := by exact_mod_cast hh
  have h2 : (N:ℝ) ≤ n := by exact_mod_cast hN
  have h3 : (P:ℝ) ≤ n := by exact_mod_cast hP
  have h4 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have h5 : (0:ℝ) ≤ P := Nat.cast_nonneg _
  have h6 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have h0 := abs_nonneg ((h:ℝ) - P)
  have h7 : |(h:ℝ) - P| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  have h8 : γ * |(h:ℝ) - P|/r ≤ n := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have h9 : ((N:ℝ) - h)/r ≤ n := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have : (0:ℝ) ≤ (X \ range h).card := Nat.cast_nonneg _
  linarith

/-- **Lemma 4.2 (two rows).** -/
theorem two_rowsG (hγ : 0 < γ) (F : Fam r t n d D) (hN : N + t = n) (hr : 3 ≤ r) (hX : X ∈ D) (hX' : X' ∈ D) {j j' : ℕ} {s : ℝ}
    (hj : r*j ≤ N) (hj' : r*j' ≤ N) (g : GoodG γ r n N (N-r*j) s X) (g' : GoodG γ r n N (N-r*j') s X') :
    |(j:ℝ) - j'| ≤ 3*s/γ := by
  obtain ⟨q, hq⟩ : ∃ q, r = r/2 + q := ⟨r - r/2, by omega⟩
  set m := r/2
  have hw : ∃ h ≤ n, h + (m * (X \ range h).card + q * (X' \ range h).card) + t ≤ n := by
    obtain ⟨h, h1, h2⟩ := F.wit (fun i => if i.val < m then X else X') fun i => by split_ifs <;> assumption
    refine ⟨h, h1, ?_⟩
    have h3 : ∑ i : Fin r, ((if i.val < m then X else X') \ range h).card = m * (X \ range h).card + q * (X' \ range h).card := by
      have h4 := two_sum m q (X \ range h).card (X' \ range h).card
      rw [← hq] at h4
      rw [← h4]
      exact sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [h3] at h2; exact h2
  obtain ⟨h, h1, h2⟩ := hw
  have e1 := g h h1; have e2 := g' h h1
  have h3 : (h:ℝ) + (m * (X \ range h).card + q * (X' \ range h).card) ≤ N := by exact_mod_cast (by omega : h + (m * (X \ range h).card + q * (X' \ range h).card) ≤ N)
  have hrr : (r:ℝ) = m + q := by exact_mod_cast hq
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hm : (r:ℝ)/3 ≤ m := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : r ≤ m*3)
  have hq' : (r:ℝ)/3 ≤ q := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : r ≤ q*3)
  rw [Nat.cast_sub hj, Nat.cast_mul] at e1; rw [Nat.cast_sub hj', Nat.cast_mul] at e2
  set a : ℝ := ((X \ range h).card : ℝ); set b : ℝ := ((X' \ range h).card : ℝ)
  set u : ℝ := |(h:ℝ) - (N - r*j)| with hu
  set v : ℝ := |(h:ℝ) - (N - r*j')| with hv
  have u0 : 0 ≤ u := abs_nonneg _
  have v0 : 0 ≤ v := abs_nonneg _
  have huv : r * |(j:ℝ) - j'| ≤ u + v := by
    have e : r * |(j:ℝ) - j'| = |r * ((j:ℝ) - j')| := by rw [abs_mul, abs_of_pos hr0]
    rw [e]
    have := abs_sub (((h:ℝ) - (N - r*j))) (h - (N - r*j'))
    rwa [show (h:ℝ) - (N - r*j) - (h - (N - r*j')) = r * (j - j') by ring] at this
  have k1 : m * (γ*u/r - s) + q * (γ*v/r - s) ≤ m * (a - (N-h)/r) + q * (b - (N-h)/r) := by gcongr
  have k2 : m * (a - ((N:ℝ)-h)/r) + q * (b - (N-h)/r) ≤ 0 := by
    have : m * (a - ((N:ℝ)-h)/r) + q * (b - (N-h)/r) = (h + (m*a+q*b)) - N := by
      have : ((m:ℝ)+q) * ((N-h)/r) = N - h := by rw [← hrr]; field_simp
      linear_combination -this
    rw [this]; linarith
  have k3 : (r:ℝ)/3 * (γ*u/r) + r/3 * (γ*v/r) ≤ m * (γ*u/r) + q * (γ*v/r) := by gcongr
  have k4 : (r:ℝ)/3 * (γ*u/r) + r/3 * (γ*v/r) = γ*(u+v)/3 := by field_simp
  rw [le_div_iff₀ hγ]
  have k5 : r * (|(j:ℝ) - j'| * γ) ≤ r * (3*s) := by
    have : γ * (r * |(j:ℝ) - j'|) ≤ γ * (u+v) := by gcongr
    have k6 : (m:ℝ)*s + q*s = r*s := by rw [hrr]; ring
    linarith
  exact le_of_mul_le_mul_left k5 hr0

/-- many labels in a window at the start of the block, exponential bound -/
theorem in_tail (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) {β c : ℝ} (hβ : 0 ≤ β) (y : ℕ) (hnP : 0 < n - P) :
    (((rk n (a+g) P a).filter fun X => c ≤ (((X \ range P) ∩ Ico P (P+y)).card : ℝ)).card : ℝ) ≤
      (rk n (a+g) P a).card * Real.exp ((Real.exp β - 1) * (a * y / (n - P : ℕ)) - β*c) := by
  classical
  rw [frac_in hP ha hg (fun A => c ≤ ((A ∩ Ico P (P+y)).card : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hc : (Ico P n).card = n - P := Nat.card_Ico _ _
  have h1 := mgf_exp (S := Ico P n) (T := Ico P (P+y) ∩ Ico P n) inter_subset_right (a := a) (by rwa [hc]) (Real.exp_pos β)
  have h2 : avg (Ico P n) a (fun A => ind (c ≤ ((A ∩ Ico P (P+y)).card : ℝ))) ≤
      avg (Ico P n) a fun A => Real.exp (-(β*c)) * Real.exp β ^ (A ∩ (Ico P (P+y) ∩ Ico P n)).card := by
    refine avg_mono fun A hA _ => ?_
    rw [inter_comm (Ico P (P+y)), ← inter_assoc, inter_eq_left.mpr hA]
    by_cases hcc : c ≤ ((A ∩ Ico P (P+y)).card : ℝ)
    · rw [ind_of hcc, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    · rw [ind_not hcc]; positivity
  refine h2.trans ?_
  rw [avg_mul_left]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h3 : ((Ico P (P+y) ∩ Ico P n).card : ℝ) ≤ y := by
    have := card_le_card (inter_subset_left (s₁ := Ico P (P+y)) (s₂ := Ico P n))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have h4 : 0 ≤ Real.exp β - 1 := by have := Real.add_one_le_exp β; linarith
  rw [hc]
  have : (0:ℝ) < (n-P:ℕ) := by exact_mod_cast hnP
  have h5 : (Real.exp β - 1) * ((a:ℝ) * (Ico P (P+y) ∩ Ico P n).card / (n-P:ℕ)) ≤ (Real.exp β - 1) * (a * y / (n - P : ℕ)) := by gcongr
  linarith

/-- few labels in a window at the end of the exterior, exponential bound -/
theorem out_tail (hP : P ≤ n) (ha : a ≤ n - P) (hg : g ≤ P) {β c : ℝ} (hβ : 0 ≤ β) {y : ℕ} (hy : y ≤ P) :
    (((rk n (a+g) P a).filter fun X => (((X ∩ range P) ∩ Ico (P-y) P).card : ℝ) ≤ c).card : ℝ) ≤
      (rk n (a+g) P a).card * Real.exp ((Real.exp (-β) - 1) * (g * y / P) + β*c) := by
  classical
  rw [frac_out hP ha hg (fun G => ((G ∩ Ico (P-y) P).card : ℝ) ≤ c)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hT : Ico (P-y) P ⊆ range P := fun x hx => mem_range.mpr (mem_Ico.mp hx).2
  have h1 := mgf_exp (S := range P) hT (a := g) (by rwa [card_range]) (Real.exp_pos (-β))
  rw [Nat.card_Ico, card_range, Nat.sub_sub_self hy] at h1
  have h2 : avg (range P) g (fun G => ind (((G ∩ Ico (P-y) P).card : ℝ) ≤ c)) ≤
      avg (range P) g fun G => Real.exp (β*c) * Real.exp (-β)^(G ∩ Ico (P-y) P).card := by
    refine avg_mono fun G _ _ => ?_
    by_cases hc : ((G ∩ Ico (P-y) P).card : ℝ) ≤ c
    · rw [ind_of hc, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    · rw [ind_not hc]; positivity
  refine h2.trans ?_
  rw [avg_mul_left, add_comm, Real.exp_add]
  exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma 4.3 (errors are rare).** -/
theorem rareG (h0 : 0 < γ) (h1 : γ ≤ 1/2) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ r t n N d j : ℕ, 0 < r → N + t = n → 0 < t → r*j < N → j ≤ d →
    d - j ≤ N - r*j → (r:ℝ)*j ≤ (1-2*γ)*(t+r*j) → (1+2*γ)*(N-r*j) ≤ r*((d:ℝ)-j) → ∀ s : ℝ,
    (((rk n d (N-r*j) j).filter fun X => ¬ GoodG γ r n N (N-r*j) s X).card : ℝ) ≤
      K₀ * Real.exp (-(γ*s/6)) * (rk n d (N-r*j) j).card := by
  set β := γ/6 with hβ
  have β0 : 0 < β := by positivity
  set q₀ := Real.exp (-(β*γ/2)) with hq₀
  have q0 : 0 < q₀ := Real.exp_pos _
  have q1 : q₀ < 1 := by rw [hq₀, Real.exp_lt_one_iff, neg_lt_zero]; positivity
  refine ⟨2*Real.exp 1/(1-q₀), by have := Real.exp_pos 1; have : 0 < 1 - q₀ := by linarith
                                  positivity, fun r t n N d j hr hN ht hjN hjd hgP hA hB s => ?_⟩
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hjd
  obtain ⟨P, hP⟩ : ∃ P, N = r*j + P := Nat.exists_eq_add_of_le hjN.le
  have hP' : N - r*j = P := by omega
  rw [hP'] at hgP ⊢
  have hPn : P ≤ n := by omega
  have hnP : n - P = t + r*j := by omega
  have hgP : g ≤ P := by omega
  have hP0 : 0 < P := by omega
  have ha : j ≤ n - P := by rw [hnP]; have := Nat.le_mul_of_pos_left j hr; omega
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hPR : (0:ℝ) < P := by exact_mod_cast hP0
  have hNR : (N:ℝ) = r*j + P := by rw [hP]; push_cast; ring
  have hB : (1+2*γ) * P ≤ r * g := by rw [hNR] at hB; push_cast at hB; linarith
  have hm0 : (0:ℝ) < (n-P:ℕ) := by exact_mod_cast (by omega : 0 < n - P)
  have hA : (r:ℝ)*j ≤ (1-2*γ)*(n-P:ℕ) := by rw [hnP]; push_cast; exact hA
  set R := rk n (j+g) P j with hR
  let A : ℕ → Finset (Finset ℕ) := fun q => R.filter fun X => (1-γ)*q + s ≤ (((X \ range P) ∩ Ico P (P+(q+1)*r)).card : ℝ)
  let B : ℕ → Finset (Finset ℕ) := fun q => R.filter fun X => (((X ∩ range P) ∩ Ico (P-q*r) P).card : ℝ) ≤ (1+γ)*(q+1) - s
  have hcov : (R.filter fun X => ¬ GoodG γ r n N P s X) ⊆
      ((range (n+1)).biUnion A) ∪ (((range (n+1)).filter fun q => q*r ≤ P).biUnion B) := by
    intro X hX
    obtain ⟨hX, hb⟩ := mem_filter.mp hX
    unfold GoodG at hb; push Not at hb
    obtain ⟨h, hh, hb⟩ := hb
    obtain ⟨x1, x2, x3⟩ := mem_rk.mp hX
    rcases le_total P h with hc | hc
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hc
      have h1 := cut_high (P := P) y X
      rw [x3] at h1
      have h2 : X ∩ Ico P (P+y) = (X \ range P) ∩ Ico P (P+y) := by
        ext x; simp only [mem_inter, mem_sdiff, mem_range, mem_Ico]
        constructor
        · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
        · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
      set i := (X ∩ Ico P (P+y)).card with hi
      have h1' : ((X \ range (P+y)).card : ℝ) + i = j := by exact_mod_cast h1
      have h3 : (1-γ)*(y/r) + s < i := by
        have e : γ*|((P+y:ℕ):ℝ) - P|/r = γ*(y/r) := by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]; ring
        have e2 : ((N:ℝ) - (P+y:ℕ))/r = j - y/r := by rw [hNR]; push_cast; field_simp; ring
        rw [e, e2] at hb; linarith
      have h4 : ((y/r:ℕ):ℝ) ≤ y/r := Nat.cast_div_le
      have h5 : y < (y/r+1)*r := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hr
      refine mem_union_left _ (mem_biUnion.mpr ⟨y/r, mem_range.mpr (by have := Nat.div_le_self y r; omega), mem_filter.mpr ⟨hX, ?_⟩⟩)
      have h6 : (i:ℝ) ≤ ((X \ range P) ∩ Ico P (P+(y/r+1)*r)).card := by
        rw [hi, h2]
        exact_mod_cast card_le_card (inter_subset_inter_left (Ico_subset_Ico_right (by omega)))
      have h7 : (1-γ)*((y/r:ℕ):ℝ) ≤ (1-γ)*(y/r) := by gcongr; linarith
      change (1-γ)*((y/r:ℕ):ℝ) + s ≤ _
      linarith
    · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hc
      have h1 := cut_low hc X
      rw [x3] at h1
      set i := (X ∩ Ico h P).card with hi
      have h1' : ((X \ range h).card : ℝ) = j + i := by exact_mod_cast h1
      have hhR : (P:ℝ) = h + y := by exact_mod_cast hy
      have h3 : i < (1+γ)*(y/r) - s := by
        have e : γ*|(h:ℝ) - P|/r = γ*(y/r) := by
          rw [hhR, show (h:ℝ) - (h+y) = -y by ring, abs_neg, abs_of_nonneg (by positivity)]; ring
        have e2 : ((N:ℝ) - h)/r = j + y/r := by rw [hNR, hhR]; field_simp; ring
        rw [e, e2, h1'] at hb; linarith
      have h4 : (y:ℝ)/r ≤ (y/r:ℕ)+1 := by
        rw [div_le_iff₀ hr0]
        exact_mod_cast (Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hr).le
      have h5 : y/r*r ≤ y := Nat.div_mul_le_self y r
      refine mem_union_right _ (mem_biUnion.mpr ⟨y/r, mem_filter.mpr ⟨mem_range.mpr (by have := Nat.div_le_self y r; omega), by omega⟩, mem_filter.mpr ⟨hX, ?_⟩⟩)
      have h6 : (((X ∩ range P) ∩ Ico (P-y/r*r) P).card : ℝ) ≤ i := by
        rw [hi]
        exact_mod_cast card_le_card fun x hx => by
          simp only [mem_inter, mem_range, mem_Ico] at hx ⊢
          exact ⟨hx.1.1, by omega, hx.2.2⟩
      have h7 : (1+γ)*(y/r) ≤ (1+γ)*((y/r:ℕ)+1) := by gcongr
      linarith
  have hγβ : γ = 6*β := by rw [hβ]; ring
  have hexp : ∀ q : ℕ, Real.exp 1 * Real.exp (-(γ*s/6)) * q₀^q = Real.exp (1 - β*s - β*γ/2*q) := fun q => by
    rw [hq₀, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hβ]; ring
  have hA' : ∀ q ∈ range (n+1), ((A q).card : ℝ) ≤ R.card * (Real.exp 1 * Real.exp (-(γ*s/6)) * q₀^q) := by
    intro q _
    refine (in_tail hPn ha hgP β0.le ((q+1)*r) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [hexp]
    apply Real.exp_le_exp.mpr
    have h2 : (j:ℝ)*((q+1)*r:ℕ)/(n-P:ℕ) ≤ (1-2*γ)*(q+1) := by
      rw [div_le_iff₀ hm0]; push_cast
      calc _ = (r*j)*((q:ℝ)+1) := by ring
        _ ≤ (1-2*γ)*(n-P:ℕ)*(q+1) := by gcongr
        _ = _ := by ring
    have h3 : Real.exp β - 1 ≤ β + β^2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := β) (by rw [abs_of_pos β0]; linarith)
      linarith [(abs_le.mp this).2]
    have h4 : 0 ≤ Real.exp β - 1 := by have := Real.add_one_le_exp β; linarith
    have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have h5 : (Real.exp β - 1)*((j:ℝ)*((q+1)*r:ℕ)/(n-P:ℕ)) ≤ (β+β^2)*((1-2*γ)*(q+1)) := by
      refine mul_le_mul h3 h2 (by positivity) (by positivity)
    have h6 : (β+β^2)*(1-2*γ) ≤ β*(1-3/2*γ) := by
      have : (1+β)*(1-2*γ) ≤ 1-3/2*γ := by nlinarith
      nlinarith
    have h7 : (β+β^2)*((1-2*γ)*(q+1)) ≤ β*(1-3/2*γ)*(q+1) := by rw [← mul_assoc]; gcongr
    have h8 : β*(1-3/2*γ) ≤ 1 := by nlinarith
    nlinarith
  have hB' : ∀ q ∈ (range (n+1)).filter (fun q => q*r ≤ P), ((B q).card : ℝ) ≤ R.card * (Real.exp 1 * Real.exp (-(γ*s/6)) * q₀^q) := by
    intro q hq
    refine (out_tail hPn ha hgP β0.le (mem_filter.mp hq).2).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [hexp]
    apply Real.exp_le_exp.mpr
    have h2 : (1+2*γ)*q ≤ (g:ℝ)*(q*r:ℕ)/P := by
      rw [le_div_iff₀ hPR]; push_cast
      calc _ = ((1+2*γ)*P)*(q:ℝ) := by ring
        _ ≤ (r*g)*q := by gcongr
        _ = _ := by ring
    have h3 : Real.exp (-β) - 1 ≤ -β + β^2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -β) (by rw [abs_neg, abs_of_pos β0]; linarith)
      linarith [(abs_le.mp this).2]
    have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have h4 : 0 ≤ (1+2*γ)*q := by positivity
    have h5 : (Real.exp (-β) - 1)*((g:ℝ)*(q*r:ℕ)/P) ≤ (-β+β^2)*((1+2*γ)*q) := by
      have k1 : -β+β^2 ≤ 0 := by nlinarith
      nlinarith
    have h6 : (1-β)*(1+2*γ) ≥ 1+3/2*γ := by nlinarith
    have h7 : (-β+β^2)*((1+2*γ)*q) ≤ -(β*(1+3/2*γ)*q) := by
      have : β*q*(1+3/2*γ) ≤ β*q*((1-β)*(1+2*γ)) := by gcongr
      nlinarith
    have h8 : β*(1+γ) ≤ 1 := by nlinarith
    nlinarith
  have hE0 : 0 ≤ (R.card:ℝ) * (Real.exp 1 * Real.exp (-(γ*s/6))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have h1 := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)))
  push_cast at h1
  refine h1.trans ((add_le_add (sum_le_sum hA') ((sum_le_sum hB').trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => by
      rw [← mul_assoc]; exact mul_nonneg hE0 (pow_nonneg q0.le q)))).trans ?_)
  rw [← mul_sum, ← mul_sum]
  have s1 : ∑ q ∈ range (n+1), q₀^q ≤ 1/(1-q₀) := by
    rw [geom_sum_eq q1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have : 0 < 1 - q₀ := by linarith
    gcongr
    have : 0 ≤ q₀^(n+1) := by positivity
    linarith
  calc _ = 2*(R.card * (Real.exp 1 * Real.exp (-(γ*s/6)))) * ∑ q ∈ range (n+1), q₀^q := by ring
    _ ≤ 2*(R.card * (Real.exp 1 * Real.exp (-(γ*s/6)))) * (1/(1-q₀)) := mul_le_mul_of_nonneg_left s1 (by linarith)
    _ = _ := by ring

end First45
