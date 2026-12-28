module

public import FixedProof.Compose.Select

@[expose] public section

/-! The rows at their fixed starts are cutoffs read from blocks of positions. -/
open Finset
open scoped BigOperators Pointwise

namespace Last.Comp
open Greedy Lev
variable {M M' N r K B L : ℕ} {e : ℕ → ℕ}

theorem Lay.iv {ρ : Fin N → Fin r} {i : Fin r} {p e₀ n : ℝ} (fib : ∀ j, |((univ.filter fun q => ρ q = j).card : ℝ) - N / r| ≤ e₀ * N) (e1 : 1 ≤ e₀ * N)
    {a b a₀ b₀ u v u₁ u₂ v₁ v₂ : ℤ} (hb : ∀ q : Fin N, ρ q = i ↔ q ∈ iv N u v)
    (o1 : u₁ ≤ a ∧ u₁ ≤ a₀ ∧ u₁ ≤ u) (o2 : a ≤ u₂ ∧ a₀ ≤ u₂ ∧ u ≤ u₂) (o3 : v₁ ≤ b ∧ v₁ ≤ b₀ ∧ v₁ ≤ v) (o4 : b ≤ v₂ ∧ b₀ ≤ v₂ ∧ v ≤ v₂) (z1 : 0 ≤ u₁) (z2 : u₂ ≤ v₁) (z3 : v₂ ≤ N)
    (hn : ((u₂ - u₁ + (v₂ - v₁) : ℤ) : ℝ) ≤ n) (h1 : p * N ≤ ((b - a : ℤ) : ℝ)) (h2 : p * N ≤ ((N - (b - a) : ℤ) : ℝ)) :
    Lay ρ i (Greedy.iv N a b) (Greedy.iv N a₀ b₀) p e₀ n := by
  classical
  have c := card_iv (M := N) (p := a) (q := b) (by omega) (by omega) (by omega)
  have c1 := card_iv (M := N) (p := u₁) (q := u₂) (by omega) (by omega) (by omega)
  have c2 := card_iv (M := N) (p := v₁) (q := v₂) (by omega) (by omega) (by omega)
  have cu := card_union_le (Greedy.iv N u₁ u₂) (Greedy.iv N v₁ v₂)
  refine ⟨fib, e1, ?_, ?_, Greedy.iv N u₁ u₂ ∪ Greedy.iv N v₁ v₂, ?_, ?_, ?_⟩
  · refine h1.trans_eq ?_; exact_mod_cast c.symm
  · refine h2.trans_eq ?_
    have : (((Greedy.iv N a b)ᶜ.card : ℕ) : ℤ) = N - (b - a) := by
      have := card_compl_add_card (Greedy.iv N a b); rw [Fintype.card_fin] at this; omega
    exact_mod_cast this.symm
  · refine le_trans ?_ hn
    have : (((Greedy.iv N u₁ u₂ ∪ Greedy.iv N v₁ v₂).card : ℕ) : ℤ) ≤ u₂ - u₁ + (v₂ - v₁) := by omega
    exact_mod_cast this
  · intro q hq; rw [hb q]; simp only [mem_union, mem_iv] at hq ⊢; omega
  · intro q hq; simp only [mem_union, mem_iv] at hq ⊢; omega

section
variable (z : Sizes M M' r K B L e)
include z

theorem sz_in : (1 / (4 * r ^ 2) : ℝ) * M ≤ K - r * B - B - 1 := by
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast z.hr
  have MR : (M : ℝ) = r * K + 1 := by exact_mod_cast z.MZ
  have h3 : ((r : ℝ) + 2) * (B + r) ≤ K := by exact_mod_cast z.hK
  have B0 : (0 : ℝ) ≤ B := by positivity
  have K1 : (1 : ℝ) ≤ K := by nlinarith
  have h4 : ((r : ℝ) + 2) * (K - r * B - B - 1) ≥ K := by nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ r + 1 by linarith)]
  have h5 : (1 / (4 * r ^ 2) : ℝ) * M * (r + 2) ≤ K := by
    rw [MR, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ r - 3 by linarith) (show (0 : ℝ) ≤ K - 1 by linarith), mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ r - 3 by linarith) (show (0 : ℝ) ≤ r by linarith)) (show (0 : ℝ) ≤ K by linarith)]
  nlinarith

theorem sz_out (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i) {i : ℕ} (hi : i < r) : (1 / (4 * r ^ 2) : ℝ) * M' ≤ e i - r * B - B - 1 := by
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast z.hr
  have B0 : (0 : ℝ) ≤ B := by positivity
  have h3 : ((r : ℝ) + 2) * (B + r) ≤ e i := by exact_mod_cast z.he i hi
  have h4 := hbal i hi
  have e0 : (0 : ℝ) ≤ e i := by positivity
  have h5 : ((r : ℝ) + 2) * (e i - r * B - B - 1) ≥ e i := by nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ r + 1 by linarith)]
  have h6 : (1 / (4 * r ^ 2) : ℝ) * M' * (r + 2) ≤ e i := by
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (M' : ℝ) * (r + 2) ≤ 2 * r * e i * (r + 2) := by gcongr
    nlinarith [mul_nonneg (mul_nonneg e0 (show (0 : ℝ) ≤ r by linarith)) (show (0 : ℝ) ≤ r - 2 by linarith)]
  nlinarith

/-- the block of a row, inside -/
theorem rowI_iff (hr : 0 < r) (i : Fin r) (q : Fin M) : rowI r K hr q = i ↔ q ∈ iv M (i.val * K) (if i.val + 1 < r then i.val * K + K else M) := by
  have a1 := z.rB; have a2 := z.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := i.val) (by omega)
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have hK : 0 < K := by have := z.BK; omega
  have qM := q.2
  rw [mem_iv]
  constructor
  · intro h
    have h' : min (q.val / K) (r - 1) = i.val := congrArg Fin.val h
    have d1 := Nat.div_add_mod q.val K; have d2 := Nat.mod_lt q.val hK
    have h4 : i.val * K ≤ q.val := (Nat.le_div_iff_mul_le hK).mp (by omega)
    refine ⟨by exact_mod_cast h4, ?_⟩
    split
    · rename_i h5
      have h6 : q.val / K < i.val + 1 := by omega
      rw [Nat.div_lt_iff_lt_mul hK, add_mul, one_mul] at h6
      exact_mod_cast h6
    · exact_mod_cast qM
  · rintro ⟨h1, h2⟩
    rw [rowI_eq hr hK i.2 (by exact_mod_cast h1) fun h => by rw [ite_eq_left h] at h2; exact_mod_cast h2]

omit z in
/-- the block of a row, outside -/
theorem rowO_iff (hr : 0 < r) (i : Fin r) (q : Fin M') : rowO r e hr q = i ↔ q ∈ iv M' (E e i.val) (if i.val + 1 < r then E e i.val + e i.val else M') := by
  have qM := q.2
  constructor
  · intro h
    -- the row of `q` contains `q`
    set k := ((range r).filter fun j => E e j ≤ (q.val : ℤ)).max' ⟨0, by rw [mem_filter, mem_range]; exact ⟨hr, by rw [E_zero]; positivity⟩⟩ with hk
    have k1 : k ∈ (range r).filter fun j => E e j ≤ (q.val : ℤ) := max'_mem _ _
    rw [mem_filter, mem_range] at k1
    have k2 : k + 1 < r → (q.val : ℤ) < E e (k + 1) := fun h3 => by
      by_contra h4
      have := le_max' ((range r).filter fun j => E e j ≤ (q.val : ℤ)) (k + 1) (by rw [mem_filter, mem_range]; exact ⟨h3, by omega⟩)
      omega
    have h5 := rowO_eq hr k1.1 k1.2 k2
    rw [h] at h5
    have h6 : i.val = k := congrArg Fin.val h5
    rw [mem_iv, h6]
    refine ⟨k1.2, ?_⟩
    split
    · rename_i h7; rw [← E_succ]; exact k2 h7
    · exact_mod_cast qM
  · intro h
    rw [mem_iv] at h
    rw [rowO_eq hr i.2 h.1 fun h3 => by rw [ite_eq_left h3] at h; rw [E_succ]; exact h.2]

theorem fibI (hr : 0 < r) {e₀ : ℝ} (h1 : 1 ≤ e₀ * M) (j : Fin r) : |((univ.filter fun q : Fin M => rowI r K hr q = j).card : ℝ) - M / r| ≤ e₀ * M := by
  have a1 := z.rB; have a2 := z.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := j.val) (by omega)
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have j0 : (0 : ℤ) ≤ j.val * K := by positivity
  have jr := j.2
  have MR : (M : ℝ) = r * K + 1 := by exact_mod_cast a2
  have rr : (3 : ℝ) ≤ r := by exact_mod_cast z.hr
  have eq : (univ.filter fun q : Fin M => rowI r K hr q = j) = iv M (j.val * K) (if j.val + 1 < r then j.val * K + K else M) := by
    ext q; rw [mem_filter, rowI_iff z hr j q]; simp
  have inv : (1 : ℝ) / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have inv0 : (0 : ℝ) ≤ 1 / r := by positivity
  have e : (M : ℝ) / r = K + 1 / r := by rw [MR]; field_simp
  rw [eq, e]; refine le_trans ?_ h1
  by_cases h : j.val + 1 < r
  · have c := card_iv (M := M) (p := j.val * K) (q := j.val * K + K) j0 (by omega) (by omega)
    rw [ite_eq_left h]
    have c' : ((iv M (j.val * K) (j.val * K + K)).card : ℝ) = K := by
      have : ((iv M (j.val * K) (j.val * K + K)).card : ℤ) = K := by rw [c]; ring
      exact_mod_cast this
    rw [c', abs_le]; constructor <;> linarith
  · have hj : j.val = r - 1 := by omega
    have b4 : (j.val : ℤ) * K = r * K - K := by rw [hj, Nat.cast_sub (by omega)]; push_cast; ring
    have c := card_iv (M := M) (p := j.val * K) (q := M) j0 (by omega) (by omega)
    rw [ite_eq_right h]
    have c' : ((iv M (j.val * K) M).card : ℝ) = K + 1 := by
      have : ((iv M (j.val * K) M).card : ℤ) = K + 1 := by rw [c]; omega
      exact_mod_cast this
    rw [c', abs_le]; constructor <;> linarith

theorem fibO (hr : 0 < r) {e₀ : ℝ} (h1 : ∀ i < r, |(e i : ℝ) - M' / r| + 1 ≤ e₀ * M') (j : Fin r) : |((univ.filter fun q : Fin M' => rowO r e hr q = j).card : ℝ) - M' / r| ≤ e₀ * M' := by
  have a6 := z.last; have a7 := z.hM'; have a5 := z.re j.2
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have j0 := E_nonneg e j.val
  have eq : (univ.filter fun q : Fin M' => rowO r e hr q = j) = iv M' (E e j.val) (if j.val + 1 < r then E e j.val + e j.val else M') := by
    ext q; rw [mem_filter, rowO_iff hr j q]; simp
  have h := h1 j.val j.2
  have ab := abs_le.mp (le_refl |(e j.val : ℝ) - M' / r|)
  rw [eq]
  by_cases hj : j.val + 1 < r
  · have m1 := E_mono e (show j.val + 1 ≤ r - 1 by omega); rw [E_succ] at m1
    have a8 := z.re (i := r - 1) (by omega)
    have c := card_iv (M := M') (p := E e j.val) (q := E e j.val + e j.val) j0 (by omega) (by omega)
    rw [ite_eq_left hj]
    have c' : ((iv M' (E e j.val) (E e j.val + e j.val)).card : ℝ) = e j.val := by
      have : ((iv M' (E e j.val) (E e j.val + e j.val)).card : ℤ) = e j.val := by rw [c]; ring
      exact_mod_cast this
    rw [c']; linarith
  · have hj' : j.val = r - 1 := by omega
    rw [← hj'] at a6
    have c := card_iv (M := M') (p := E e j.val) (q := M') j0 (by omega) (by omega)
    rw [ite_eq_right hj]
    have c' : ((iv M' (E e j.val) M').card : ℝ) = e j.val - 1 := by
      have : ((iv M' (E e j.val) M').card : ℤ) = e j.val - 1 := by rw [c]; omega
      exact_mod_cast this
    rw [c', abs_le]; constructor <;> linarith [ab.1, ab.2]
end

variable {Δ : Type*} [Fintype Δ] {ω : Δ → ℝ} {G : Δ → Acc M M'} {S Q Q₁ e₀ : ℝ}

/-- a row before the last one -/
theorem cut_mid (w : Law M M' r K B L e ω G S Q) (hr : 0 < r) (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i) (h1 : 1 ≤ e₀ * M) (h1' : ∀ i < r, |(e i : ℝ) - M' / r| + 1 ≤ e₀ * M')
    {a : ℕ} (ha : a + 1 < r) (hm : Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') a 0 0 : ℝ) ^ 16) ≤ Q₁ * S ^ 16) :
    Cut (Ta w a 0) ω (rowI r K hr) (rowO r e hr) ⟨a, by omega⟩ (fun l => iv M (a * K) (a * K + K + l)) (fun l => iv M' (E e a) (E e a + e a - l)) (1 / (4 * r ^ 2)) e₀ B L S Q₁ := by
  have z := w.size
  have rm : Room M M' K B L e a (a * K + 0) (E e a - 0) := z.room ha (by simp only [Left.neg_nonpos_iff]; positivity) (by positivity) (fun _ => rfl)
  have a1 := z.rB; have a2 := z.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := a + 1) (by omega); have a4 := z.LB; have a5 := z.BK
  have a8 : ((a + 1 : ℕ) : ℤ) * K = a * K + K := by push_cast; ring
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have b1 := z.re (i := a) (by omega); have b2 := z.re (i := r - 1) (by omega)
  have b3 := E_mono e (show a + 1 ≤ r - 1 by omega); rw [E_succ] at b3
  have b4 := z.last; have b5 := z.hM'; have b6 := E_nonneg e a
  have a0 : (0 : ℤ) ≤ a * K := by positivity
  have s1 := sz_in z; have s2 := sz_out z hbal (i := a) (by omega); have s3 := sz_out z hbal (i := r - 1) (by omega)
  have BB : (0 : ℝ) ≤ r * B := by positivity
  refine ⟨Ta_ge w a 0, Ta_le w a 0, ⟨fun δ l X X' => G δ a l X X', fun δ _ π π' l _ _ => ?_⟩, fun l g1 g2 => ?_, fun l g1 g2 => ?_, ?_⟩
  · have := le_Tc ((w.rules δ).tw π π') (by omega) rm (z.Le (by omega)) (l := l)
    unfold Ta; rw [this]; unfold At tw; simp only [add_zero, sub_zero]
  · have g1' : -(B : ℝ) ≤ l := by exact_mod_cast g1
    refine Lay.iv (fibI z hr h1) h1 (u := a * K) (v := a * K + K) (u₁ := a * K) (u₂ := a * K) (v₁ := a * K + K + min l 0) (v₂ := a * K + K + max l 0)
      (fun q => by rw [rowI_iff z hr]; simp only [ha, ite_true]) (by omega) (by omega) (by omega) (by omega) a0 (by omega) (by omega) ?_ ?_ ?_
    · have : a * K - a * K + (a * K + K + max l 0 - (a * K + K + min l 0)) ≤ |l| + 1 := by rcases abs_cases l with h | h <;> omega
      exact_mod_cast this
    · push_cast; linarith
    · have : (K : ℤ) - r * B - B - 1 ≤ M - (a * K + K + l - a * K) := by omega
      refine s1.trans ?_; exact_mod_cast this
  · have g2' : (l : ℝ) ≤ B := by exact_mod_cast g2.trans (Int.ofNat_le.mpr a4)
    refine Lay.iv (fibO z hr h1') ((le_add_of_nonneg_left (abs_nonneg _)).trans (h1' a (by omega))) (u := E e a) (v := E e a + e a) (u₁ := E e a) (u₂ := E e a)
      (v₁ := E e a + e a + min (-l) 0) (v₂ := E e a + e a + max (-l) 0)
      (fun q => by rw [rowO_iff hr]; simp only [ha, ite_true]) (by omega) (by omega) (by omega) (by omega) b6 (by omega) (by omega) ?_ ?_ ?_
    · have : E e a - E e a + (E e a + e a + max (-l) 0 - (E e a + e a + min (-l) 0)) ≤ |l| + 1 := by rcases abs_cases l with h | h <;> omega
      exact_mod_cast this
    · push_cast; linarith
    · have : (e (r - 1) : ℤ) - r * B - B - 1 ≤ M' - (E e a + e a - l - E e a) := by omega
      refine s3.trans ?_; exact_mod_cast this
  · exact (w.move (by omega) rm fun t => (t : ℝ) ^ 16).trans_le hm

/-- the last row, read from the right ends -/
noncomputable def TL (_ : Law M M' r K B L e ω G S Q) (δ : Δ) (π : Equiv.Perm (Fin M)) (π' : Equiv.Perm (Fin M')) : ℤ :=
  Tc K B L e (tw (G δ) (π * Fin.revPerm) (π' * Fin.revPerm)) (r - 1) 0 0

theorem cut_last (w : Law M M' r K B L e ω G S Q) (hr : 0 < r) (hbal : ∀ i < r, (M' : ℝ) ≤ 2 * r * e i) (h1 : 1 ≤ e₀ * M) (h1' : ∀ i < r, |(e i : ℝ) - M' / r| + 1 ≤ e₀ * M')
    (hm : Ew M M' ω (fun δ π π' => (Tc K B L e (tw (G δ) π π') (r - 1) 0 0 : ℝ) ^ 16) ≤ Q₁ * S ^ 16) :
    Cut (TL w) ω (rowI r K hr) (rowO r e hr) ⟨r - 1, by omega⟩ (fun l => iv M (M - K - l) M) (fun l => iv M' (M' - e (r - 1) + l) M') (1 / (4 * r ^ 2)) e₀ B L S Q₁ := by
  have z := w.size
  have hr3 := z.hr
  have a1 := z.rB; have a2 := z.MZ; have a3 := Sizes.mulK (r := r) (K := K) (a := 1) (by omega); have a4 := z.LB; have a5 := z.BK
  have r1 : (0 : ℤ) ≤ r * r := by positivity
  have r2 : (0 : ℤ) ≤ r * B := by positivity
  have b1 := z.re (i := 0) (by omega); have b2 := z.re (i := r - 1) (by omega)
  have b3 := E_mono e (show 1 ≤ r - 1 by omega); rw [E_succ, E_zero] at b3
  have b4 := z.last; have b5 := z.hM'
  have b7 : ((r - 1 : ℕ) : ℤ) * K = r * K - K := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have s1 := sz_in z; have s2 := sz_out z hbal (i := 0) (by omega); have s3 := sz_out z hbal (i := r - 1) (by omega)
  have BB : (0 : ℝ) ≤ r * B := by positivity
  have hlast : ¬ (r - 1 + 1 < r) := by omega
  have rm : Room M M' K B L e (r - 1) 0 0 := ⟨le_rfl, by omega, le_rfl, by omega⟩
  refine ⟨fun _ _ _ => Tc_ge .., fun _ _ _ => Tc_le .., ⟨fun δ l X X' => G δ (r - 1) l X X', fun δ _ π π' l _ _ => ?_⟩, fun l g1 g2 => ?_, fun l g1 g2 => ?_, ?_⟩
  · have := le_Tc ((w.rules δ).tw (π * Fin.revPerm) (π' * Fin.revPerm)) (by omega) rm (z.Le (by omega)) (l := l)
    unfold TL; rw [this]; unfold At tw
    rw [mul_smul, mul_smul, rev_iv, rev_iv, show (M : ℤ) - (0 + K + l) = M - K - l by ring, show (M' : ℤ) - (0 + e (r - 1) - l) = M' - e (r - 1) + l by ring]
  · have g1' : -(B : ℝ) ≤ l := by exact_mod_cast g1
    refine Lay.iv (fibI z hr h1) h1 (u := (r - 1 : ℕ) * K) (v := M) (u₁ := M - K - max l 1) (u₂ := M - K - min l 0) (v₁ := M) (v₂ := M)
      (fun q => by rw [rowI_iff z hr]; simp only [hlast, ite_false]) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · have : (M - K - min l 0 - (M - K - max l 1) + (M - M) : ℤ) ≤ |l| + 1 := by rcases abs_cases l with h | h <;> omega
      exact_mod_cast this
    · push_cast; linarith
    · have : (K : ℤ) - r * B - B - 1 ≤ M - (M - (M - K - l)) := by omega
      refine s1.trans ?_; exact_mod_cast this
  · have g2' : (l : ℝ) ≤ B := by exact_mod_cast g2.trans (Int.ofNat_le.mpr a4)
    refine Lay.iv (fibO z hr h1') ((le_add_of_nonneg_left (abs_nonneg _)).trans (h1' 0 (by omega))) (u := E e (r - 1)) (v := M') (u₁ := M' - e (r - 1) + min l 0)
      (u₂ := M' - e (r - 1) + max l 1) (v₁ := M') (v₂ := M')
      (fun q => by rw [rowO_iff hr]; simp only [hlast, ite_false]) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · have : (M' - e (r - 1) + max l 1 - (M' - e (r - 1) + min l 0) + (M' - M') : ℤ) ≤ |l| + 1 := by rcases abs_cases l with h | h <;> omega
      exact_mod_cast this
    · push_cast; linarith
    · have : (e 0 : ℤ) - r * B - B - 1 ≤ M' - (M' - (M' - e (r - 1) + l)) := by omega
      refine s2.trans ?_; exact_mod_cast this
  · unfold TL
    rw [Ew_move (Φ := fun δ π π' => (Tc K B L e (tw (G δ) π π') (r - 1) 0 0 : ℝ) ^ 16) Fin.revPerm Fin.revPerm]
    exact hm

end Last.Comp
