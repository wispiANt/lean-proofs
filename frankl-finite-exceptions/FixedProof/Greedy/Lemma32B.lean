module

public import FixedProof.Greedy.Lemma32

@[expose] public section

/-! Lemma 32: the two bounds for one label. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}
open Test (pos kap)

/-- the size of the side of `x` -/
def szOf (n m : ℕ) (x : Fin n) : ℕ := if x.val < m then m else n - m
/-- `t` inside and `t + u` outside: the defect of `r` rows on the side of `x` -/
def dzOf (m t u : ℕ) (x : Fin n) : ℕ := if x.val < m then t else t + u
/-- `y_x = c_x` inside and `-c_x` outside -/
noncomputable def yOf (m : ℕ) (c : Fin n → ℝ) (x : Fin n) : ℝ := if x.val < m then c x else -c x

namespace Test
variable (f : Test n m d K ((r - 1) * L) L) (s : Frame r n t u d m K L)
include s

theorem proj_al {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) :
    proj m (fun σ => (f.cut σ : ℝ)) (start n m d K) x =
      (1 - 1 / I.card) * ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, kap n m d K I l * f.al I x l := by
  obtain ⟨p1, p2, _⟩ := s.ratio hI (l := 0) (by omega) (by omega)
  exact f.proj_cut s.mln hI hx p1 p2 fun l hl => by rw [mem_Ioc] at hl; exact s.nested hI hl.1.le hl.2

/-- **Lemma 32, upper bound**, `e = 1` inside and `e = -1` outside -/
theorem upper_aux {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) {e : ℝ} (he : |e| = 1)
    (h : e * ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, f.al I x l ≤ 1) :
    e * proj m (fun σ => (f.cut σ : ℝ)) (start n m d K) x ≤ 1 + 25 * r ^ 2 * avg n m (fun σ => (f.cut σ : ℝ) ^ 2) / I.card := by
  have M1 : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have M0 : (0 : ℝ) < I.card := by linarith
  have k0 : (0 : ℝ) ≤ 1 - 1 / I.card := by rw [sub_nonneg, div_le_one M0]; exact M1
  have k1 : (1 : ℝ) - 1 / I.card ≤ 1 := sub_le_self _ (by positivity)
  have A2 := (f.al_le s hI hx).2
  have d1 : e * ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, kap n m d K I l * f.al I x l ≤
      1 + 5 * r / I.card * ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, |(l : ℝ)| * |f.al I x l| := by
    refine le_trans ?_ (add_le_add_left h _)
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    rw [mem_Ioc] at hl
    have q := s.kap_near hI hl.1.le hl.2
    have : e * ((kap n m d K I l - 1) * f.al I x l) ≤ 5 * r * |(l : ℝ)| / I.card * |f.al I x l| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, he, one_mul, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right q (abs_nonneg _)
    calc _ = e * f.al I x l + e * ((kap n m d K I l - 1) * f.al I x l) := by ring
      _ ≤ e * f.al I x l + 5 * r * |(l : ℝ)| / I.card * |f.al I x l| := by gcongr
      _ = _ := by ring
  have d2 : 1 + 5 * r / I.card * ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, |(l : ℝ)| * |f.al I x l| ≤
      1 + 25 * r ^ 2 * avg n m (fun σ => (f.cut σ : ℝ) ^ 2) / I.card := by
    calc _ ≤ 1 + 5 * r / I.card * (5 * r * avg n m fun σ => (f.cut σ : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  have E0 : 0 ≤ avg n m fun σ => (f.cut σ : ℝ) ^ 2 := avg_nonneg fun _ _ => sq_nonneg _
  have d3 : 0 ≤ 1 + 25 * r ^ 2 * avg n m (fun σ => (f.cut σ : ℝ) ^ 2) / I.card := by positivity
  rw [f.proj_al s hI hx, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (d1.trans d2) k0).trans (mul_le_of_le_one_left d3 k1)

/-- comparison of the sums of influences -/
theorem lower_aux {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) {e q : ℝ} (he : |e| = 1) (hq : 0 ≤ q) (c : ℤ → ℝ)
    (h : ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), |c l - e| ≤ (q + r * |(l : ℝ)|) / I.card) :
    ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, c l * f.al I x l -
        5 * r * ((q + 1) * avg n m (fun σ => |(f.cut σ : ℝ)|) + 6 * r * avg n m (fun σ => (f.cut σ : ℝ) ^ 2)) / I.card ≤
      e * proj m (fun σ => (f.cut σ : ℝ)) (start n m d K) x := by
  have M1 : (1 : ℝ) ≤ I.card := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
  have M0 : (0 : ℝ) < I.card := by linarith
  have k0 : (0 : ℝ) ≤ 1 - 1 / I.card := by rw [sub_nonneg, div_le_one M0]; exact M1
  have k1 : (1 : ℝ) - 1 / I.card ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨A1, A2⟩ := f.al_le s hI hx
  rw [f.proj_al s hI hx, sub_le_iff_le_add, mul_sum, mul_sum]
  have key : ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), c l * f.al I x l ≤ e * ((1 - 1 / I.card) * (kap n m d K I l * f.al I x l)) +
      ((q + 1) / I.card * |f.al I x l| + 6 * r / I.card * (|(l : ℝ)| * |f.al I x l|)) := fun l hl => by
    have h1 := h l hl
    rw [mem_Ioc] at hl
    have h2 := s.kap_near hI hl.1.le hl.2
    have h3 : |c l - e * ((1 - 1 / I.card) * kap n m d K I l)| ≤ (q + r * |(l : ℝ)|) / I.card + (1 / I.card + 5 * r * |(l : ℝ)| / I.card) := by
      have : c l - e * ((1 - 1 / I.card) * kap n m d K I l) = (c l - e) + e * (1 / I.card + (1 - 1 / I.card) * (1 - kap n m d K I l)) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add h1 ?_)
      rw [abs_mul, he, one_mul]
      refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (by positivity)).le ?_)
      rw [abs_mul, abs_of_nonneg k0]
      exact (mul_le_of_le_one_left (abs_nonneg _) k1).trans h2
    have h4 : (c l - e * ((1 - 1 / I.card) * kap n m d K I l)) * f.al I x l ≤
        ((q + r * |(l : ℝ)|) / I.card + (1 / I.card + 5 * r * |(l : ℝ)| / I.card)) * |f.al I x l| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    calc c l * f.al I x l = e * ((1 - 1 / I.card) * (kap n m d K I l * f.al I x l)) + (c l - e * ((1 - 1 / I.card) * kap n m d K I l)) * f.al I x l := by ring
      _ ≤ e * ((1 - 1 / I.card) * (kap n m d K I l * f.al I x l)) + _ := add_le_add_right h4 _
      _ = _ := by ring
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  gcongr
  calc _ ≤ (q + 1) / I.card * (5 * r * avg n m (fun σ => |(f.cut σ : ℝ)|)) + 6 * r / I.card * (5 * r * avg n m fun σ => (f.cut σ : ℝ) ^ 2) := by rw [← mul_sum, ← mul_sum]; gcongr
    _ = _ := by ring

/-! ## Row means if the label is designated -/

theorem never_in {z : Fin n} (h1 : K + L ≤ z.val) (h2 : z.val < m) : Never n m d K L r (inside n m) z :=
  ⟨mem_inside.mpr h2, fun l hl => by
    rw [mem_Ioc] at hl; have := s.B5
    rw [s.pos_in hl.1.le hl.2]; simp only [mem_filter, mem_univ, true_and]; unfold rank; omega⟩

theorem never_out {z : Fin n} (h : m + (d - K) + (r - 1) * L ≤ z.val) : Never n m d K L r (inside n m)ᶜ z :=
  ⟨by rw [mem_compl, mem_inside]; omega, fun l hl => by
    rw [mem_Ioc] at hl; have := s.B5
    rw [s.pos_out hl.1.le hl.2]; simp only [mem_filter, mem_univ, true_and]; unfold rank; omega⟩

theorem always_out {z : Fin n} (h1 : m ≤ z.val) (h : z.val + L < m + (d - K)) : Always n m d K L r (inside n m)ᶜ z :=
  ⟨by rw [mem_compl, mem_inside]; omega, fun l hl => by
    rw [mem_Ioc] at hl; have := s.B5
    rw [s.pos_out hl.1.le hl.2]; simp only [mem_filter, mem_univ, true_and]; unfold rank; omega⟩

/-- fourth moments given the position -/
theorem pt4 {I : Finset (Fin n)} (hI : IsSide n m I) {x z : Fin n} (hx : x ∈ I) (hz : Never n m d K L r I z ∨ Always n m d K L r I z) :
    I.card * pt m (fun σ => (f.cut σ : ℝ) ^ 4) x z ≤ 5 * r * avg n m fun σ => (f.cut σ : ℝ) ^ 4 := by
  classical
  have hL := s.hL
  have o1 : ((r - 1) * L : ℕ) + (0 : ℤ) ≥ 0 := by omega
  have E0 : 0 ≤ avg n m fun σ => (f.cut σ : ℝ) ^ 4 := avg_nonneg fun _ _ => by positivity
  have P0 : 0 ≤ pt m (fun σ => (f.cut σ : ℝ) ^ 4) x z := pt_nonneg (fun _ _ => by positivity) x z
  have fin : ∀ a : ℕ, 0 < a → (I.card : ℝ) * (1 / a) ≤ 5 * r → a * pt m (fun σ => (f.cut σ : ℝ) ^ 4) x z ≤ avg n m (fun σ => (f.cut σ : ℝ) ^ 4) →
      I.card * pt m (fun σ => (f.cut σ : ℝ) ^ 4) x z ≤ 5 * r * avg n m fun σ => (f.cut σ : ℝ) ^ 4 := fun a a0 h1 h2 => by
    have a0 : (0 : ℝ) < a := by exact_mod_cast a0
    calc _ = (I.card : ℝ) * (1 / a) * (a * pt m (fun σ => (f.cut σ : ℝ) ^ 4) x z) := by field_simp
      _ ≤ 5 * r * avg n m (fun σ => (f.cut σ : ℝ) ^ 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
  -- the largest and the smallest set
  have ext : ∃ lo ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), ∃ hi ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ), ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ),
      pos n m d K I lo ⊆ pos n m d K I l ∧ pos n m d K I l ⊆ pos n m d K I hi := by
    have w1 : (-(((r - 1) * L : ℕ) : ℤ) + 1) ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ) := by rw [mem_Ioc]; omega
    have w2 : (L : ℤ) ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) (L : ℤ) := by rw [mem_Ioc]; omega
    rcases hI with rfl | rfl
    · refine ⟨_, w1, _, w2, fun l hl => ?_⟩
      rw [mem_Ioc] at hl
      rw [s.pos_in hl.1.le hl.2, s.pos_in (by omega) (by omega), s.pos_in (by omega) (by omega)]
      have r1 := rank_mono K (show -(((r - 1) * L : ℕ) : ℤ) + 1 ≤ l by omega); have r2 := rank_mono K hl.2
      constructor <;> (intro x; simp only [mem_filter, mem_univ, true_and]; omega)
    · refine ⟨_, w2, _, w1, fun l hl => ?_⟩
      rw [mem_Ioc] at hl
      rw [s.pos_out hl.1.le hl.2, s.pos_out (by omega) (by omega), s.pos_out (by omega) (by omega)]
      have r1 := rank_mono K (show -(((r - 1) * L : ℕ) : ℤ) + 1 ≤ l by omega); have r2 := rank_mono K hl.2
      constructor <;> (intro x; simp only [mem_filter, mem_univ, true_and]; omega)
  obtain ⟨lo, hlo, hi, hhi, hh⟩ := ext
  have r1 := s.ratio hI (mem_Ioc.mp hlo).1.le (mem_Ioc.mp hlo).2
  have r2 := s.ratio hI (mem_Ioc.mp hhi).1.le (mem_Ioc.mp hhi).2
  have sub : (pos n m d K I hi) ⊆ I := inter_subset_right
  rcases hz with hz | hz
  · have c := card_sdiff_of_subset sub
    have c' : (((I \ pos n m d K I hi).card : ℕ) : ℝ) = I.card - (pos n m d K I hi).card := by rw [c, Nat.cast_sub r2.2.1.le]
    refine fin (I \ pos n m d K I hi).card (by omega) ?_
      (f.pt_pow_le s hI hx _ (mem_sdiff.mpr ⟨hz.1, hz.2 hi hhi⟩) (.inl fun z' h' => ⟨(mem_sdiff.mp h').1, fun l hl h => (mem_sdiff.mp h').2 ((hh l hl).2 h)⟩))
    rw [c']; refine le_trans ?_ r2.2.2; rw [mul_add]; exact le_add_of_nonneg_left (by positivity)
  · refine fin (pos n m d K I lo).card r1.1 ?_
      (f.pt_pow_le s hI hx _ (hz.2 lo hlo) (.inr fun z' h' => ⟨(mem_inter.mp h').2, fun l hl => (hh l hl).1 h'⟩))
    refine le_trans ?_ r1.2.2; rw [mul_add]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast r1.2.1.le))))

end Test
end Last
