module

public import FixedProof.Greedy.Influ

@[expose] public section

/-! Lemma 32: the two sides, telescoping, and the bounds for the influences. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n m d K L r t u : ℕ}

open Test (pos kap st layers)
namespace Frame
variable (s : Frame r n t u d m K L)
include s

theorem mln : m ≤ n := by have := s.mn; omega

theorem pos_in {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    pos n m d K (inside n m) l = univ.filter fun x => x.val < rank K l := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  ext x; simp only [pos, mem_inter, mem_inside, mem_startS (show rank K l ≤ d by omega), mem_filter, mem_univ, true_and]; omega

theorem pos_out {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    pos n m d K (inside n m)ᶜ l = univ.filter fun x => m ≤ x.val ∧ x.val < m + (d - rank K l) := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  ext x; simp only [pos, mem_inter, mem_compl, mem_inside, mem_startS (show rank K l ≤ d by omega), mem_filter, mem_univ, true_and]; omega

theorem card_in {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) : ((pos n m d K (inside n m) l).card : ℤ) = K + l := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have := s.mln
  have e : univ.filter (fun x : Fin n => x.val < rank K l) = univ.filter fun x : Fin n => 0 ≤ x.val ∧ x.val < rank K l := by simp
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  rw [s.pos_in h1 h2, e, card_seg' (by omega)]; omega

theorem card_ou {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) : ((pos n m d K (inside n m)ᶜ l).card : ℤ) = d - K - l := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have := s.mln; have := s.N3'
  have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
  rw [s.pos_out h1 h2, card_seg' (by omega)]; omega

/-- the numbers of a side -/
theorem ratio {I : Finset (Fin n)} (hI : IsSide n m I) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    0 < (pos n m d K I l).card ∧ (pos n m d K I l).card < I.card ∧
      (I.card : ℝ) * (1 / (pos n m d K I l).card + 1 / (I.card - (pos n m d K I l).card)) ≤ 5 * r := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have b5 := s.N3'; have hr := s.hr; have hm := s.hm; have ht := s.htK
  have key : ∀ a M X : ℕ, 0 < X → 4 * X ≤ 5 * a → M ≤ 2 * r * X → 5 * M ≤ 4 * r * (M - a) → a < M →
      (M : ℝ) * (1 / a + 1 / (M - a)) ≤ 5 * r := fun a M X x0 x1 x2 x3 x4 => by
    have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have a1 : (0 : ℝ) < M - a := by rw [sub_pos]; exact_mod_cast x4
    have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have y1 : (4 : ℝ) * X ≤ 5 * a := by exact_mod_cast x1
    have y2 : (M : ℝ) ≤ 2 * r * X := by exact_mod_cast x2
    have y3 : (5 : ℝ) * M ≤ 4 * r * (M - a) := by rw [← Nat.cast_sub x4.le]; exact_mod_cast x3
    have z1 : (M : ℝ) / a ≤ 5 / 2 * r := by rw [div_le_iff₀ a0]; nlinarith
    have z2 : (M : ℝ) / (M - a) ≤ 4 / 5 * r := by rw [div_le_iff₀ a1]; linarith
    have : (M : ℝ) * (1 / a + 1 / (M - a)) = M / a + M / (M - a) := by ring
    rw [this]; linarith
  have r3 : 3 * K ≤ r * K := by gcongr
  rcases hI with rfl | rfl
  · have c := s.card_in h1 h2
    rw [card_inside s.mln]
    generalize (pos n m d K (inside n m) l).card = a at c ⊢
    refine ⟨by omega, by omega, key a m K (by omega) (by omega) (by rw [mul_assoc]; omega) ?_ (by omega)⟩
    have : 12 * (m - a) ≤ 4 * r * (m - a) := by gcongr; omega
    omega
  · have c := s.card_ou h1 h2
    have q := s.hN
    rw [card_out s.mln]
    generalize (pos n m d K (inside n m)ᶜ l).card = a at c ⊢
    have e1 : ((d - K : ℕ) : ℤ) = d - K := by omega
    have e3 : (n - m : ℕ) + (t + u) = r * (d - K) := by zify; rw [e1]; omega
    refine ⟨by omega, by omega, key a (n - m) (d - K) (by omega) (by omega) (by rw [mul_assoc]; omega) ?_ (by omega)⟩
    have : 12 * (n - m - a) ≤ 4 * r * (n - m - a) := by gcongr; omega
    omega

theorem nested {I : Finset (Fin n)} (hI : IsSide n m I) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    pos n m d K I 0 ⊆ pos n m d K I l ∨ pos n m d K I l ⊆ pos n m d K I 0 := by
  have o : (0 : ℤ) ≤ L := by omega
  have o' : -(((r - 1) * L : ℕ) : ℤ) ≤ 0 := by omega
  have key : rank K l ≤ rank K 0 ∨ rank K 0 ≤ rank K l := le_total _ _
  rcases hI with rfl | rfl
  · rw [s.pos_in h1 h2, s.pos_in o' o]
    refine key.symm.imp (fun h => ?_) fun h => ?_ <;> (intro x; simp only [mem_filter, mem_univ, true_and]; omega)
  · rw [s.pos_out h1 h2, s.pos_out o' o]
    refine key.imp (fun h => ?_) fun h => ?_ <;> (intro x; simp only [mem_filter, mem_univ, true_and]; omega)

/-- the coefficients are close to one -/
theorem kap_near {I : Finset (Fin n)} (hI : IsSide n m I) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) ≤ l) (h2 : l ≤ L) :
    |1 - kap n m d K I l| ≤ 5 * r * |(l : ℝ)| / I.card := by
  have o : (0 : ℤ) ≤ L := by omega
  have o' : -(((r - 1) * L : ℕ) : ℤ) ≤ 0 := by omega
  obtain ⟨p1, p2, p3⟩ := s.ratio hI o' o
  have c : |((pos n m d K I 0).card : ℝ) - (pos n m d K I l).card| = |(l : ℝ)| := by
    rcases hI with rfl | rfl
    · have c1 := s.card_in h1 h2; have c0 := s.card_in o' o
      have : (((pos n m d K (inside n m) 0).card : ℤ) : ℝ) - ((pos n m d K (inside n m) l).card : ℤ) = -l := by rw [c1, c0]; push_cast; ring
      push_cast at this; rw [this, abs_neg]
    · have c1 := s.card_ou h1 h2; have c0 := s.card_ou o' o
      have : (((pos n m d K (inside n m)ᶜ 0).card : ℤ) : ℝ) - ((pos n m d K (inside n m)ᶜ l).card : ℤ) = l := by rw [c1, c0]; push_cast; ring
      push_cast at this; rw [this]
  unfold kap
  set a := (pos n m d K I 0).card
  set b := (pos n m d K I l).card
  have a0 : (0 : ℝ) < a := by exact_mod_cast p1
  have a1 : (0 : ℝ) < I.card - a := by rw [sub_pos]; exact_mod_cast p2
  have M0 : (0 : ℝ) < I.card := by linarith
  rw [le_div_iff₀ M0]
  have q1 : (0 : ℝ) ≤ I.card * (1 / a) := by positivity
  have q2 : (0 : ℝ) ≤ I.card * (1 / (I.card - a)) := mul_nonneg M0.le (one_div_nonneg.mpr a1.le)
  rw [mul_add] at p3
  split
  · rw [show 1 - ((I.card : ℝ) - b) / (I.card - a) = -((a - b) * (1 / (I.card - a))) by field_simp; ring, abs_neg, abs_mul, c, abs_of_nonneg (one_div_nonneg.mpr a1.le)]
    calc _ = (I.card : ℝ) * (1 / (I.card - a)) * |(l : ℝ)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rw [show 1 - (b : ℝ) / a = (a - b) * (1 / a) by field_simp, abs_mul, c, abs_of_nonneg (one_div_nonneg.mpr a0.le)]
    calc _ = (I.card : ℝ) * (1 / a) * |(l : ℝ)| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
end Frame

/-! ## Telescoping -/

theorem tele {a b : ℤ → ℝ} {c : ℝ} {lo : ℤ} (hb : ∀ l, 0 ≤ b l) (h0 : a (lo + 1) ≤ c) (q : ℕ) (hq : 1 ≤ q)
    (h : ∀ l, lo + 1 < l → l ≤ lo + q → a l ≤ b (l - 1)) : ∑ l ∈ Ioc lo (lo + q), (a l - b l) ≤ c := by
  have key : ∀ q : ℕ, 1 ≤ q → (∀ l, lo + 1 < l → l ≤ lo + q → a l ≤ b (l - 1)) → ∑ l ∈ Ioc lo (lo + q), (a l - b l) + b (lo + q) ≤ c := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base =>
      intro _
      have : Ioc lo (lo + (1 : ℕ)) = {lo + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
      rw [this, sum_singleton]; push_cast; linarith
    | succ q hq ih =>
      intro h
      have : Ioc lo (lo + (q + 1 : ℕ)) = insert (lo + (q + 1 : ℕ)) (Ioc lo (lo + q)) := by ext x; simp only [mem_Ioc, mem_insert]; omega
      rw [this, sum_insert (by simp)]
      have h1 := ih fun l h1 h2 => h l h1 (by omega)
      have h2 := h (lo + (q + 1 : ℕ)) (by omega) le_rfl
      rw [show lo + ((q + 1 : ℕ) : ℤ) - 1 = lo + q by push_cast; ring] at h2
      linarith
  have := key q hq h; have := hb (lo + q); linarith

namespace Test
variable (f : Test n m d K ((r - 1) * L) L) (s : Frame r n t u d m K L)
include s

theorem fl_pred {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sides n m) {l : ℤ} (h1 : -(((r - 1) * L : ℕ) : ℤ) + 1 < l) (h2 : l ≤ L) :
    f.fl l σ ≤ f.fl (l - 1) σ := by
  unfold fl
  by_cases h : f.acc l (chain m d σ (rank K l))
  · rw [ite_eq_left h, ite_eq_left (f.acc_pred s hσ h1 h2 h)]
  · rw [ite_eq_right h]; split <;> norm_num

omit s in
theorem fl_nonneg (l : ℤ) (σ : Equiv.Perm (Fin n)) : 0 ≤ f.fl l σ := by unfold fl; split <;> norm_num
omit s in
theorem fl_le (l : ℤ) (σ : Equiv.Perm (Fin n)) : f.fl l σ ≤ 1 := by unfold fl; split <;> norm_num

omit s in
theorem e_nonneg {I : Finset (Fin n)} (x : Fin n) (l : ℤ) : 0 ≤ f.e1 I x l ∧ 0 ≤ f.e2 I x l :=
  ⟨div_nonneg (sum_nonneg fun z _ => pt_nonneg (fun σ _ => f.fl_nonneg l σ) x z) (Nat.cast_nonneg _),
    div_nonneg (sum_nonneg fun z _ => pt_nonneg (fun σ _ => f.fl_nonneg l σ) x z) (Nat.cast_nonneg _)⟩

omit s in
theorem pt_fl_le {I : Finset (Fin n)} (hI : IsSide n m I) {x z : Fin n} (hx : x ∈ I) (hz : z ∈ I) (l : ℤ) : I.card * pt m (f.fl l) x z ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pt_mono (fun σ _ => f.fl_le l σ) x z) (Nat.cast_nonneg _)).trans_eq (pt_one hI hx hz)

/-- moving the label out of the chain -/
theorem sum_al {x : Fin n} (hx : x ∈ inside n m) : ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, f.al (inside n m) x l ≤ 1 := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have hL := s.hL; have := s.mln
  have hI : IsSide n m (inside n m) := .inl rfl
  have eL : (L : ℤ) = -(((r - 1) * L : ℕ) : ℤ) + ((r - 1) * L + L : ℕ) := by push_cast; ring
  unfold al
  simp only [mul_sub]
  rw [eL]
  -- the position of the last inside label
  have w : ∀ l : ℤ, -(((r - 1) * L : ℕ) : ℤ) < l → l ≤ L → ∃ z : Fin n, z ∈ pos n m d K (inside n m) l ∧ z ∈ inside n m ∧ z ∉ pos n m d K (inside n m) (l - 1) := by
    intro l h1 h2
    have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
    have e2 : ((rank K (l - 1) : ℕ) : ℤ) = K + l - 1 := by unfold rank; omega
    refine ⟨⟨rank K l - 1, by omega⟩, ?_, ?_, ?_⟩
    · rw [s.pos_in (by omega) h2]; simp only [mem_filter, mem_univ, true_and]; omega
    · rw [mem_inside]; dsimp only; omega
    · rw [s.pos_in (by omega) (by omega)]; simp only [mem_filter, mem_univ, true_and]; omega
  refine tele (fun l => mul_nonneg (Nat.cast_nonneg _) (f.e_nonneg x l).2) ?_ ((r - 1) * L + L) (by omega) fun l h1 h2 => ?_
  · obtain ⟨z, z1, z2, _⟩ := w (-(((r - 1) * L : ℕ) : ℤ) + 1) (by omega) (by omega)
    rw [← (f.two hI hx _).h1 z z1]; exact f.pt_fl_le hI hx z2 _
  · obtain ⟨z, z1, z2, z3⟩ := w l (by omega) (by omega)
    rw [← (f.two hI hx _).h1 z z1, ← (f.two hI hx _).h2 z (mem_sdiff.mpr ⟨z2, z3⟩)]
    exact mul_le_mul_of_nonneg_left (pt_mono (fun σ hσ => f.fl_pred s hσ h1 (by omega)) x z) (Nat.cast_nonneg _)

theorem sum_al' {x : Fin n} (hx : x ∈ (inside n m)ᶜ) : -∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, f.al (inside n m)ᶜ x l ≤ 1 := by
  have b1 := s.B5; have b2 := s.Bd; have b3 := s.LB; have b4 := s.K3; have hL := s.hL; have := s.mln; have := s.N3'
  have hI : IsSide n m (inside n m)ᶜ := .inr rfl
  have eL : (L : ℤ) = -(((r - 1) * L : ℕ) : ℤ) + ((r - 1) * L + L : ℕ) := by push_cast; ring
  unfold al
  rw [← sum_neg_distrib, sum_congr rfl fun l _ => (by ring : -(((inside n m)ᶜ.card : ℝ) * (f.e1 (inside n m)ᶜ x l - f.e2 (inside n m)ᶜ x l)) =
    (inside n m)ᶜ.card * f.e2 (inside n m)ᶜ x l - (inside n m)ᶜ.card * f.e1 (inside n m)ᶜ x l)]
  rw [eL]
  have w : ∀ l : ℤ, -(((r - 1) * L : ℕ) : ℤ) < l → l ≤ L → ∃ z : Fin n, z ∉ pos n m d K (inside n m)ᶜ l ∧ z ∈ (inside n m)ᶜ ∧ z ∈ pos n m d K (inside n m)ᶜ (l - 1) := by
    intro l h1 h2
    have e1 : ((rank K l : ℕ) : ℤ) = K + l := by unfold rank; omega
    have e2 : ((rank K (l - 1) : ℕ) : ℤ) = K + l - 1 := by unfold rank; omega
    refine ⟨⟨m + (d - rank K l), by omega⟩, ?_, ?_, ?_⟩
    · rw [s.pos_out (by omega) h2]; simp only [mem_filter, mem_univ, true_and]; omega
    · rw [mem_compl, mem_inside]; dsimp only; omega
    · rw [s.pos_out (by omega) (by omega)]; simp only [mem_filter, mem_univ, true_and]; omega
  refine tele (fun l => mul_nonneg (Nat.cast_nonneg _) (f.e_nonneg x l).1) ?_ ((r - 1) * L + L) (by omega) fun l h1 h2 => ?_
  · obtain ⟨z, z1, z2, _⟩ := w (-(((r - 1) * L : ℕ) : ℤ) + 1) (by omega) (by omega)
    rw [← (f.two hI hx _).h2 z (mem_sdiff.mpr ⟨z2, z1⟩)]; exact f.pt_fl_le hI hx z2 _
  · obtain ⟨z, z1, z2, z3⟩ := w l (by omega) (by omega)
    rw [← (f.two hI hx _).h2 z (mem_sdiff.mpr ⟨z2, z1⟩), ← (f.two hI hx _).h1 z z3]
    exact mul_le_mul_of_nonneg_left (pt_mono (fun σ hσ => f.fl_pred s hσ h1 (by omega)) x z) (Nat.cast_nonneg _)

/-! ## The sum of the influences -/

/-- `Σ |α_x(l)| ≤ C E|T|` and `Σ |l| |α_x(l)| ≤ C E T²` -/
theorem al_le {I : Finset (Fin n)} (hI : IsSide n m I) {x : Fin n} (hx : x ∈ I) :
    ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, |f.al I x l| ≤ 5 * r * avg n m (fun σ => |(f.cut σ : ℝ)|) ∧
      ∑ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, |(l : ℝ)| * |f.al I x l| ≤ 5 * r * avg n m fun σ => (f.cut σ : ℝ) ^ 2 := by
  classical
  have b0 : ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, |f.al I x l| ≤ 5 * r * avg n m fun σ => |f.fl l σ - st l| := fun l hl => by
    rw [mem_Ioc] at hl
    obtain ⟨p1, p2, p3⟩ := s.ratio hI hl.1.le hl.2
    have h := (f.two hI hx l).abs_le (st l) p1 p2
    unfold al
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p3 (avg_nonneg fun _ _ => abs_nonneg _)
  have e : ∀ σ ∈ sides n m, ∀ l ∈ Ioc (-(((r - 1) * L : ℕ) : ℤ)) L, f.fl l σ = if l ≤ f.cut σ then (1 : ℝ) else 0 := fun σ hσ l hl => by
    rw [mem_Ioc] at hl
    unfold fl
    simp only [f.le_cut s hσ hl.1 hl.2]
  have ge : ∀ σ, -(((r - 1) * L : ℕ) : ℤ) ≤ f.cut σ := fun σ => by rw [← f.rowCut_zero]; exact f.rowCut_ge 0 σ
  have le : ∀ σ, f.cut σ ≤ L := fun σ => by rw [← f.rowCut_zero]; exact f.rowCut_le 0 σ
  constructor
  · refine (sum_le_sum b0).trans_eq ?_
    rw [← mul_sum, ← avg_sum]; congr 1
    exact avg_congr fun σ hσ => by
      rw [sum_congr rfl fun l hl => by rw [e σ hσ l hl]]
      exact (layers (ge σ) (le σ) (by omega) (by omega)).1
  · refine (sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (b0 l hl) (abs_nonneg _)).trans ?_
    rw [sum_congr rfl fun l _ => by rw [mul_left_comm, ← avg_mul], ← mul_sum, ← avg_sum]
    refine mul_le_mul_of_nonneg_left (avg_mono fun σ hσ => ?_) (by positivity)
    rw [sum_congr rfl fun l hl => by rw [e σ hσ l hl]]
    exact (layers (ge σ) (le σ) (by omega) (by omega)).2

end Test
end Last
