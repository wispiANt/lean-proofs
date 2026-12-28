module

public import StarProof.LastStretch.Removal
public import StarProof.LastStretch.LowerB

@[expose] public section

/-! Lemmas copied unchanged from the modules CaseA, CaseB, CaseC2, Tail, SelectNum, Select and BadEvent of
earlier work on this problem (that package needs them for its own constants, here only these parts are used). -/
open Finset
namespace StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {I : Finset ι} {V P : Finset ℕ} {D : ι → Finset ℕ → Prop}
  {u l v w d c : ℕ} {F : Finset ℕ → ℝ} {i : ι}

theorem div_sq_le {c X Y : ℝ} (hc : 0 < c) (h : c^2 * X ≤ Y) : X ≤ Y * (1/c)^2 := by
  have : Y * (1/c)^2 = Y / c^2 := by field_simp
  rw [this, le_div_iff₀ (by positivity)]; linarith

theorem inc_lin {c : ℕ → ℝ} (h : ∀ x ∈ V, ∀ y ∈ V, x < y → c x ≤ c y) : Inc V (lin c) := by
  intro A hA x hx y hy hyA hxy
  unfold lin
  rw [sum_insert fun e => hyA (mem_of_mem_erase e), ← add_sum_erase _ _ hx]
  linarith [h x (hA hx) y hy hxy]

theorem inc_coef (hu : 1 ≤ u) (hV : u < V.card) (hF : Inc V F) : Inc V (lin (coef V u F)) := by
  refine inc_lin fun x hx y hy hxy => ?_
  have h1 : deg V u F x ≤ deg V u F y := deg_mono hF hx hy hxy (by omega)
  have h2 : (0:ℝ) < V.card - u := by
    have : (u:ℝ) < V.card := by exact_mod_cast hV
    linarith
  have h3 : (0:ℝ) ≤ V.card - 1 := by
    have : (1:ℝ) ≤ V.card := by exact_mod_cast (by omega : 1 ≤ V.card)
    linarith
  unfold coef
  gcongr

/-- the linear part of a mean is the mean of the linear parts -/
theorem lin_mn (I : Finset ι) (A : Finset ℕ) :
    lin (coef V u (mn D I)) A = (∑ j ∈ I, lin (coef V u (ms D j)) A) / I.card := by
  have h1 : ∀ x, coef V u (mn D I) x = (∑ j ∈ I, coef V u (ms D j) x) / I.card := by
    intro x
    unfold coef
    have : deg V u (mn D I) x = (∑ j ∈ I, deg V u (ms D j) x) / I.card := by
      unfold deg mn
      rw [← avg_sum]
      simp only [div_eq_mul_inv]
      exact avg_mul_right _
    rw [this, avg_mn, ← mul_sum, sum_sub_distrib]; ring
  unfold lin
  rw [sum_congr rfl fun x _ => h1 x, ← sum_div, sum_comm]

namespace Gr
variable (h : Gr V l u v w)
include h

theorem mean_le (hF : Inc V F) : avg (V.erase v) u F ≤ avg V u F := by
  have h1 := h.split_v F
  have h2 := h.mean_v hF
  rw [h.ld_eq] at h2
  have : 0 ≤ 1/(l:ℝ) := by have := h.lR; positivity
  rw [h1]; nlinarith

end Gr

theorem sz_const {κ : Type*} (d : ℕ) (l : List κ) : sz (fun _ : κ => d) l = l.length * d := by
  induction l with
  | nil => simp [sz]
  | cons i l ih => rw [sz_cons, ih, List.length_cons]; ring

/-- exponential moment over a random ground set, from Lemma 2(a) and Jensen -/
theorem exp_moment {κ : Type*} {l : List κ} {φ : κ → Finset ℕ → ℝ} (hc : c ≤ V.card) (hl : l.length * d ≤ c)
    (hφ : ∀ i ∈ l, Inc V (φ i)) :
    avg V c (fun C => Real.exp ((l.map fun i => avg C d (φ i)).sum)) ≤
      (l.map fun i => avg V d (fun A => Real.exp (φ i A))).prod := by
  have h1 : avg V c (fun C => Real.exp ((l.map fun i => avg C d (φ i)).sum)) ≤
      avg V c (fun C => pr (fun _ => 1) (fun _ => d) (fun i A => Real.exp (φ i A)) l C) :=
    avg_mono fun C _ hCc => jensen (d := fun _ => d) φ l C (by rw [sz_const, hCc]; exact hl)
  refine h1.trans ?_
  have h2 := pr_tower (fun _ => d) (fun i A => Real.exp (φ i A)) l V (V.card - c)
    (by rw [sz_const]; omega)
  rw [avg_compl (by omega) (fun C => pr (fun _ => 1) (fun _ => d) (fun i A => Real.exp (φ i A)) l C),
    show V.card - (V.card - c) = c by omega] at h2
  rw [h2]
  exact pr_le_inc l V (by rw [sz_const]; omega) (fun _ _ _ => (Real.exp_pos _).le)
    fun i hi A hA x hx y hy hyA hxy => Real.exp_le_exp.mpr (hφ i hi A hA x hx y hy hyA hxy)

theorem pr_exists {ι : Type*} [DecidableEq ι] {G : Finset ℕ → ℝ} {d : ι → ℕ} {g : ι → Finset ℕ → ℝ}
    (hG : ∀ A, 0 ≤ G A) (hg : ∀ i A, 0 ≤ g i A) : ∀ (l : List ι) (V : Finset ℕ), l.Nodup →
    0 < pr G d g l V → ∃ Q : ι → Finset ℕ, (∀ i ∈ l, Q i ⊆ V ∧ (Q i).card = d i ∧ g i (Q i) ≠ 0) ∧
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (Q i) (Q j)) ∧
      ∃ C ⊆ V, 0 < G C ∧ C.card = V.card - sz d l ∧ ∀ i ∈ l, Disjoint (Q i) C := by
  intro l
  induction l with
  | nil => intro V _ h; exact ⟨fun _ => ∅, by simp, by simp, V, Subset.rfl, h, by simp [sz], by simp⟩
  | cons i l ih =>
    intro V hl h
    obtain ⟨hil, hl⟩ := List.nodup_cons.mp hl
    have : ∃ P ⊆ V, P.card = d i ∧ 0 < g i P * pr G d g l (V \ P) := by
      by_contra hn
      push Not at hn
      have h1 : pr G d g (i :: l) V ≤ avg V (d i) (fun _ => 0) := avg_mono hn
      have h2 : avg V (d i) (fun _ => (0:ℝ)) = 0 := by unfold avg; simp
      linarith
    obtain ⟨P, hP, hc, hpos⟩ := this
    have h0 := pr_nonneg (d := d) (l := l) hG (fun i _ => hg i) (V \ P)
    have h1 : 0 < pr G d g l (V \ P) := lt_of_le_of_ne h0 fun e => by rw [← e, mul_zero] at hpos; exact lt_irrefl _ hpos
    have h2 : g i P ≠ 0 := fun e => by rw [e, zero_mul] at hpos; exact lt_irrefl _ hpos
    obtain ⟨Q, q1, q2, C, c1, c2, c3, c4⟩ := ih (V \ P) hl h1
    have hne : ∀ j ∈ l, j ≠ i := fun j hj e => hil (e ▸ hj)
    refine ⟨fun j => if j = i then P else Q j, ?_, ?_, C, c1.trans sdiff_subset, c2, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simpa using ⟨hP, hc, h2⟩
      · obtain ⟨a, b, c⟩ := q1 j hj
        simpa [hne j hj] using ⟨a.trans sdiff_subset, b, c⟩
    · intro j hj k hk hjk
      rcases List.mem_cons.mp hj with rfl | hj1 <;> rcases List.mem_cons.mp hk with rfl | hk1
      · exact absurd rfl hjk
      · simp only [ite_true, ite_eq_right (hne k hk1)]
        exact (disjoint_of_subset_left (q1 k hk1).1 sdiff_disjoint).symm
      · simp only [ite_true, ite_eq_right (hne j hj1)]
        exact disjoint_of_subset_left (q1 j hj1).1 sdiff_disjoint
      · simp only [ite_eq_right (hne j hj1), ite_eq_right (hne k hk1)]
        exact q2 j hj1 k hk1 hjk
    · rw [c3, card_rest hP hc, sz_cons, Nat.sub_sub]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp only [ite_true]
        exact (disjoint_of_subset_left c1 sdiff_disjoint).symm
      · simp only [ite_eq_right (hne j hj)]
        exact c4 j hj

theorem Rainbow.union {R S : Finset ι} {V U : Finset ℕ} {Q : ι → Finset ℕ} {W : Finset ℕ}
    (hU : U ⊆ V) (hW : W ⊆ V) (hQ : ∀ i ∈ S, Q i ⊆ U ∧ (Q i).card = d ∧ D i (Q i))
    (hQd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (Q i) (Q j)) (hQW : ∀ i ∈ S, Disjoint (Q i) W)
    (h : Rainbow d R W D) (hI : ∀ i ∈ I, i ∈ S ∨ i ∈ R) : Rainbow d I V D := by
  classical
  obtain ⟨P, p1, p2⟩ := h
  have hR : ∀ i ∈ I, i ∉ S → i ∈ R := fun i hi h => (hI i hi).resolve_left h
  refine ⟨fun i => if i ∈ S then Q i else P i, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · by_cases h : i ∈ S
    · simpa [h] using ⟨(hQ i h).1.trans hU, (hQ i h).2⟩
    · obtain ⟨a, b, c⟩ := p1 i (hR i hi h)
      simpa [h] using ⟨a.trans hW, b, c⟩
  · by_cases h : i ∈ S <;> by_cases h' : j ∈ S
    · simpa [h, h'] using hQd i h j h' hij
    · simpa [h, h'] using disjoint_of_subset_right (p1 j (hR j hj h')).1 (hQW i h)
    · simpa [h, h'] using (disjoint_of_subset_right (p1 i (hR i hi h)).1 (hQW j h')).symm
    · simpa [h, h'] using p2 i (hR i hi h) j (hR j hj h') hij

open Classical in
theorem contain_prob {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) : ∀ (T V : Finset ℕ) (a : ℕ), T ⊆ V → a ≤ V.card →
    (a:ℝ) ≤ κ * V.card → avg V a (fun W => if T ⊆ W then (1:ℝ) else 0) ≤ κ ^ T.card := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro V a _ ha _; simp [avg_const ha]
  | insert p T hp ih =>
    intro V a hT ha hκ
    have hpV : p ∈ V := hT (mem_insert_self _ _)
    have hc : (V.erase p).card + 1 = V.card := card_erase_add_one hpV
    have hV0 : (0:ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
    have h1 := split_all hpV ha (fun W => if insert p T ⊆ W then (1:ℝ) else 0)
    have h2 : avg (V.erase p) a (fun W => if insert p T ⊆ W then (1:ℝ) else 0) = 0 ∨ a = V.card := by
      rcases ha.eq_or_lt with h | h
      · exact Or.inr h
      · left
        refine (avg_congr (g := fun _ => 0) fun W hW _ => ite_eq_right fun e => ?_).trans
          (avg_const (V := V.erase p) (a := a) (by omega) 0)
        exact (mem_erase.mp (hW (e (mem_insert_self _ _)))).1 rfl
    have h3 : ((V.card:ℝ) - a) * avg (V.erase p) a (fun W => if insert p T ⊆ W then (1:ℝ) else 0) = 0 := by
      rcases h2 with h | h
      · rw [h, mul_zero]
      · rw [h]; simp
    rw [h3, add_zero] at h1
    rw [card_insert_of_notMem hp, pow_succ]
    refine le_of_mul_le_mul_left ?_ hV0
    rw [h1]
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp only [Nat.cast_zero, zero_mul]; positivity
    have h4 : avg (V.erase p) (a-1) (fun A => if insert p T ⊆ insert p A then (1:ℝ) else 0) ≤ κ ^ T.card := by
      rw [avg_congr (g := fun A => if T ⊆ A then (1:ℝ) else 0)]
      · refine ih (V.erase p) (a-1) (fun x hx => mem_erase.mpr ⟨fun e => hp (e ▸ hx),
          hT (mem_insert_of_mem hx)⟩) (by omega) ?_
        rw [Nat.cast_sub h0]
        have : ((V.erase p).card : ℝ) = V.card - 1 := by rw [← hc]; push_cast; ring
        rw [this]; push_cast; linarith
      · intro A _ _
        have : insert p T ⊆ insert p A ↔ T ⊆ A := insert_subset_insert_iff hp
        simp only [this]
    have h5 : 0 ≤ κ ^ T.card := by positivity
    calc (a:ℝ) * _ ≤ (κ * V.card) * κ ^ T.card := mul_le_mul hκ h4
          (avg_nonneg fun _ _ _ => by split_ifs <;> norm_num) (by positivity)
      _ = _ := by ring

end StarProofLastStretch
