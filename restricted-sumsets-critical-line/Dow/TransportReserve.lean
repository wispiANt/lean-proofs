module

public import Dow.TransportMatching
public import Dow.Period

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Cyclic pairing averages and removal of balanced relations for matchings. -/

open Finset
namespace Dow
variable {G : Type*} [DecidableEq G] {A B : Finset G}

private theorem cyclic_average (w : G → G → ℕ) (hn : A.Nonempty) (hc : #A = #B)
    {C : ℕ} (h : ∀ f : G → G, Set.InjOn f A → A.image f = B →
      ∑ j ∈ A, w j (f j) ≤ C) :
    ∑ j ∈ A, ∑ b ∈ B, w j b ≤ #A * C := by
  have : NeZero #A := ⟨(card_pos.mpr hn).ne'⟩
  let e : A ≃ ZMod #A := Fintype.equivOfCardEq (by simp [ZMod.card])
  let d : ZMod #A ≃ B := Fintype.equivOfCardEq (by simp [ZMod.card,hc])
  let f (t : ZMod #A) (j : G) := if hj : j ∈ A then (d (e ⟨j,hj⟩ + t)).val else j
  have h1 (t : ZMod #A) : Set.InjOn (f t) A := by
    intro x hx y hy hxy
    simp only [f, dite_eq_left (show x ∈ A from hx), dite_eq_left (show y ∈ A from hy)] at hxy
    exact congrArg Subtype.val (e.injective (add_right_cancel (d.injective (Subtype.ext hxy))))
  have h2 (t : ZMod #A) : A.image (f t) = B := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      simpa only [f,dite_eq_left hj] using (d (e ⟨j,hj⟩ + t)).property
    · rw [card_image_of_injOn (h1 t),hc]
  have h3 (j : G) (hj : j ∈ A) :
      ∑ b ∈ B, w j b = ∑ t : ZMod #A, w j (f t j) := by
    symm
    apply sum_bij (fun t _ => f t j)
    · intro t _
      simpa only [f,dite_eq_left hj] using (d (e ⟨j,hj⟩ + t)).property
    · intro t _ u _ he
      simp only [f,dite_eq_left hj] at he
      exact add_left_cancel (d.injective (Subtype.ext he))
    · intro b hb
      refine ⟨d.symm ⟨b,hb⟩ - e ⟨j,hj⟩,mem_univ _,?_⟩
      simp [f,hj]
    · intros; rfl
  rw [sum_congr rfl h3, sum_comm]
  exact (sum_le_sum (fun t _ => h _ (h1 t) (h2 t))).trans_eq (by simp [ZMod.card])

variable [AddCommGroup G] [Fintype G] {X Y D H : Finset G} {h : ℕ}

theorem matching_average (hd : Degree X Y D 1)
    (hg : Fintype.card G ≤ #X + #Y + h)
    (hA : A ⊆ D) (hB : B ⊆ D) (hab : Disjoint A B)
    (hn : A.Nonempty) (hc : #A = #B) (he : ∑ i ∈ A, i = ∑ i ∈ B, i)
    (hH : H ⊆ D \ (A ∪ B)) :
    ∑ i ∈ H, ∑ j ∈ A, ∑ b ∈ B, loss (fiber X Y i) (j-b) ≤ #A * (2 * #A * h) := by
  rw [sum_comm]
  simp_rw [sum_comm (s := H) (t := B)]
  apply cyclic_average _ hn hc
  intro f hf him
  have hv : ∑ j ∈ A, (j-f j) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero, he, ← him, sum_image hf]
  rw [sum_comm]
  exact (sum_le_sum_of_subset hH).trans (matching_slack hd hg hA hB hab hf him hv)

variable {p : ℕ} [Fact p.Prime]

private theorem cost_lower (E B : Finset (ZMod p)) {j : ZMod p} (hj : j ∉ B)
    (h1 : #B ≤ #E) (h2 : #B + #E ≤ p) :
    #B * #B ≤ 128 * ∑ b ∈ B, loss E (j-b) := by
  by_cases hn : #B < 32
  · have hh : ∑ _b ∈ B, 1 ≤ ∑ b ∈ B, loss E (j-b) := by
      apply sum_le_sum
      intro b hb
      have := card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
      exact prime_loss_pos _ (card_pos.mp (by omega)) (by omega)
        (sub_ne_zero.mpr (by rintro rfl; contradiction))
    simp at hh
    exact Nat.mul_le_mul (by omega) hh
  let T := B.filter fun b => loss E (j-b) ≤ #B/32
  have ht : #T ≤ 1 + 8*(#B/32) := by
    apply le_trans _ (card_nearPeriods E (w := #B/32) (by omega) (by omega) (by omega))
    exact card_le_card_of_injOn (fun b => j-b)
      (fun _ hb => mem_nearPeriods.mpr (mem_filter.mp hb).2)
      (fun _ _ _ _ he => sub_right_inj.mp he)
  have hd : #B ≤ 4 * #(B \ T) := by
    rw [card_sdiff_of_subset (show T ⊆ B from filter_subset _ _)]
    omega
  have hsum : ∑ _b ∈ B \ T, #B ≤ ∑ b ∈ B \ T, 32 * loss E (j-b) := by
    apply sum_le_sum
    intro b hb
    have hnot : ¬loss E (j-b) ≤ #B/32 :=
      fun hx => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hx⟩)
    omega
  rw [sum_const,smul_eq_mul,← mul_sum] at hsum
  have hu := hsum.trans (Nat.mul_le_mul_left 32
    (sum_le_sum_of_subset (f := fun b => loss E (j-b)) sdiff_subset))
  have hh := Nat.mul_le_mul_right (#B) hd
  rw [mul_assoc] at hh
  exact hh.trans ((Nat.mul_le_mul_left 4 hu).trans_eq (by ring))

/-- Size of a balanced relation times its external high-label count. -/
theorem matching_reserve {X Y D A B H : Finset (ZMod p)} (hd : Degree X Y D 1)
    (hg : p ≤ #X + #Y + h)
    (hA : A ⊆ D) (hB : B ⊆ D) (hab : Disjoint A B)
    (hn : A.Nonempty) (hc : #A = #B) (he : ∑ i ∈ A, i = ∑ i ∈ B, i)
    (hH : H ⊆ D \ (A ∪ B))
    (high : ∀ i ∈ H, #A ≤ #(fiber X Y i) ∧ #A + #(fiber X Y i) ≤ p) :
    #H * #A ≤ 256*h := by
  have hu := matching_average hd (h := h) (by simpa using hg) hA hB hab hn hc he hH
  have hl : ∑ _i ∈ H, ∑ _j ∈ A, #A * #A ≤
      ∑ i ∈ H, ∑ j ∈ A, 128 * ∑ b ∈ B, loss (fiber X Y i) (j-b) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨h1,h2⟩ := high i hi
    rw [hc] at h1 h2 ⊢
    exact cost_lower _ _ (disjoint_left.mp hab hj) h1 h2
  simp only [sum_const,smul_eq_mul,← mul_sum] at hl
  have hh := hl.trans (Nat.mul_le_mul_left 128 hu)
  have hn' := card_pos.mpr hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hn' hn')
  convert hh using 1 <;> ring

private theorem maximal_relation (S : Finset G) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ #A = #B ∧
      (∑ i ∈ A, i) = (∑ i ∈ B, i) ∧
      ∀ k, (#(S \ (A ∪ B))).choose k ≤ Fintype.card G := by
  classical
  let R := (S.powerset ×ˢ S.powerset).filter fun t =>
    Disjoint t.1 t.2 ∧ #t.1 = #t.2 ∧ (∑ i ∈ t.1, i) = (∑ i ∈ t.2, i)
  have hr : R.Nonempty := ⟨(∅,∅), by simp [R]⟩
  obtain ⟨⟨A,B⟩,hm,hmax⟩ := exists_max_image R (fun t => #t.1) hr
  simp only [R,mem_filter,mem_product,mem_powerset] at hm
  obtain ⟨⟨ha,hb⟩,hd,hc,he⟩ := hm
  refine ⟨A,ha,B,hb,hd,hc,he,fun k => layer_bound _ ?_ k⟩
  intro U hu V hv huv hc' he' hn
  have hAU : Disjoint A U := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp (hu hi')).2 (mem_union_left _ hi)
  have hBV : Disjoint B V := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp (hv hi')).2 (mem_union_right _ hi)
  have hm : (A ∪ U,B ∪ V) ∈ R := by
    simp only [R,mem_filter,mem_product,mem_powerset]
    refine ⟨⟨union_subset ha (hu.trans sdiff_subset),union_subset hb (hv.trans sdiff_subset)⟩,
      ?_,?_,?_⟩
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨hd,disjoint_left.mpr fun i hi hi' =>
        (mem_sdiff.mp (hv hi')).2 (mem_union_left _ hi)⟩,
        ⟨disjoint_left.mpr fun i hi hi' =>
        (mem_sdiff.mp (hu hi)).2 (mem_union_right _ hi'),huv⟩⟩
    · rw [card_union_of_disjoint hAU,card_union_of_disjoint hBV,hc,hc']
    · rw [sum_union hAU,sum_union hBV,he,he']
  have h : #(A ∪ U) ≤ #A := hmax _ hm
  rw [card_union_of_disjoint hAU] at h
  have := card_pos.mpr hn
  omega

/-- The near-binomial bound in the logarithmic window. High labels can
include all multiplicities between the label count and its complement. -/
theorem matching_window {X Y D H : Finset (ZMod p)} (hd : Degree X Y D 1)
    (hg : p ≤ #X + #Y + h) (hh : h ≤ #D) (hH : H ⊆ D)
    (h1 : 2048 ≤ #H) (h2 : #D ≤ 2 * #H)
    (high : ∀ i ∈ H, #D ≤ #(fiber X Y i) ∧ #D + #(fiber X Y i) ≤ p) :
    ∃ S ⊆ D, #D ≤ #S + 4096 ∧ ∀ k, (#S).choose k ≤ p := by
  obtain ⟨P,hP,hcP⟩ := exists_subset_card_eq h1
  obtain ⟨A,ha,B,hb,hdj,hc,he,hl⟩ := maximal_relation (D \ P)
  have hsub := union_subset ha hb
  have hAD := ha.trans sdiff_subset
  have hBD := hb.trans sdiff_subset
  have hu := card_union_of_disjoint hdj
  have hx : #A ≤ 1024 := by
    by_cases hn : A.Nonempty
    · have hcost (T : Finset (ZMod p)) (ht : T ⊆ H) (ht' : T ⊆ D \ (A ∪ B)) :
          #T * #A ≤ 256*h := by
        apply matching_reserve hd hg hAD hBD hdj hn hc he ht'
        intro i hi
        obtain ⟨ha',hb'⟩ := high i (ht hi)
        have := card_le_card hAD
        omega
      have hp := hcost P hP (fun i hi => mem_sdiff.mpr ⟨hH (hP hi),
        fun h' => (mem_sdiff.mp (hsub h')).2 hi⟩)
      rw [hcP] at hp
      have hy := hcost (H \ (A ∪ B)) sdiff_subset (sdiff_subset_sdiff hH Subset.rfl)
      have hs := le_card_sdiff (A ∪ B) H
      have hlo : #D ≤ 4 * #(H \ (A ∪ B)) := by omega
      have hh' := Nat.mul_le_mul_right (#A) hlo
      rw [mul_assoc] at hh'
      apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (hn.mono hAD))
      omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  refine ⟨_,sdiff_subset.trans sdiff_subset,?_,fun k => (hl k).trans_eq (ZMod.card p)⟩
  rw [card_sdiff_of_subset hsub,card_sdiff_of_subset (hP.trans hH)]
  omega

private lemma central_lower (n : ℕ) : 2^n ≤ n.centralBinom := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ]
    calc
      _ = (2 * (n+1)) * 2^n := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

/-- Squaring the central binomial recurrence gives the square-root saving. -/
private lemma central_squared (n : ℕ) (hn : 1 ≤ n) :
    16^n ≤ 4*n*n.centralBinom^2 := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [pow_succ]
    calc
      _ ≤ (n+1)*(4*n*n.centralBinom^2*16) := by gcongr
      _ ≤ 4*(2*(2*n+1)*n.centralBinom)^2 := by
        nlinarith only [show 0 ≤ n.centralBinom^2 by positivity]
      _ = _ := by rw [← Nat.succ_mul_centralBinom_succ, Nat.succ_eq_add_one]; ring

theorem layer_log_bound {s p : ℕ} (hs : ∀ k, s.choose k ≤ p) :
    2*s ≤ 2*Nat.log 2 p + Nat.log 2 (Nat.log 2 p) + 7 := by
  let n := s/2
  by_cases hn : 1 ≤ n
  · have hb : n.centralBinom ≤ p := (Nat.choose_le_choose n (by omega : 2*n ≤ s)).trans (hs n)
    have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ((central_lower n).trans hb)
    have hn' := hl.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 p)).le
    have hp := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
    have hq := (central_squared n hn).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn')
      (Nat.pow_le_pow_left (hb.trans hp) 2))
    rw [show 16 = (2:ℕ)^4 by decide, ← pow_mul, show 4 * 2^(Nat.log 2 (Nat.log 2 p)).succ =
      2^(2 + (Nat.log 2 (Nat.log 2 p)).succ) by rw [pow_add]; rfl,
      ← pow_mul, ← pow_add] at hq
    have := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hq
    omega
  · omega

/-- The matching threshold estimate, in binary logarithms rounded down. -/
theorem matching_window_log {X Y D H : Finset (ZMod p)} (hd : Degree X Y D 1)
    (hg : p ≤ #X + #Y + h) (hh : h ≤ #D) (hH : H ⊆ D)
    (h1 : 2048 ≤ #H) (h2 : #D ≤ 2 * #H)
    (high : ∀ i ∈ H, #D ≤ #(fiber X Y i) ∧ #D + #(fiber X Y i) ≤ p) :
    2 * #D ≤ 2 * Nat.log 2 p + Nat.log 2 (Nat.log 2 p) + 8199 := by
  obtain ⟨S,_,hS,hk⟩ := matching_window hd hg hh hH h1 h2 high
  have := layer_log_bound hk
  omega

end Dow
