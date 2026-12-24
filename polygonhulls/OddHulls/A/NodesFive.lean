module

public import OddHulls.A.Nodes

/-! Nodes for `k = 5`. The masses are the exact projections `wt` of `Nodes.lean`, so no
table of projections is needed. The finite part is a classification of the direction sets in `ZMod 10`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.A
open Real Set
open Chains (ang rad ang_facts)

/-! ### Direction sets -/

/-- The directions of one parity. -/
def side5 (z : ZMod (2 * 5)) : Finset (ZMod (2 * 5)) := {z, z + 2, z + 4, z + 6, z + 8}

def row (b : ZMod (2 * 5)) : Finset (ZMod (2 * 5)) := {b - 2, b, b + 2}
def fork (b : ZMod (2 * 5)) : Finset (ZMod (2 * 5)) := {b - 1, b + 1, b + 5}
def four (b : ZMod (2 * 5)) : Finset (ZMod (2 * 5)) := {b - 1, b + 1, b - 3, b + 3}

theorem miss_two : ∀ z, ∀ x ∈ side5 z, ∀ y ∈ side5 z, x ≠ y → ∃ b, side5 z \ {x, y} = row b ∨ side5 z \ {x, y} = fork b := by
  decide +kernel

theorem miss_one : ∀ z, ∀ x ∈ side5 z, side5 z \ {x} = four (x + 5) := by decide +kernel

theorem side5_card : ∀ z, (side5 z).card = 5 := by decide
theorem row_card : ∀ b, (row b).card = 3 := by decide
theorem fork_card : ∀ b, (fork b).card = 3 := by decide
theorem four_card : ∀ b, (four b).card = 4 := by decide
theorem row_ne_fork : ∀ b d, row b ≠ fork d := by decide
theorem fork_inj : ∀ b d, fork b = fork d → b = d := by decide

theorem three_cases {z : ZMod (2 * 5)} {O : Finset (ZMod (2 * 5))} (h : O ⊆ side5 z) (hO : O.card = 3) :
    ∃ b, O = row b ∨ O = fork b := by
  have hc := Finset.card_sdiff_of_subset h
  rw [side5_card, hO] at hc
  obtain ⟨x, y, hxy, e⟩ := Finset.card_eq_two.mp hc
  have hx : ∀ a ∈ ({x, y} : Finset _), a ∈ side5 z := fun a ha => (Finset.mem_sdiff.mp (e ▸ ha)).1
  rw [← Finset.sdiff_sdiff_eq_self h, e]
  exact miss_two z x (hx x (by simp)) y (hx y (by simp)) hxy

theorem four_cases {z : ZMod (2 * 5)} {O : Finset (ZMod (2 * 5))} (h : O ⊆ side5 z) (hO : O.card = 4) :
    ∃ b, O = four b := by
  have hc := Finset.card_sdiff_of_subset h
  rw [side5_card, hO] at hc
  obtain ⟨x, e⟩ := Finset.card_eq_one.mp hc
  have hx : x ∈ side5 z := (Finset.mem_sdiff.mp (e ▸ Finset.mem_singleton_self x)).1
  rw [← Finset.sdiff_sdiff_eq_self h, e]
  exact ⟨_, miss_one z x hx⟩

theorem mem_side5 {d z : ℤ} (h : (d - z) % 2 = 0) : (d : ZMod (2 * 5)) ∈ side5 (z : ZMod (2 * 5)) := by
  obtain ⟨j, hj, hd⟩ : ∃ j : ℤ, (j = 0 ∨ j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8) ∧ d ≡ z + j [ZMOD 2 * (5 : ℕ)] := by
    refine ⟨(d - z) % 10, by omega, ?_⟩
    unfold Int.ModEq; push_cast; omega
  rw [← cast_eq] at hd
  rw [hd]
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp [side5]

/-! ### Numbers -/

theorem five_facts : 4 * si 5 ^ 2 + 2 * si 5 = 1 ∧ 0.309016 < si 5 ∧ si 5 < 0.309018 ∧ 0.951055 < co 5 ∧ co 5 < 0.951058 ∧
    si 5 ^ 2 + co 5 ^ 2 = 1 ∧ si 5 * cos (ang 5) = 1 / 4 ∧ cos (2 * ang 5) = si 5 ∧ cos (3 * ang 5) = -si 5 ∧
    cos (5 * ang 5) = -1 := by
  obtain ⟨s0, s1, c0, hsc, hct, -⟩ := sc_facts (k := 5) le_rfl
  have hka : 5 * ang 5 = π := by exact_mod_cast Chains.k_ang (k := 5) le_rfl
  have h2 : cos (2 * ang 5) = si 5 := by
    rw [show 2 * ang 5 = π / 2 - ang 5 / 2 by linarith, cos_pi_div_two_sub]; rfl
  have hs : 4 * si 5 ^ 2 + 2 * si 5 = 1 := by
    have h := h2
    rw [cos_two_mul, hct] at h
    have : (4 * si 5 ^ 2 + 2 * si 5 - 1) * ((2 * si 5 + 1) * (si 5 - 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · rcases mul_eq_zero.mp h with h | h <;> linarith
  have l1 : 0.309016 < si 5 := by nlinarith
  have l2 : si 5 < 0.309018 := by nlinarith
  refine ⟨hs, l1, l2, by nlinarith, by nlinarith, hsc, ?_, h2, ?_, by rw [hka, cos_pi]⟩
  · rw [hct]; linear_combination (1 / 4 - si 5 / 2) * hs
  · rw [show 3 * ang 5 = π - 2 * ang 5 by linarith, cos_pi_sub, h2]

/-- Weight of direction `b + q` for a node moved towards `b`. -/
theorem wt_at (b : ZMod (2 * 5)) (q : ℤ) :
    wt 5 (b.val : ℤ) (b + (q : ZMod (2 * 5))) = (1 - si 5 * cos (q * ang 5)) / (2 * co 5) := by
  rw [← wt_cast le_rfl]; congr 1; push_cast; rw [ZMod.natCast_zmod_val]

theorem wt_vals (b : ZMod (2 * 5)) : wt 5 (b.val : ℤ) b = (1 - si 5) / (2 * co 5) ∧
    wt 5 (b.val : ℤ) (b + 1) = 3 / 4 / (2 * co 5) ∧ wt 5 (b.val : ℤ) (b - 1) = 3 / 4 / (2 * co 5) ∧
    wt 5 (b.val : ℤ) (b + 2) = (1 - si 5 ^ 2) / (2 * co 5) ∧ wt 5 (b.val : ℤ) (b - 2) = (1 - si 5 ^ 2) / (2 * co 5) ∧
    wt 5 (b.val : ℤ) (b + 3) = (1 + si 5 ^ 2) / (2 * co 5) ∧ wt 5 (b.val : ℤ) (b - 3) = (1 + si 5 ^ 2) / (2 * co 5) ∧
    wt 5 (b.val : ℤ) (b + 5) = (1 + si 5) / (2 * co 5) := by
  obtain ⟨-, -, -, -, -, -, h1, h2, h3, h5⟩ := five_facts
  have W := wt_at b
  have e0 := W 0; have e1 := W 1; have e1' := W (-1); have e2 := W 2; have e2' := W (-2)
  have e3 := W 3; have e3' := W (-3); have e5 := W 5
  push_cast at e0 e1 e1' e2 e2' e3 e3' e5
  simp only [zero_mul, cos_zero, add_zero, one_mul, neg_mul, cos_neg, h1, h2, h3, h5, ← sub_eq_add_neg] at e0 e1 e1' e2 e2' e3 e3' e5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; ring
  · rw [e1]; ring
  · rw [e1']; ring
  · rw [e2]; ring
  · rw [e2']; ring
  · rw [e3]; ring
  · rw [e3']; ring
  · rw [e5]; ring

/-- The three totals and the four local bounds. -/
theorem five_bounds : 0.2244 ≤ 2 * loss 5 ∧
    (1 - si 5) / (2 * co 5) + 2 * ((1 - si 5 ^ 2) / (2 * co 5)) ≤ 3 * (co 5 / 2) + loss 5 - 2 * loss 5 ∧
    2 * (3 / 4 / (2 * co 5)) + (1 + si 5) / (2 * co 5) ≤ 3 * (co 5 / 2) + loss 5 - 0.062 ∧
    2 * (3 / 4 / (2 * co 5)) + 2 * ((1 + si 5 ^ 2) / (2 * co 5)) ≤ 4 * (co 5 / 2) + 2 * loss 5 - 0.062 ∧
    5 * (1 / (2 * co 5)) ≤ 5 * (co 5 / 2) + 3 * loss 5 - 0.062 := by
  obtain ⟨hs, l1, l2, l3, l4, hsc, -⟩ := five_facts
  have c0 : 0 < co 5 := by linarith
  have key : ∀ x y : ℝ, x * (2 * co 5) ≤ y * (2 * co 5) → x ≤ y := fun x y h => le_of_mul_le_mul_right h (by linarith)
  have L : loss 5 * (2 * co 5) = si 5 * (1 - si 5) := by unfold loss; field_simp
  have D : ∀ x : ℝ, x / (2 * co 5) * (2 * co 5) = x := fun x => by field_simp
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩ <;>
    simp only [add_mul, sub_mul, mul_assoc, D, L] <;> nlinarith

/-! ### The local plan -/

/-- Everything asked of one cell. -/
structure Good (O : Finset (ZMod (2 * 5))) (Y : Point) (M : ZMod (2 * 5) → ℝ) : Prop where
  plan : Plan 5 O Y M
  fork : ∀ d : ℤ, O = fork d → Y = (si 5 / 2) • unit (d * ang 5) ∧ M (d + 5) = (1 + si 5) / (2 * co 5)
  sum : ∑ x ∈ O, M x ≤ O.card * (co 5 / 2) + (O.card - 2) * loss 5 + if 3 ≤ O.card then -0.062 else 0
  row : ∀ d, O = row d → ∑ x ∈ O, M x ≤ O.card * (co 5 / 2) + (O.card - 2) * loss 5 + -(2 * loss 5)

theorem good {O : Finset (ZMod (2 * 5))} {z : ℤ} (hp : 0 < O.card)
    (par : ∀ x ∈ O, ∃ d : ℤ, (d - z) % 2 = 0 ∧ (d : ZMod (2 * 5)) = x) : ∃ Y M, Good O Y M := by
  have h5 : 5 ≤ 5 := le_rfl
  have ho : Odd 5 := by decide
  have sub : O ⊆ side5 z := fun x hx => by obtain ⟨d, hd, rfl⟩ := par x hx; exact mem_side5 hd
  have hc : O.card ≤ 5 := (Finset.card_le_card sub).trans_eq (side5_card _)
  obtain ⟨b1, b2, b3, b4, b5⟩ := five_bounds
  have nf : O.card ≠ 3 → ∀ d, O ≠ A.fork d := fun h d e => h (by rw [e, fork_card])
  have nr : O.card ≠ 3 → ∀ d, O ≠ A.row d := fun h d e => h (by rw [e, row_card])
  have hc' : O.card = 1 ∨ O.card = 2 ∨ O.card = 3 ∨ O.card = 4 ∨ O.card = 5 := by omega
  rcases hc' with h | h | h | h | h
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨d, -, rfl⟩ := par x (by simp)
    refine ⟨_, _, plan_one h5 d, fun e he => absurd he (nf (by omega) _), ?_, fun e he => absurd he (nr (by omega) _)⟩
    simp only [Finset.sum_singleton, Finset.card_singleton]
    rw [(sc_facts h5).2.2.2.2.2.1]; norm_num
  · obtain ⟨Y, hY⟩ := plan_two h5 ho h par
    refine ⟨Y, _, hY, fun e he => absurd he (nf (by omega) _), ?_, fun e he => absurd he (nr (by omega) _)⟩
    rw [Finset.sum_const, h, nsmul_eq_mul]; norm_num
  · obtain ⟨b, hb⟩ := three_cases sub h
    obtain ⟨w0, w1, w1', w2, w2', -, -, w5⟩ := wt_vals b
    have P := plan_shift h5 (b.val : ℤ) (O := O) (by omega)
    have d1 : ∀ b : ZMod (2 * 5), b - 2 ∉ ({b, b + 2} : Finset _) ∧ b ∉ ({b + 2} : Finset (ZMod (2 * 5))) := by decide
    have d2 : ∀ b : ZMod (2 * 5), b - 1 ∉ ({b + 1, b + 5} : Finset _) ∧ b + 1 ∉ ({b + 5} : Finset (ZMod (2 * 5))) := by decide
    rcases hb with hb | hb
    · have S : ∑ x ∈ O, wt 5 (b.val : ℤ) x ≤ O.card * (co 5 / 2) + (O.card - 2) * loss 5 + -(2 * loss 5) := by
        rw [h, hb, A.row, Finset.sum_insert (d1 b).1, Finset.sum_insert (d1 b).2, Finset.sum_singleton, w0, w2, w2']
        push_cast; linarith
      refine ⟨_, _, P, fun d hd => absurd (hb.symm.trans hd) (row_ne_fork _ _), S.trans ?_, fun _ _ => S⟩
      rw [ite_eq_left (by omega)]; linarith
    · refine ⟨_, _, P, fun d hd => ?_, ?_, fun d hd => absurd (hd.symm.trans hb) (row_ne_fork _ _)⟩
      · obtain rfl := fork_inj _ _ (hb.symm.trans hd)
        exact ⟨by rw [unit_period h5 (cast_eq.mp (show (((d : ZMod (2 * 5)).val : ℤ) : ZMod (2 * 5)) = d by simp))], w5⟩
      · rw [h, ite_eq_left le_rfl, hb, A.fork, Finset.sum_insert (d2 b).1, Finset.sum_insert (d2 b).2, Finset.sum_singleton, w1, w1', w5]
        push_cast; linarith
  · obtain ⟨b, hb⟩ := four_cases sub h
    obtain ⟨-, w1, w1', -, -, w3, w3', -⟩ := wt_vals b
    have d3 : ∀ b : ZMod (2 * 5), b - 1 ∉ ({b + 1, b - 3, b + 3} : Finset _) ∧ b + 1 ∉ ({b - 3, b + 3} : Finset _) ∧
      b - 3 ∉ ({b + 3} : Finset (ZMod (2 * 5))) := by decide
    refine ⟨_, _, plan_shift h5 (b.val : ℤ) (by omega), fun e he => absurd he (nf (by omega) _), ?_,
      fun e he => absurd he (nr (by omega) _)⟩
    rw [h, ite_eq_left (by omega), hb, A.four, Finset.sum_insert (d3 b).1, Finset.sum_insert (d3 b).2.1, Finset.sum_insert (d3 b).2.2,
      Finset.sum_singleton, w1, w1', w3, w3']
    push_cast; linarith
  · refine ⟨_, _, plan_center h5 (by omega), fun e he => absurd he (nf (by omega) _), ?_,
      fun e he => absurd he (nr (by omega) _)⟩
    rw [Finset.sum_const, h, ite_eq_left (by omega), nsmul_eq_mul]; push_cast; linarith

theorem nodes_five : Target.nodes_five := by
  intro m P σ u v h hm A T
  have h5 : 5 ≤ 5 := le_rfl
  have ho : Odd 5 := by decide
  choose Y M G using fun i => good (out_pos h5 ho A T hm i) (out_parity h5 ho T (i := i))
  obtain ⟨N, hN⟩ := nodes_of_plans h5 ho A T Y M fun i => (G i).plan
  have b1 := five_bounds.1
  have tot := total h5 ho A T (fun i => ∑ x ∈ out u v h 5 i, M i x)
  refine ⟨_, _, N, fun i d hd => ?_, ?_, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := (G i).fork d hd
    refine ⟨by rw [g1], fun e he => ?_⟩
    have : (dir u h 5 i e : ZMod (2 * 5)) = d + 5 := by
      rcases he with ⟨rfl, he⟩ | ⟨rfl, he⟩
      · simpa [dir] using he
      · simpa [dir, Step.ne (T.step e)] using he
    change M i _ = _
    rw [this, g2]
  · rw [hN]
    have := tot (fun _ => 0) fun i => (G i).sum.trans (by gcongr; split_ifs <;> norm_num)
    rw [Finset.sum_const_zero] at this
    linarith
  · rintro ⟨i, hi⟩
    rw [hN]
    have := tot _ fun i => (G i).sum
    have h2 : ∑ i, (if 3 ≤ (out u v h 5 i).card then (-0.062 : ℝ) else 0) ≤ -0.062 := by
      refine (Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ {i}) fun j _ _ => ?_).trans ?_
      · split_ifs <;> norm_num
      · rw [Finset.sum_singleton, ite_eq_left hi]
    linarith
  · rintro ⟨i, d, hi, -⟩
    rw [hN]
    have := tot (fun j => if j = i then -(2 * loss 5) else 0) fun j => by
      split_ifs with hj
      · subst hj; exact (G j).row d hi
      · exact (G j).sum.trans (by gcongr; split_ifs <;> norm_num)
    rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i)] at this
    linarith

end OddHulls.A
