module

public import OddHulls.D.Stars

/-! Stars whose vector `f` is fixed relative to the junction: `f` a unit vector between two lines, and the special
case with its mirror image. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open Real
open Chains (ang rad)
open EvenHulls (det dot)

def fixedOK (S K : ℕ → ℕ) (H : ℕ) (P : List (List (ℕ × ℕ))) : Bool :=
  [0, 1, 2, 3, 4].all fun z : ℕ => chords (S z) (K z) H (P.getD z [])

theorem fixed_star {S K : ℕ → ℕ} {H L D EX F₀ m : ℕ} {P : List (List (ℕ × ℕ))} (hP : fixedOK S K H P = true)
    (hr : rowsOK D EX F₀ false (look P) = true) (hF : 1545086 * L ≤ F₀ * 10 ^ 6) (hL : H ≤ L ^ 2) {q extra X : ℝ} {one : Prop}
    {f : Point} (hm : 14 ≤ m) (hS : Star 5 (1 / 2) N5 ⊤ q extra f one (X - discConst 5 (si 5 / 2)))
    (hq0 : 0 ≤ q) (hq : q ≤ co 5 * m - D / 10 ^ 6) (hx : extra ≤ EX / 10 ^ 6) {g : ZMod 5 → ZMod 5}
    (hg : Function.Injective g) (hg' : ∀ i j, Adj i j ↔ Adj (g i) (g j))
    (hf : ∀ i : ℤ, Meets (ray 5 (1 / 2) i) f (S (g i).val) (K (g i).val) H) : X ≤ five (m + 1) := by
  refine star_lt hr (fun h => by simp at h) hm hg hg' hS hq0 hq hx ?_ fun i => ?_
  · have h1 : len f ≤ L / 10 ^ 6 := by
      refine len_le_of (by positivity) ((hf 0).len.trans ?_)
      have : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 hL
      push_cast at this
      calc (H : ℝ) / 10 ^ 12 ≤ L ^ 2 / 10 ^ 12 := div_le_div_of_nonneg_right this (by norm_num)
        _ = _ := by ring
    have h2 := β5_bd
    have h3 : β5 * len f ≤ 1.545086 * (L / 10 ^ 6) := mul_le_mul h2.2 h1 (sqrt_nonneg _) (by norm_num)
    have h4 : ((_ : ℕ) : ℝ) ≤ (_ : ℕ) := Nat.cast_le.2 hF
    push_cast at h4; linarith
  · have hz : (g i).val < 5 := ZMod.val_lt _
    refine chords_sound (hf i) (List.all_eq_true.1 hP _ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-! ### `f` a unit vector between two lines -/

theorem opp_ok : fixedOK (fun z => sn (2 * z + 1)) (fun z => sn (2 * z + 6)) (10 ^ 12) oppP = true := by decide +kernel

theorem val_sub (i d : ℤ) : ((((i : ZMod 5) - (d : ZMod 5)).val : ℕ) : ℤ) = (i - d) % 5 := by
  have := ZMod.val_intCast (n := 5) (i - d)
  rw [Int.cast_sub] at this; push_cast at this; exact this

theorem opp_star {m : ℕ} {q X ε : ℝ} {one : Prop} {d : ℤ} (hε : ε = 1 ∨ ε = -1) (hm : 14 ≤ m)
    (hS : Star 5 (1 / 2) N5 ⊤ q 0 (ε • unit (d * ang 5)) one (X - discConst 5 (si 5 / 2)))
    (hq0 : 0 ≤ q) (hq : q ≤ co 5 * m - 1.337462) : X ≤ five (m + 1) := by
  refine fixed_star opp_ok opp_run (L := 10 ^ 6) (by norm_num) (by norm_num) hm hS hq0 (by norm_num at hq ⊢; linarith)
    (by norm_num) (shift_inj (d : ZMod 5)) (shift_adj (d : ZMod 5)) fun i => ?_
  have hz := val_sub i d
  set z := ((i : ZMod 5) - (d : ZMod 5)).val
  have e1 : i - d = z + 5 * ((i - d) / 5) := by omega
  have hang : (d : ℝ) * ang 5 - (i + 1 / 2) * ang 5 = -((2 * (i - d) + 1 : ℤ) * (ang 5 / 2)) := by push_cast; ring
  have s1 : sn (2 * (i - d) + 1) = sn (2 * z + 1) := by
    rw [e1, show 2 * ((z : ℤ) + 5 * ((i - d) / 5)) + 1 = 2 * z + 1 + 10 * ((i - d) / 5) by ring, sn_mod]
  have s2 : sn (2 * (i - d) + 1 + 5) = sn (2 * z + 6) := by
    rw [e1, show 2 * ((z : ℤ) + 5 * ((i - d) / 5)) + 1 + 5 = 2 * z + 6 + 10 * ((i - d) / 5) by ring, sn_mod]
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨OddHulls.C.len_unit _, ?_, ?_, ?_⟩
  · have a1 := abs_sin_le (2 * (i - d) + 1)
    rw [show det (ray 5 (1 / 2) i) (ε • unit (d * ang 5)) = ε * det (ray 5 (1 / 2) i) (unit (d * ang 5)) by simp [det]; ring,
      ray, det_unit, hang, sin_neg, abs_mul, abs_neg, hε1, one_mul]
    rwa [s1] at a1
  · have a1 := abs_cos_le (2 * (i - d) + 1)
    rw [show dot (ray 5 (1 / 2) i) (ε • unit (d * ang 5)) = ε * dot (ray 5 (1 / 2) i) (unit (d * ang 5)) by simp [dot]; ring,
      ray, dot_unit, ← neg_sub, hang, neg_neg, abs_mul, hε1, one_mul]
    rwa [s2] at a1
  · have h3 := cos_sq_add_sin_sq ((d : ℝ) * ang 5)
    simp only [unit, Prod.smul_mk, smul_eq_mul]
    push_cast
    refine le_of_eq ?_
    norm_num; linear_combination ε ^ 2 * h3 + hε2

/-! ### The special case

The junction has its shared sides in directions `d - τ, d + τ, d + 5`, `τ = ±1`, and the extra leaf hangs at `d + τ`. -/

/-- New node of the junction, relative to its centre. -/
def nodeJ (d τ : ℤ) : Point := (0.35 : ℝ) • unit (d * ang 5) + (-0.22 * τ : ℝ) • unit ((d + 5 / 2) * ang 5)
/-- New node of the extra leaf, relative to the centre of the junction. -/
def nodeL (d τ : ℤ) : Point := unit ((d + τ : ℤ) * ang 5) + (si 5 / 2) • unit ((d + 7 * τ : ℤ) * ang 5)

def specS (z : ℕ) : ℕ := [501408, 55708, 411274, 721159, 755587].getD z 0
def specK (z : ℕ) : ℕ := [595355, 776372, 660841, 292893, 186934].getD z 0
theorem spec_ok : fixedOK specS specK 605862138882 specP = true := by decide +kernel

/-- Up to sign, sine and cosine at odd multiples of `t/2`. -/
theorem odd_half (i : ℤ) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (cos ((2 * i + 1 : ℤ) * (ang 5 / 2)), sin ((2 * i + 1 : ℤ) * (ang 5 / 2))) = ε • (
      match (i % 5).toNat with
      | 0 => (co 5, si 5) | 1 => (sin (ang 5), 1 - 2 * si 5 ^ 2) | 2 => ((0 : ℝ), (1 : ℝ))
      | 3 => (-sin (ang 5), 1 - 2 * si 5 ^ 2) | _ => (-co 5, si 5) : Point) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := sin_small
  have hπ : 5 * ang 5 = π := by rw [ang]; push_cast; ring
  have cs : ∀ x : ℝ, cos (x * (ang 5 / 2)) = sin ((5 - x) * (ang 5 / 2)) := fun x => by
    rw [← sin_pi_div_two_sub]; congr 1; linear_combination (-1 / 2 : ℝ) * hπ
  have refl : ∀ x : ℝ, sin ((10 - x) * (ang 5 / 2)) = sin (x * (ang 5 / 2)) := fun x => by
    rw [← sin_pi_sub]; congr 1; linear_combination (-1 : ℝ) * hπ
  refine ⟨(-1) ^ (i / 5), ?_, ?_⟩
  · rcases Int.even_or_odd (i / 5) with h | h
    · exact .inl h.neg_one_zpow
    · exact .inr h.neg_one_zpow
  have e : ((2 * i + 1 : ℤ) : ℝ) * (ang 5 / 2) = (2 * (i % 5 : ℤ) + 1) * (ang 5 / 2) + (i / 5 : ℤ) * π := by
    have : (i : ℝ) = (i % 5 : ℤ) + 5 * (i / 5 : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv i 5).symm
    push_cast; rw [← hπ]; linear_combination (ang 5) * this
  rw [e, cos_add_int_mul_pi, sin_add_int_mul_pi, Prod.smul_def]
  simp only [smul_eq_mul]
  have h0 : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  have r7 := refl 3; have r9 := refl 1
  have c1 := cs 1; have c3 := cs 3; have c5 := cs 5; have c7 := cs 7; have c9 := cs 9
  norm_num at r7 r9 c1 c3 c5 c7 c9 a1
  rw [a4] at c1; rw [a2] at c3 c7; rw [a3] at r7; rw [a4] at c9; rw [a1] at r9
  rcases h0 with h | h | h | h | h <;> rw [h] <;> norm_num [c1, c3, c5, c7, c9, a1, a3, a5, r7, r9]

theorem cs_seven : cos (7 * ang 5) = -si 5 ∧ sin (7 * ang 5) = -co 5 := by
  have hπ : 5 * ang 5 = π := by rw [ang]; push_cast; ring
  have h : 7 * ang 5 = 2 * ang 5 + π := by linarith
  rw [h, cos_add_pi, sin_add_pi, sin25]
  refine ⟨?_, rfl⟩
  congr 1
  rw [show 2 * ang 5 = π / 2 - ang 5 / 2 by linarith, cos_pi_div_two_sub]; rfl

/-- `Y - J` in the frame of the junction. -/
theorem spec_frame (d τ i : ℤ) (hτ : τ = 1 ∨ τ = -1) (n : ℤ) (hn : τ * n = 2 * (i - d) + 1) :
    let A := cos (ang 5) - si 5 / 2 * si 5 - 0.35
    let B := sin (ang 5) - si 5 / 2 * co 5 + 0.22
    dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) = A * cos (n * (ang 5 / 2)) + B * sin (n * (ang 5 / 2)) ∧
    det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) = -τ * (A * sin (n * (ang 5 / 2)) - B * cos (n * (ang 5 / 2))) := by
  intro A B
  have hπ : 5 * ang 5 = π := by rw [ang]; push_cast; ring
  have t2 : (τ : ℝ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hc : ∀ x : ℝ, cos (τ * x) = cos x := fun x => by rcases hτ with rfl | rfl <;> simp
  have hs : ∀ x : ℝ, sin (τ * x) = τ * sin x := fun x => by rcases hτ with rfl | rfl <;> simp
  set x := (n : ℝ) * (ang 5 / 2) with hx
  have hx' : ((i : ℝ) + 1 / 2) * ang 5 = d * ang 5 + τ * x := by
    have : (τ : ℝ) * n = 2 * (i - d) + 1 := by exact_mod_cast hn
    rw [hx]; linear_combination (-(ang 5) / 2) * this
  have c7 : cos (7 * ang 5) = -si 5 := by
    have := cs_seven; exact this.1
  have s7 : sin (7 * ang 5) = -co 5 := by
    have := cs_seven; exact this.2
  have e1 : ∀ y : ℝ, dot (ray 5 (1 / 2) i) (unit (d * ang 5 + τ * y)) = cos (x - y) := fun y => by
    rw [ray, dot_unit, hx', show d * ang 5 + τ * x - (d * ang 5 + τ * y) = τ * (x - y) by ring, hc]
  have e2 : ∀ y : ℝ, det (ray 5 (1 / 2) i) (unit (d * ang 5 + τ * y)) = -τ * sin (x - y) := fun y => by
    rw [ray, det_unit, hx', show d * ang 5 + τ * y - (d * ang 5 + τ * x) = τ * (-(x - y)) by ring, hs, sin_neg]; ring
  have p1 : ((d + τ : ℤ) : ℝ) * ang 5 = d * ang 5 + τ * ang 5 := by push_cast; ring
  have p2 : ((d + 7 * τ : ℤ) : ℝ) * ang 5 = d * ang 5 + τ * (7 * ang 5) := by push_cast; ring
  have p3 : (d : ℝ) * ang 5 = d * ang 5 + τ * 0 := by ring
  -- the perpendicular direction
  have p4 : ((d : ℝ) + 5 / 2) * ang 5 = d * ang 5 + π / 2 := by linear_combination (1 / 2 : ℝ) * hπ
  have e3 : dot (ray 5 (1 / 2) i) (unit (((d : ℝ) + 5 / 2) * ang 5)) = τ * sin x := by
    rw [ray, dot_unit, hx', p4, show d * ang 5 + τ * x - (d * ang 5 + π / 2) = τ * x - π / 2 by ring, cos_sub_pi_div_two, hs]
  have e4 : det (ray 5 (1 / 2) i) (unit (((d : ℝ) + 5 / 2) * ang 5)) = cos x := by
    rw [ray, det_unit, hx', p4, show d * ang 5 + π / 2 - (d * ang 5 + τ * x) = π / 2 - τ * x by ring, sin_pi_div_two_sub, hc]
  have lin1 : dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) = dot (ray 5 (1 / 2) i) (unit ((d + τ : ℤ) * ang 5)) +
      si 5 / 2 * dot (ray 5 (1 / 2) i) (unit ((d + 7 * τ : ℤ) * ang 5)) - 0.35 * dot (ray 5 (1 / 2) i) (unit (d * ang 5)) +
      0.22 * τ * dot (ray 5 (1 / 2) i) (unit (((d : ℝ) + 5 / 2) * ang 5)) := by simp [dot, nodeL, nodeJ]; ring
  have lin2 : det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) = det (ray 5 (1 / 2) i) (unit ((d + τ : ℤ) * ang 5)) +
      si 5 / 2 * det (ray 5 (1 / 2) i) (unit ((d + 7 * τ : ℤ) * ang 5)) - 0.35 * det (ray 5 (1 / 2) i) (unit (d * ang 5)) +
      0.22 * τ * det (ray 5 (1 / 2) i) (unit (((d : ℝ) + 5 / 2) * ang 5)) := by simp [det, nodeL, nodeJ]; ring
  have z1 := e1 0; have z2 := e2 0
  rw [← p3] at z1 z2
  rw [lin1, lin2, e3, e4, z1, z2, p1, p2, e1, e2, e1, e2, sub_zero, cos_sub, cos_sub, sin_sub, sin_sub, c7, s7]
  constructor
  · linear_combination 0.22 * sin x * t2
  · ring

theorem spec_star {m : ℕ} {q X ε : ℝ} {one : Prop} {d τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (hε : ε = 1 ∨ ε = -1) (hm : 14 ≤ m)
    (hS : Star 5 (1 / 2) N5 ⊤ q 0 (ε • (nodeL d τ - nodeJ d τ)) one (X - discConst 5 (si 5 / 2)))
    (hq0 : 0 ≤ q) (hq : q ≤ co 5 * m - 1.1402) : X ≤ five (m + 1) := by
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hτ1 : |(-τ : ℝ)| = 1 := by rcases hτ with rfl | rfl <;> norm_num
  -- lines in the frame
  let g : ZMod 5 → ZMod 5 := fun i => if τ = 1 then i - d else d - i - 1
  let g' : ℤ → ℤ := fun i => if τ = 1 then i - d else d - i - 1
  have gg : ∀ i : ℤ, ((g i).val : ℤ) = g' i % 5 := fun i => by
    have := ZMod.val_intCast (n := 5) (g' i)
    push_cast at this
    rw [← this]; congr 2
    simp only [g, g']; split_ifs <;> push_cast <;> rfl
  have gi : Function.Injective g := fun a b h => by
    simp only [g] at h; split_ifs at h
    · linear_combination h
    · linear_combination -h
  have ga : ∀ i j, Adj i j ↔ Adj (g i) (g j) := fun i j => by
    simp only [g]; split_ifs
    · exact shift_adj _ i j
    · unfold Adj; constructor <;> rintro (h | h)
      · exact .inr (by rw [h]; ring)
      · exact .inl (by rw [h]; ring)
      · exact .inr (by linear_combination h)
      · exact .inl (by linear_combination h)
  refine fixed_star spec_ok spec_run (L := 778372) (by norm_num) (by norm_num) hm hS hq0 (by norm_num at hq ⊢; linarith)
    (by norm_num) gi ga fun i => ?_
  have hn : τ * (2 * g' i + 1) = 2 * (i - d) + 1 := by
    simp only [g']; rcases hτ with rfl | rfl
    · simp
    · norm_num; ring
  obtain ⟨f1, f2⟩ := spec_frame d τ i hτ _ hn
  obtain ⟨η, hη, hcs⟩ := odd_half (g' i)
  have hη1 : |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hz := gg i
  have hz5 : (g i).val < 5 := ZMod.val_lt _
  set z := (g i).val
  rw [← hz, Int.toNat_natCast] at hcs
  have b1 := si_bd; have b2 := co_bd; have b3 := sin5_bd; have b4 := si_sq; have b5 := cos5
  -- the two coefficients
  set A := cos (ang 5) - si 5 / 2 * si 5 - 0.35
  set B := sin (ang 5) - si 5 / 2 * co 5 + 0.22
  have hA : |A - 0.4112712| ≤ 0.0000001 := by
    have : A = 0.65 - 5 / 2 * si 5 ^ 2 := by simp only [A]; rw [b5]; ring
    rw [this, b4, abs_le]; constructor <;> linarith
  have hB : |B - 0.6608389| ≤ 0.0000001 := by
    have : B = 3 / 4 * sin (ang 5) + 0.22 := by simp only [B]; rw [sin5]; ring
    rw [this, abs_le]; constructor <;> linarith
  have lin : ∀ C D V : ℝ, |C| ≤ 1 → |D| ≤ 1 → |0.4112712 * C + 0.6608389 * D| ≤ V → |A * C + B * D| ≤ V + 0.0000002 := by
    intro C D V hC hD hV
    have h1 : A * C + B * D = (0.4112712 * C + 0.6608389 * D) + ((A - 0.4112712) * C + (B - 0.6608389) * D) := by ring
    have h2 : |(A - 0.4112712) * C| ≤ 0.0000001 * 1 := by rw [abs_mul]; exact mul_le_mul hA hC (abs_nonneg _) (by norm_num)
    have h3 : |(B - 0.6608389) * D| ≤ 0.0000001 * 1 := by rw [abs_mul]; exact mul_le_mul hB hD (abs_nonneg _) (by norm_num)
    rw [h1]; have := abs_add_le (0.4112712 * C + 0.6608389 * D) ((A - 0.4112712) * C + (B - 0.6608389) * D)
    have := abs_add_le ((A - 0.4112712) * C) ((B - 0.6608389) * D); linarith
  have vals : ∀ C D : ℝ, |C| ≤ 1 → |D| ≤ 1 → (cos ((2 * g' i + 1 : ℤ) * (ang 5 / 2)), sin ((2 * g' i + 1 : ℤ) * (ang 5 / 2))) =
      η • ((C, D) : Point) → |0.4112712 * D + 0.6608389 * (-C)| ≤ specS z / 10 ^ 6 - 0.0000002 →
      |0.4112712 * C + 0.6608389 * D| ≤ specK z / 10 ^ 6 - 0.0000002 →
      |det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ)| ≤ specS z / 10 ^ 6 ∧
      |dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ)| ≤ specK z / 10 ^ 6 := by
    intro C D hC hD h hS hK
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [Prod.smul_mk, smul_eq_mul] at h1 h2
    rw [f1, f2, h1, h2, show A * (η * D) - B * (η * C) = η * (A * D + B * (-C)) by ring,
      show A * (η * C) + B * (η * D) = η * (A * C + B * D) by ring, abs_mul, abs_mul, abs_mul, hτ1, hη1, one_mul, one_mul, one_mul]
    have k1 := lin D (-C) _ hD (by rwa [abs_neg]) hS
    have k2 := lin C D _ hC hD hK
    exact ⟨by linarith, by linarith⟩
  have key : |det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ)| ≤ specS z / 10 ^ 6 ∧
      |dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ)| ≤ specK z / 10 ^ 6 := by
    have hz' : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
    rcases hz' with h | h | h | h | h <;> rw [h] at hcs <;> simp only at hcs <;> refine vals _ _ ?_ ?_ hcs ?_ ?_ <;>
      (try rw [h]) <;> (try simp only [specS, specK, List.getD_cons_zero, List.getD_cons_succ, b4]) <;> rw [abs_le] <;> constructor <;>
      norm_num <;> linarith
  refine ⟨OddHulls.C.len_unit _, ?_, ?_, ?_⟩
  · rw [show det (ray 5 (1 / 2) i) (ε • (nodeL d τ - nodeJ d τ)) = ε * det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) by
      simp [det]; ring, abs_mul, hε1, one_mul]
    exact key.1
  · rw [show dot (ray 5 (1 / 2) i) (ε • (nodeL d τ - nodeJ d τ)) = ε * dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) by
      simp [dot]; ring, abs_mul, hε1, one_mul]
    exact key.2
  · have h1 : (ε • (nodeL d τ - nodeJ d τ)).1 ^ 2 + (ε • (nodeL d τ - nodeJ d τ)).2 ^ 2 =
        dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) ^ 2 + det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) ^ 2 := by
      have := cos_sq_add_sin_sq (((i : ℝ) + 1 / 2) * ang 5)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot, det, ray, unit]
      linear_combination ((nodeL d τ - nodeJ d τ).1 ^ 2 + (nodeL d τ - nodeJ d τ).2 ^ 2) * (hε2 - this)
    have h2 := cos_sq_add_sin_sq ((2 * g' i + 1 : ℤ) * (ang 5 / 2))
    have t2 : (τ : ℝ) ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have h3 : dot (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) ^ 2 + det (ray 5 (1 / 2) i) (nodeL d τ - nodeJ d τ) ^ 2 =
        A ^ 2 + B ^ 2 := by
      rw [f1, f2]
      set C := cos ((2 * g' i + 1 : ℤ) * (ang 5 / 2)); set D := sin ((2 * g' i + 1 : ℤ) * (ang 5 / 2))
      linear_combination (A ^ 2 + B ^ 2) * h2 + (A * D - B * C) ^ 2 * t2
    rw [h1, h3]
    have a1 := abs_le.1 hA; have a2 := abs_le.1 hB
    have a3 : A ^ 2 ≤ 0.4112713 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have a4 : B ^ 2 ≤ 0.660839 ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    norm_num at a3 a4 ⊢; linarith

end OddHulls.D
