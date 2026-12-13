module

public import Alspach.BFMGamma

@[expose] public section

/-!
# BFM, part 4: the base graphs `Γ(1, k, c)` and `Γ(2, k, c)` with `c` a unit (BFM Lemma 2)

With `v₀ = (0, 0)`, the first colour is the first-kind cycles minus `{v₀, A v₀}` and
`{B⁻¹ v₀, A B⁻¹ v₀}`, plus `{B⁻¹ v₀, v₀}` and `{B⁻¹ A v₀, A v₀}`; the second colour is the rest.
`c` a unit means one second-kind cycle (`β = 1`), which is the case used here.
-/

namespace Alspach
namespace BFM

variable {k : ℕ} [NeZero k]

theorem count4 (p0 p1 p2 p3 : Prop) [Decidable p0] [Decidable p1] [Decidable p2] [Decidable p3]
    (h01 : ¬ (p0 ∧ p1)) (h02 : ¬ (p0 ∧ p2)) (h03 : ¬ (p0 ∧ p3)) (h12 : ¬ (p1 ∧ p2))
    (h13 : ¬ (p1 ∧ p3)) (h23 : ¬ (p2 ∧ p3)) :
    [decide (¬ p0 ∧ ¬ p2), decide (¬ p1 ∧ ¬ p3), decide (p2 ∨ p3),
      decide (p0 ∨ p1)].count true = 2 := by
  by_cases a0 : p0 <;> by_cases a1 : p1 <;> by_cases a2 : p2 <;> by_cases a3 : p3 <;> simp_all

theorem count3a (p q : Prop) [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    [decide (¬ p), decide (¬ q), false, decide (p ∨ q)].count true = 2 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem count3b (p q : Prop) [Decidable p] [Decidable q] (h : ¬ (p ∧ q)) :
    [decide (¬ p), decide (¬ q), decide (p ∨ q), false].count true = 2 := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

theorem natCast_km1 (hk : 1 ≤ k) : (((k - 1 : ℕ) : ℕ) : ZMod k) = -1 := by
  rw [Nat.cast_sub hk, ZMod.natCast_self]; simp

/-- Off two positions, the second-kind orbit `x ↦ x c` avoids the rows `-c` and `1 - c`. -/
theorem orbit_good {c d : ZMod k} (hd : d * c = 1) (x : ℕ) (hx : x < k)
    (hq : x ≠ (d - 1).val) (hk1 : x ≠ k - 1) :
    ¬ ((x : ZMod k) * c = -c ∨ (x : ZMod k) * c = 1 - c) := by
  rintro (h | h)
  · apply hk1
    apply eq_of_natCast_eq hx (by omega)
    rw [natCast_km1 (by omega)]
    linear_combination d * h - ((x : ZMod k) + 1) * hd
  · apply hq
    apply eq_of_natCast_eq hx (ZMod.val_lt _)
    rw [ZMod.natCast_zmod_val]
    linear_combination d * h - ((x : ZMod k) + 1) * hd

section Base1

def p1 (j : ZMod k) : Vx 1 k := (⟨0, Nat.one_pos⟩, j)

theorem vx1 (v : Vx 1 k) : v = p1 v.2 := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  exact vx_ext _ _ (by omega) rfl

theorem B_p1 (c j : ZMod k) : B c (p1 j) = p1 (j + c) := B_last' c 0 Nat.one_pos rfl j
theorem Bi_p1 (c j : ZMod k) : Bi c (p1 j) = p1 (j - c) := Bi_zero' c Nat.one_pos j
theorem A_p1 (j : ZMod k) : A (p1 j) = p1 (j + 1) := rfl
theorem Ai_p1 (j : ZMod k) : Ai (p1 j) = p1 (j - 1) := rfl

def b1A (c : ZMod k) (v : Vx 1 k) : Bool := decide (v.2 ≠ 0 ∧ v.2 ≠ -c)
def b1B (c : ZMod k) (v : Vx 1 k) : Bool := decide (v.2 = -c ∨ v.2 = 1 - c)

theorem b1A_p1 (c j : ZMod k) : b1A c (p1 j) = decide (j ≠ 0 ∧ j ≠ -c) := rfl
theorem b1B_p1 (c j : ZMod k) : b1B c (p1 j) = decide (j = -c ∨ j = 1 - c) := rfl

variable {c : ZMod k}

theorem b1_deg (hk : 3 ≤ k) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm : c ≠ -1) (v : Vx 1 k) :
    [b1A c v, b1A c (Ai v), b1B c v, b1B c (Bi c v)].count true = 2 := by
  rw [vx1 v, Ai_p1, Bi_p1]
  generalize v.2 = j
  have h1 := one_ne_zero' (k := k) (by omega)
  rw [b1A_p1, b1A_p1, b1B_p1, b1B_p1]
  have e1 : decide (j - 1 ≠ 0 ∧ j - 1 ≠ -c) = decide (j ≠ 1 ∧ j ≠ 1 - c) := by
    apply decide_eq_decide.2
    constructor
    · rintro ⟨p, q⟩
      exact ⟨fun h => p (by linear_combination h), fun h => q (by linear_combination h)⟩
    · rintro ⟨p, q⟩
      exact ⟨fun h => p (by linear_combination h), fun h => q (by linear_combination h)⟩
  have e2 : decide (j - c = -c ∨ j - c = 1 - c) = decide (j = 0 ∨ j = 1) := by
    apply decide_eq_decide.2
    constructor
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
    · rintro (h | h)
      · left; linear_combination h
      · right; linear_combination h
  rw [e1, e2]
  exact count4 (j = 0) (j = 1) (j = -c) (j = 1 - c)
    (fun ⟨p, q⟩ => h1 (by linear_combination p - q))
    (fun ⟨p, q⟩ => hc0 (by linear_combination q - p))
    (fun ⟨p, q⟩ => hc1 (by linear_combination q - p))
    (fun ⟨p, q⟩ => hcm (by linear_combination q - p))
    (fun ⟨p, q⟩ => hc0 (by linear_combination q - p))
    (fun ⟨p, q⟩ => h1 (by linear_combination p - q))

/-- Walk along second-kind edges `(0, x c) — (0, (x + 1) c)`, `s ≤ x < e`. -/
theorem chainB1 {cA cB : Vx 1 k → Bool} {b : Bool} (s e : ℕ) (hse : s ≤ e)
    (h : ∀ x : ℕ, s ≤ x → x < e → cB (p1 ((x : ZMod k) * c)) = b) :
    Reach c cA cB b (p1 ((s : ZMod k) * c)) (p1 ((e : ZMod k) * c)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hse
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    have h1 := ih (by omega) (fun x h1 h2 => h x h1 (by omega))
    refine h1.trans ?_
    have h2 := reach_B (c := c) (cA := cA) (p1 (((s + d : ℕ) : ZMod k) * c))
      (h (s + d) (by omega) (by omega))
    rw [B_p1] at h2
    have e : ((s + d : ℕ) : ZMod k) * c + c = ((s + (d + 1) : ℕ) : ZMod k) * c := by
      push_cast; ring
    rwa [e] at h2

theorem b1_root (hk : 3 ≤ k) (hc : IsUnit c) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (b : Bool)
    (j : ZMod k) : Reach c (b1A c) (b1B c) b (p1 0) (p1 j) := by
  have h1 := one_ne_zero' (k := k) (by omega)
  cases b
  · -- second colour: the second-kind cycle cut at two places, rejoined by `{v₀, A v₀}`
    obtain ⟨d, hd⟩ : ∃ d : ZMod k, d * c = 1 := ⟨_, hc.val_inv_mul⟩
    set q := (d - 1).val with hqdef
    have hqk : q < k := ZMod.val_lt _
    have hq : (q : ZMod k) = d - 1 := ZMod.natCast_zmod_val _
    have hqk1 : q ≠ k - 1 := by
      intro h
      have : (q : ZMod k) = -1 := by rw [h, natCast_km1 (by omega)]
      rw [hq] at this
      exact h1 (by linear_combination c * this - hd)
    have good : ∀ x : ℕ, x < k → x ≠ q → x ≠ k - 1 →
        b1B c (p1 ((x : ZMod k) * c)) = false := by
      intro x hx h2 h3
      rw [b1B_p1]
      exact decide_eq_false (orbit_good hd x hx h2 h3)
    have hpos : ∀ x : ℕ, p1 (((x : ℕ) : ZMod k) * c) = p1 (((x : ℕ) : ZMod k) * c) := fun _ => rfl
    have hA : Reach c (b1A c) (b1B c) false (p1 0) (p1 1) :=
      by
        have := reach_A (c := c) (cA := b1A c) (cB := b1B c) (b := false) (p1 0)
          (by rw [b1A_p1]; simp)
        rwa [A_p1, zero_add] at this
    have hq1 : p1 (((q + 1 : ℕ) : ZMod k) * c) = p1 1 := by
      congr 1; push_cast; rw [hq]; linear_combination hd
    have h0 : p1 (((0 : ℕ) : ZMod k) * c) = p1 0 := by congr 1; simp
    set x := (j * d).val with hxdef
    have hxk : x < k := ZMod.val_lt _
    have hxj : p1 (((x : ℕ) : ZMod k) * c) = p1 j := by
      congr 1; rw [hxdef, ZMod.natCast_zmod_val]; linear_combination j * hd
    rw [← hxj]
    by_cases hxq : x ≤ q
    · have := chainB1 (c := c) (cA := b1A c) (b := false) 0 x (by omega)
        (fun y h2 h3 => good y (by omega) (by omega) (by omega))
      rwa [h0] at this
    · have := chainB1 (c := c) (cA := b1A c) (b := false) (q + 1) x (by omega)
        (fun y h2 h3 => good y (by omega) (by omega) (by omega))
      rw [hq1] at this
      exact hA.trans this
  · -- first colour: the first-kind cycle cut at two places, rejoined by two second-kind edges
    set r := (-c).val with hrdef
    have hrk : r < k := ZMod.val_lt _
    have hr : (r : ZMod k) = -c := ZMod.natCast_zmod_val _
    have hr0 : r ≠ 0 := by
      intro h
      rw [h, Nat.cast_zero] at hr
      exact hc0 (by linear_combination hr)
    have good : ∀ x : ℕ, 1 ≤ x → x < k → x ≠ r → b1A c (p1 (x : ZMod k)) = true := by
      intro x h2 h3 h4
      rw [b1A_p1]
      refine decide_eq_true ⟨natCast_ne_zero_of_lt (by omega) h3, ?_⟩
      rw [← hr]
      intro h
      exact h4 (eq_of_natCast_eq h3 hrk h)
    have i0 : (⟨0, Nat.one_pos⟩ : Fin 1) = ⟨0, Nat.one_pos⟩ := rfl
    -- `(0, r + 1) — (0, k) = v₀`
    have hR : Reach c (b1A c) (b1B c) true (p1 ((r + 1 : ℕ) : ZMod k)) (p1 0) := by
      have := chainA (c := c) (cA := b1A c) (cB := b1B c) (b := true) (⟨0, Nat.one_pos⟩ : Fin 1)
        (r + 1) k (by omega) (fun x h2 h3 => good x (by omega) h3 (by omega))
      rwa [ZMod.natCast_self] at this
    -- `(0, 1 - c) — (0, 1)` of the first colour
    have hB : Reach c (b1A c) (b1B c) true (p1 ((r + 1 : ℕ) : ZMod k)) (p1 1) := by
      have e : ((r + 1 : ℕ) : ZMod k) = 1 - c := by push_cast; rw [hr]; ring
      rw [e]
      have := reach_B (c := c) (cA := b1A c) (p1 (1 - c))
        (show b1B c (p1 (1 - c)) = true by rw [b1B_p1]; simp)
      rwa [B_p1, sub_add_cancel] at this
    set t := j.val with htdef
    have htk : t < k := ZMod.val_lt _
    have htj : p1 (t : ZMod k) = p1 j := by rw [htdef, ZMod.natCast_zmod_val]
    rw [← htj]
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · rw [ht0, Nat.cast_zero]
      try exact Relation.ReflTransGen.refl
    · by_cases htr : t ≤ r
      · have := chainA (c := c) (cA := b1A c) (cB := b1B c) (b := true)
          (⟨0, Nat.one_pos⟩ : Fin 1) 1 t (by omega)
          (fun x h2 h3 => good x h2 (by omega) (by omega))
        rw [Nat.cast_one] at this
        exact (hR.symm'.trans hB).trans this
      · have := chainA (c := c) (cA := b1A c) (cB := b1B c) (b := true)
          (⟨0, Nat.one_pos⟩ : Fin 1) t k (by omega)
          (fun x h2 h3 => good x (by omega) h3 (by omega))
        rw [ZMod.natCast_self] at this
        exact this.symm'

/-- **BFM Lemma 2, `α = 1`** (`c` a unit, `c ≠ ±1`). -/
def base1HD (hk : 3 ≤ k) (hc : IsUnit c) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hcm : c ≠ -1) :
    HD 1 k c where
  cA := b1A c
  cB := b1B c
  deg := b1_deg hk hc0 hc1 hcm
  conn := fun b u v => by
    rw [vx1 u, vx1 v]
    exact (b1_root hk hc hc0 hc1 b u.2).symm'.trans (b1_root hk hc hc0 hc1 b v.2)
  wrap := by
    intro b
    cases b
    · refine ⟨p1 0, rfl, ?_⟩
      rw [b1B_p1]
      refine decide_eq_false ?_
      rintro (h | h)
      · exact hc0 (by linear_combination h)
      · exact hc1 (by linear_combination h)
    · exact ⟨p1 (-c), rfl, by rw [b1B_p1]; simp⟩

end Base1

section Base2

def q0 (j : ZMod k) : Vx 2 k := (⟨0, by norm_num⟩, j)
def q1 (j : ZMod k) : Vx 2 k := (⟨1, by norm_num⟩, j)

theorem vx2 (v : Vx 2 k) : v = q0 v.2 ∨ v = q1 v.2 := by
  obtain ⟨⟨a, ha⟩, j⟩ := v
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem B_q0 (c j : ZMod k) : B c (q0 j) = q1 j := B_lt' c 0 (by norm_num) (by norm_num) j
theorem B_q1 (c j : ZMod k) : B c (q1 j) = q0 (j + c) := B_last' c 1 (by norm_num) rfl j
theorem Bi_q0 (c j : ZMod k) : Bi c (q0 j) = q1 (j - c) := Bi_zero' c (by norm_num) j
theorem Bi_q1 (c j : ZMod k) : Bi c (q1 j) = q0 j := Bi_succ c 0 (by norm_num) j

def b2A (c : ZMod k) (v : Vx 2 k) : Bool :=
  if v.1.val = 0 then decide (v.2 ≠ 0) else decide (v.2 ≠ -c)
def b2B (c : ZMod k) (v : Vx 2 k) : Bool :=
  if v.1.val = 0 then false else decide (v.2 = -c ∨ v.2 = 1 - c)

variable {c : ZMod k}

theorem b2A_q0 (j : ZMod k) : b2A c (q0 j) = decide (j ≠ 0) := rfl
theorem b2A_q1 (j : ZMod k) : b2A c (q1 j) = decide (j ≠ -c) := rfl
theorem b2B_q0 (j : ZMod k) : b2B c (q0 j) = false := rfl
theorem b2B_q1 (j : ZMod k) : b2B c (q1 j) = decide (j = -c ∨ j = 1 - c) := rfl

theorem b2_deg (hk : 3 ≤ k) (v : Vx 2 k) :
    [b2A c v, b2A c (Ai v), b2B c v, b2B c (Bi c v)].count true = 2 := by
  have h1 := one_ne_zero' (k := k) (by omega)
  rcases vx2 v with hv | hv <;> rw [hv] <;> generalize v.2 = j
  · show [b2A c (q0 j), b2A c (q0 (j - 1)), b2B c (q0 j), b2B c (Bi c (q0 j))].count true = 2
    rw [Bi_q0, b2A_q0, b2A_q0, b2B_q0, b2B_q1]
    have e1 : decide (j - 1 ≠ 0) = decide (¬ j = 1) := by
      apply decide_eq_decide.2
      constructor
      · intro h h'; exact h (by linear_combination h')
      · intro h h'; exact h (by linear_combination h')
    have e2 : decide (j - c = -c ∨ j - c = 1 - c) = decide (j = 0 ∨ j = 1) := by
      apply decide_eq_decide.2
      constructor
      · rintro (h | h)
        · left; linear_combination h
        · right; linear_combination h
      · rintro (h | h)
        · left; linear_combination h
        · right; linear_combination h
    rw [e1, e2]
    exact count3a (j = 0) (j = 1) (fun ⟨p, q⟩ => h1 (by linear_combination p - q))
  · show [b2A c (q1 j), b2A c (q1 (j - 1)), b2B c (q1 j), b2B c (Bi c (q1 j))].count true = 2
    rw [Bi_q1, b2A_q1, b2A_q1, b2B_q1, b2B_q0]
    have e1 : decide (j - 1 ≠ -c) = decide (¬ j = 1 - c) := by
      apply decide_eq_decide.2
      constructor
      · intro h h'; exact h (by linear_combination h')
      · intro h h'; exact h (by linear_combination h')
    rw [e1]
    exact count3b (j = -c) (j = 1 - c) (fun ⟨p, q⟩ => h1 (by linear_combination p - q))

/-- Walk along the second-kind cycle `(0, x c) — (1, x c) — (0, (x + 1) c)`, `s ≤ x < e`. -/
theorem chainB2 {cA cB : Vx 2 k → Bool} {b : Bool} (h0 : ∀ j, cB (q0 j) = b) (s e : ℕ)
    (hse : s ≤ e) (h : ∀ x : ℕ, s ≤ x → x < e → cB (q1 ((x : ZMod k) * c)) = b) :
    Reach c cA cB b (q0 ((s : ZMod k) * c)) (q0 ((e : ZMod k) * c)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hse
  induction d with
  | zero => exact Relation.ReflTransGen.refl
  | succ d ih =>
    have h1 := ih (by omega) (fun x h1 h2 => h x h1 (by omega))
    refine h1.trans ?_
    have h2 := reach_B (c := c) (cA := cA) (q0 (((s + d : ℕ) : ZMod k) * c)) (h0 _)
    rw [B_q0] at h2
    have h3 := reach_B (c := c) (cA := cA) (q1 (((s + d : ℕ) : ZMod k) * c))
      (h (s + d) (by omega) (by omega))
    rw [B_q1] at h3
    have e : ((s + d : ℕ) : ZMod k) * c + c = ((s + (d + 1) : ℕ) : ZMod k) * c := by
      push_cast; ring
    rw [e] at h3
    exact h2.trans h3

theorem b2_root (hk : 3 ≤ k) (hc : IsUnit c) (b : Bool) (v : Vx 2 k) :
    Reach c (b2A c) (b2B c) b (q0 0) v := by
  have h1 := one_ne_zero' (k := k) (by omega)
  haveI : Fact (1 < k) := ⟨by omega⟩
  have hc0 : c ≠ 0 := hc.ne_zero
  cases b
  · obtain ⟨d, hd⟩ : ∃ d : ZMod k, d * c = 1 := ⟨_, hc.val_inv_mul⟩
    set q := (d - 1).val with hqdef
    have hqk : q < k := ZMod.val_lt _
    have hq : (q : ZMod k) = d - 1 := ZMod.natCast_zmod_val _
    have hqk1 : q ≠ k - 1 := by
      intro h
      have : (q : ZMod k) = -1 := by rw [h, natCast_km1 (by omega)]
      rw [hq] at this
      exact h1 (by linear_combination c * this - hd)
    have good : ∀ x : ℕ, x < k → x ≠ q → x ≠ k - 1 →
        b2B c (q1 ((x : ZMod k) * c)) = false := by
      intro x hx h2 h3
      rw [b2B_q1]
      exact decide_eq_false (orbit_good hd x hx h2 h3)
    have hA : Reach c (b2A c) (b2B c) false (q0 0) (q0 1) :=
      by
        have := reach_A (c := c) (cA := b2A c) (cB := b2B c) (b := false) (q0 0)
          (by rw [b2A_q0]; simp)
        rwa [show A (q0 (0 : ZMod k)) = q0 (0 + 1) from rfl, zero_add] at this
    have hq1 : q0 (((q + 1 : ℕ) : ZMod k) * c) = q0 1 := by
      congr 1; push_cast; rw [hq]; linear_combination hd
    have h00 : q0 (((0 : ℕ) : ZMod k) * c) = q0 0 := by congr 1; simp
    have col0 : ∀ j : ZMod k, Reach c (b2A c) (b2B c) false (q0 0) (q0 j) := by
      intro j
      set x := (j * d).val with hxdef
      have hxk : x < k := ZMod.val_lt _
      have hxj : q0 (((x : ℕ) : ZMod k) * c) = q0 j := by
        congr 1; rw [hxdef, ZMod.natCast_zmod_val]; linear_combination j * hd
      rw [← hxj]
      by_cases hxq : x ≤ q
      · have := chainB2 (c := c) (cA := b2A c) (b := false) (fun j => b2B_q0 j) 0 x (by omega)
          (fun y h2 h3 => good y (by omega) (by omega) (by omega))
        rwa [h00] at this
      · have := chainB2 (c := c) (cA := b2A c) (b := false) (fun j => b2B_q0 j) (q + 1) x
          (by omega) (fun y h2 h3 => good y (by omega) (by omega) (by omega))
        rw [hq1] at this
        exact hA.trans this
    rcases vx2 v with hv | hv <;> rw [hv]
    · exact col0 _
    · have := reach_B (c := c) (cA := b2A c) (cB := b2B c) (b := false) (q0 v.2) (b2B_q0 _)
      rw [B_q0] at this
      exact (col0 _).trans this
  · set r := (-c).val with hrdef
    have hrk : r < k := ZMod.val_lt _
    have hr : (r : ZMod k) = -c := ZMod.natCast_zmod_val _
    have good0 : ∀ x : ℕ, 1 ≤ x → x < k → b2A c (q0 (x : ZMod k)) = true := by
      intro x h2 h3
      rw [b2A_q0]
      exact decide_eq_true (natCast_ne_zero_of_lt (by omega) h3)
    have good1 : ∀ x : ℕ, x < k → x ≠ r → b2A c (q1 (x : ZMod k)) = true := by
      intro x h3 h4
      rw [b2A_q1]
      refine decide_eq_true ?_
      rw [← hr]
      intro h
      exact h4 (eq_of_natCast_eq h3 hrk h)
    have col0 : ∀ t : ℕ, t < k → Reach c (b2A c) (b2B c) true (q0 (t : ZMod k)) (q0 0) := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with ht0 | ht0
      · rw [ht0, Nat.cast_zero]
        try exact Relation.ReflTransGen.refl
      · have := chainA (c := c) (cA := b2A c) (cB := b2B c) (b := true)
          (⟨0, by norm_num⟩ : Fin 2) t k (by omega) (fun x h2 h3 => good0 x (by omega) h3)
        rwa [ZMod.natCast_self] at this
    have col1 : ∀ t : ℕ, t < k → Reach c (b2A c) (b2B c) true (q1 0) (q1 (t : ZMod k)) := by
      intro t ht
      by_cases htr : t ≤ r
      · have := chainA (c := c) (cA := b2A c) (cB := b2B c) (b := true)
          (⟨1, by norm_num⟩ : Fin 2) 0 t (by omega) (fun x h2 h3 => good1 x (by omega) (by omega))
        rwa [Nat.cast_zero] at this
      · have := chainA (c := c) (cA := b2A c) (cB := b2B c) (b := true)
          (⟨1, by norm_num⟩ : Fin 2) t k (by omega) (fun x h2 h3 => good1 x h3 (by omega))
        rw [ZMod.natCast_self] at this
        exact this.symm'
    -- `(1, -c) — (0, 0)` of the first colour
    have hlink : Reach c (b2A c) (b2B c) true (q1 (r : ZMod k)) (q0 0) := by
      have := reach_B (c := c) (cA := b2A c) (cB := b2B c) (b := true) (q1 (-c))
        (by rw [b2B_q1]; simp)
      rw [B_q1, neg_add_cancel] at this
      rwa [hr]
    have hroot1 : Reach c (b2A c) (b2B c) true (q0 0) (q1 0) :=
      ((col1 r hrk).trans hlink).symm'
    rcases vx2 v with hv | hv <;> rw [hv]
    · rw [← ZMod.natCast_zmod_val v.2]
      exact (col0 _ (ZMod.val_lt _)).symm'
    · rw [← ZMod.natCast_zmod_val v.2]
      exact hroot1.trans (col1 _ (ZMod.val_lt _))

/-- **BFM Lemma 2, `α = 2`** (`c` a unit). -/
def base2HD (hk : 3 ≤ k) (hc : IsUnit c) : HD 2 k c where
  cA := b2A c
  cB := b2B c
  deg := b2_deg hk
  conn := fun b u v => (b2_root hk hc b u).symm'.trans (b2_root hk hc b v)
  wrap := by
    have h1 := one_ne_zero' (k := k) (by omega)
    have h2 := two_ne_zero' hk
    intro b
    cases b
    · refine ⟨q1 (2 - c), rfl, ?_⟩
      rw [b2B_q1]
      refine decide_eq_false ?_
      rintro (h | h)
      · exact h2 (by linear_combination h)
      · exact h1 (by linear_combination h)
    · exact ⟨q1 (-c), rfl, by rw [b2B_q1]; simp⟩

end Base2

end BFM
end Alspach
