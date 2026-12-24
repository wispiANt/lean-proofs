module

public import OddHulls.C.Table

/-! Lower bounds by explicit words, in natural numbers, for `Target.path_value`. A word is stored by the digits
`(h (i+1) - h i + 1) / 2`, and starts with 2. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C.Check
open Real
open Chains (ang rad)

def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i s => Nat.add s (f i)) n
theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- `D + ` lower bound of `D sin (r t)`, for `r < 2k`. -/
def sO (k : ℕ) (H : List ℕ) (r : ℕ) : ℕ :=
  if r ≤ k then D + dn k H (min (2 * r) (2 * k - 2 * r)) else D - up k H (min (2 * (r - k)) (4 * k - 2 * r))

/-- Lower bounds `C`, `Ξ`, `2r`, and an upper bound `δ`, of the constants in `pathValue`. -/
structure Lst where
  (k R C X δ : ℕ)
  (s : List ℕ)
deriving DecidableEq

structure Lst.Ok (c : Lst) : Prop where
  hk : 5 ≤ c.k
  hR : c.R ≤ 2 * rad c.k * D
  hC : (c.C : ℝ) ≤ (if c.k % 4 = 1 then 2 * rad c.k * co c.k + rad c.k ^ 2 * sin (ang c.k) * (1 - cos (ang c.k))
    else 2 * rad c.k * co c.k - rad c.k ^ 2 * sin (ang c.k) * (1 - cos (ang c.k))) * D
  hX : (c.X : ℝ) ≤ (if c.k % 4 = 1 then sin (ang c.k) - 2 * (rad c.k ^ 2 * sin (ang c.k) * (1 - cos (ang c.k)))
    else sin (ang c.k) * (1 - 2 * si c.k / cos (ang c.k)) + 2 * (rad c.k ^ 2 * sin (ang c.k) * (1 - cos (ang c.k)))) * D
  hδ : rad c.k ^ 2 * sin (ang c.k) * (1 - cos (ang c.k)) * D ≤ c.δ
  hs : ∀ r < 2 * c.k, ((c.s.getD r 0 : ℕ) : ℝ) - D ≤ sin (r * ang c.k) * D

/-- Letters of a word from its digits, last digit first. -/
def letters (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (fun _ x acc => (x :: acc).reverse) (fun _ ih w x acc => force (x + 2 * (w % 10) - 1) fun y => ih (w / 10) y (x :: acc)) n

/-- `D` times the value of the word without `cell2`, plus `D (m (m+1)/2 + m)`; the last test keeps the subtraction exact. -/
def lowWord (c : Lst) (m : ℕ) (h : List ℕ) (a b X : ℕ) : Bool :=
  let g := fun i => h.getD i 0
  let s := fun i j => c.s.getD ((i + 2 * c.k - j) % (2 * c.k)) 0
  force (sumN m fun i => Nat.add (s a (g i)) (s b (g i))) fun Q =>
  upto m (fun i => Nat.beq (g i % 2) (i % 2) && Nat.ble a (g i + c.k + 1) && Nat.ble (g i) (b + 1) &&
    upto i fun j => Nat.ble (g j) (g i + 1)) &&
  Nat.beq ((a + g 0) % 2) 1 && Nat.beq ((b + g (m - 1)) % 2) 0 && Nat.ble a (b + 2) && Nat.ble b (a + 2) &&
  (upto m fun i => Nat.ble (g i) (a + 2 * c.k) && Nat.ble (g i) (b + 2 * c.k)) &&
  Nat.ble (2 * m * D) Q &&
  Nat.ble (X + 1 + D * sumN m id + (cond (Nat.beq b (a + 1)) c.δ 0))
    (sumN m (fun j => sumN j fun i => s (g j) (g i)) + m * c.C +
      sumN (m - 1) (fun i => cond (Nat.beq (g i) (g (i + 1) + 1)) c.X 0) + c.R * (Q - 2 * m * D) / (2 * D))

variable {c : Lst}

/-- The table at the difference of two letters. -/
def Lst.at (c : Lst) (i j : ℕ) : ℕ := c.s.getD ((i + 2 * c.k - j) % (2 * c.k)) 0

theorem Lst.Ok.sin_le (ok : c.Ok) {i j : ℕ} (h : j ≤ i + 2 * c.k) : (c.at i j : ℝ) - D ≤ sin (((i : ℝ) - j) * ang c.k) * D := by
  have hk := ok.hk
  have h1 := ok.hs ((i + 2 * c.k - j) % (2 * c.k)) (Nat.mod_lt _ (by omega))
  refine h1.trans (le_of_eq (congrArg (fun x : ℝ => x * (D : ℝ)) ?_))
  generalize hm : (i + 2 * c.k - j) % (2 * c.k) = r
  have h2 := Nat.mod_add_div (i + 2 * c.k - j) (2 * c.k)
  rw [hm] at h2
  generalize (i + 2 * c.k - j) / (2 * c.k) = d at h2
  have h3 : (i : ℝ) - j = r + (2 * c.k) * d - 2 * c.k := by
    have h4 : r + 2 * c.k * d + j = i + 2 * c.k := by omega
    have h5 : (r : ℝ) + 2 * c.k * d + j = i + 2 * c.k := by exact_mod_cast h4
    linarith
  have h6 := mul_ang hk
  rw [h3, show ((r : ℝ) + 2 * c.k * d - 2 * c.k) * ang c.k = r * ang c.k + d * (2 * (c.k * ang c.k)) - 2 * (c.k * ang c.k) by ring, h6,
    sin_sub_two_pi, sin_add_nat_mul_two_pi]

/-- What `lowWord` checks. -/
structure WordOk (c : Lst) (m : ℕ) (h : List ℕ) (a b X Q : ℕ) : Prop where
  parity : ∀ i < m, h.getD i 0 % 2 = i % 2 ∧ a ≤ h.getD i 0 + c.k + 1 ∧ h.getD i 0 ≤ b + 1 ∧ ∀ j < i, h.getD j 0 ≤ h.getD i 0 + 1
  ha : (a + h.getD 0 0) % 2 = 1
  hb : (b + h.getD (m - 1) 0) % 2 = 0
  hab : a ≤ b + 2 ∧ b ≤ a + 2
  near : ∀ i < m, h.getD i 0 ≤ a + 2 * c.k ∧ h.getD i 0 ≤ b + 2 * c.k
  hQ : Q = ∑ i ∈ Finset.range m, (c.at a (h.getD i 0) + c.at b (h.getD i 0))
  pos : 2 * m * D ≤ Q
  main : X + 1 + D * (∑ i ∈ Finset.range m, i) + (if b = a + 1 then c.δ else 0) ≤
    ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, c.at (h.getD j 0) (h.getD i 0) + m * c.C +
      (∑ i ∈ Finset.range (m - 1), if h.getD i 0 = h.getD (i + 1) 0 + 1 then c.X else 0) + c.R * (Q - 2 * m * D) / (2 * D)

theorem cond_beq {β : Type} (x y : ℕ) (u v : β) : cond (Nat.beq x y) u v = if x = y then u else v := by
  by_cases h : x = y
  · subst h; simp
  · rw [beq_ne h, ite_eq_right h]; rfl

theorem word_of (h : List ℕ) {m a b X : ℕ} (H : lowWord c m h a b X = true) : ∃ Q, WordOk c m h a b X Q := by
  have hf : ∀ (x : ℕ) (f : ℕ → Bool), force x f = f x := fun x f => force_eq x f
  unfold lowWord at H
  simp only [hf, sumN_eq, Bool.and_eq_true, cond_beq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := H
  refine ⟨_, fun i hi => ?_, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, ⟨Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5⟩,
    fun i hi => ?_, rfl, Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8⟩
  · have := upto_true h1 i hi
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := this
    exact ⟨Nat.eq_of_beq_eq_true e1, Nat.le_of_ble_eq_true e2, Nat.le_of_ble_eq_true e3, fun j hj => Nat.le_of_ble_eq_true (upto_true e4 j hj)⟩
  · have := upto_true h6 i hi
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩

theorem corner_term {t : ℝ} {a b : ℕ} (h1 : a ≤ b + 2) (h2 : b ≤ a + 2) (h0 : 0 ≤ sin t * (1 - cos t)) :
    -(if b = a + 1 then sin t * (1 - cos t) else 0) ≤ sin (((a : ℤ) - (b : ℤ) : ℝ) * t) - ((a : ℤ) - (b : ℤ) : ℝ) / 2 * sin (2 * t) := by
  have h3 := sin_two_mul t
  obtain h | h | h | h | h : a = b + 2 ∨ a = b + 1 ∨ a = b ∨ b = a + 1 ∨ b = a + 2 := by omega
  · subst h; rw [ite_eq_right (by omega)]; push_cast; ring_nf; rfl
  · subst h; rw [ite_eq_right (by omega)]; push_cast; ring_nf at h3 h0 ⊢; rw [h3]; linarith
  · subst h; rw [ite_eq_right (by omega)]; simp
  · subst h; rw [ite_eq_left rfl]; push_cast
    rw [show ((a : ℝ) - (a + 1)) * t = -t by ring, sin_neg, h3]; linarith
  · subst h; rw [ite_eq_right (by omega)]; push_cast
    rw [show ((a : ℝ) - (a + 2)) * t = -(2 * t) by ring, sin_neg]; linarith

theorem collect {X d s δ S m C C' n Ξ Ξ' r a₁ a₂ a₃ : ℝ} (h : X + 1 + d * s + δ ≤ S + m * C + n * Ξ + r)
    (h1 : S - d * s ≤ a₁) (h2 : m * C ≤ m * (C' * d)) (h3 : n * Ξ ≤ n * (Ξ' * d)) (h4 : r ≤ a₂) (h5 : -δ ≤ a₃) :
    X < a₁ + m * C' * d + n * Ξ' * d + a₂ + a₃ := by linarith

theorem lowWord_ok (hP : Target.path_value) (ok : c.Ok) (ho : Odd c.k) {m : ℕ} (hm : 1 ≤ m) {h : List ℕ} {a b X : ℕ}
    (H : lowWord c m h a b X = true) : ∃ Y, Reaches c.k m Y ∧ (X : ℝ) < (Y - cell2 c.k) * D := by
  obtain ⟨Q, w⟩ := word_of h H
  have hk := ok.hk
  set g : ℕ → ℕ := fun i => h.getD i 0 with hg
  have hD := D_pos
  refine ⟨_, hP c.k m (fun i => (g i : ℤ)) a b hk ho hm (fun i hi => ?_) (fun i j hij hj => ?_) ?_ ?_ ?_ fun i hi => ?_, ?_⟩
  · have := (w.parity i hi).1; change ((g i : ℤ) - i) % 2 = 0; change g i % 2 = i % 2 at this; omega
  · have := (w.parity j hj).2.2.2 i hij; change (g i : ℤ) ≤ g j + 1; exact_mod_cast this
  · have := w.ha; change ((a : ℤ) - g 0) % 2 = 1; change (a + g 0) % 2 = 1 at this; omega
  · have := w.hb; change ((b : ℤ) - g (m - 1)) % 2 = 0; change (b + g (m - 1)) % 2 = 0 at this; omega
  · have := w.hab; rw [abs_le]; omega
  · have := w.parity i hi; change (a : ℤ) ≤ g i + c.k + 1 ∧ (g i : ℤ) - 1 ≤ b
    change g i % 2 = i % 2 ∧ a ≤ g i + c.k + 1 ∧ g i ≤ b + 1 ∧ _ at this; omega
  have hst : 0 < sin (ang c.k) := by rw [sin_ang]; have := si_pos hk; have := co_pos hk; positivity
  have hcs : 0 ≤ sin (ang c.k) * (1 - cos (ang c.k)) := mul_nonneg hst.le (by linarith [cos_le_one (ang c.k)])
  have hr : 0 < rad c.k := by have := cos_ang_pos hk; unfold rad; positivity
  -- the four parts
  have p1 : ((∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, c.at (g j) (g i) : ℕ) : ℝ) - D * (∑ i ∈ Finset.range m, i : ℕ) ≤
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, sin (((g j : ℤ) - (g i : ℤ) : ℝ) * ang c.k)) * D := by
    have e : ((∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, c.at (g j) (g i) : ℕ) : ℝ) - D * (∑ i ∈ Finset.range m, i : ℕ) =
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, ((c.at (g j) (g i) : ℝ) - D) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]; push_cast; ring
    rw [e, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : g i ≤ g j + 1 := (w.parity j (Finset.mem_range.1 hj)).2.2.2 i (Finset.mem_range.1 hi)
    have := ok.sin_le (i := g j) (j := g i) (by omega)
    simpa using this
  have p2 : ((Q : ℝ) - 2 * m * D) ≤ (∑ i ∈ Finset.range m, (sin (((a : ℤ) - (g i : ℤ) : ℝ) * ang c.k) + sin (((b : ℤ) - (g i : ℤ) : ℝ) * ang c.k))) * D := by
    have e : (Q : ℝ) - 2 * m * D = ∑ i ∈ Finset.range m, (((c.at a (g i) : ℝ) - D) + ((c.at b (g i) : ℝ) - D)) := by
      rw [w.hQ]; push_cast
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib]; ring
    rw [e, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := w.near i (Finset.mem_range.1 hi)
    have q1 := ok.sin_le (i := a) (j := g i) h1.1
    have q2 := ok.sin_le (i := b) (j := g i) h1.2
    rw [add_mul]; simpa using add_le_add q1 q2
  have p3 : ((c.R * (Q - 2 * m * D) / (2 * D) : ℕ) : ℝ) ≤ rad c.k *
      (∑ i ∈ Finset.range m, (sin (((a : ℤ) - (g i : ℤ) : ℝ) * ang c.k) + sin (((b : ℤ) - (g i : ℤ) : ℝ) * ang c.k))) * D := by
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have hpos : (0 : ℝ) ≤ (Q : ℝ) - 2 * m * D := by
      have h : ((2 * m * D : ℕ) : ℝ) ≤ Q := by exact_mod_cast w.pos
      push_cast at h ⊢; linarith
    rw [Nat.cast_mul, Nat.cast_sub w.pos]
    have := mul_le_mul ok.hR p2 hpos (by positivity)
    push_cast at this ⊢; linarith
  have p4 : ((∑ i ∈ Finset.range (m - 1), if g i = g (i + 1) + 1 then c.X else 0 : ℕ) : ℝ) =
      ((Finset.range (m - 1)).filter fun i => ((g (i + 1) : ℕ) : ℤ) = (g i : ℤ) - 1).card * (c.X : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
    congr 3; ext i; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have p5 : -((if b = a + 1 then c.δ else 0 : ℕ) : ℝ) ≤ rad c.k ^ 2 * (sin (((a : ℤ) - (b : ℤ) : ℝ) * ang c.k) - ((a : ℤ) - (b : ℤ) : ℝ) / 2 * sin (2 * ang c.k)) * D := by
    have h1 := corner_term w.hab.1 w.hab.2 hcs
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (rad c.k)) hD.le)
    have h3 := ok.hδ
    refine le_trans ?_ (le_trans h2 (le_of_eq (by ring)))
    split_ifs
    · linarith
    · simp
  have hmain : ((X : ℝ) + 1 + D * (∑ i ∈ Finset.range m, i : ℕ) + (if b = a + 1 then c.δ else 0 : ℕ)) ≤
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range j, c.at (g j) (g i) : ℕ) + m * c.C +
      (∑ i ∈ Finset.range (m - 1), if g i = g (i + 1) + 1 then c.X else 0 : ℕ) + (c.R * (Q - 2 * m * D) / (2 * D) : ℕ) := by
    exact_mod_cast w.main
  rw [p4] at hmain
  have hC := mul_le_mul_of_nonneg_left ok.hC (Nat.cast_nonneg (α := ℝ) m)
  have hX := mul_le_mul_of_nonneg_left ok.hX
    (Nat.cast_nonneg (α := ℝ) ((Finset.range (m - 1)).filter fun i => ((g (i + 1) : ℕ) : ℤ) = (g i : ℤ) - 1).card)
  unfold pathValue
  dsimp only
  rw [show ∀ x y z u v w : ℝ, (x + y + z + u + v + w - x) * (D : ℝ) = y * D + z * D + u * D + v * D + w * D from fun _ _ _ _ _ _ => by ring]
  exact collect hmain p1 hC hX p3 p5

end OddHulls.C.Check
