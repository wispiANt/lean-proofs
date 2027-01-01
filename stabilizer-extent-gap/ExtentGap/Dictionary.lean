module
public import ExtentGap.Restriction
public import ExtentGap.Transfer

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n k : ℕ}

def Supported (k : ℕ) (s : Bits n → ℂ) :=
  ∃ (e : Bits k → Bits n) (l q : Bits k → Bool),
    Affine add e ∧ (∀ x y, l (add x y) = (l x ^^ l y)) ∧ Quadratic q ∧
    (∀ x, s (e x) = scale k * phase (q x) * (if l x then Complex.I else 1)) ∧
    ∀ p, p ∉ Set.range e → s p = 0

theorem support_dim {s : Bits n → ℂ} (hs : Stabilizer add s) :
    ∃ k ≤ n, Supported k s := by
  obtain ⟨k,e,l,q,he,ht⟩ := hs
  refine ⟨k,?_,e,l,q,he,ht⟩
  have h := Fintype.card_le_of_injective e (fun _ _ => he.1 _ _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Bits] using h

theorem supported_moment (m : ℕ) {s : Bits n → ℂ} (hs : Supported k s) :
    ∑ f : PolynomialSample n, ‖pairing (wave f.1) s‖ ^ (2*m) ≤
      (scale n * scale k)^(2*m) *
        ((Fintype.card (PolynomialSample n) : ℝ) * momentCount k m) := by
  obtain ⟨e,l,q,he,_,_,hv,hz⟩ := hs
  let w := fun i => phase (q i) * (if l i then Complex.I else 1)
  have hw (i) : ‖w i‖ ≤ 1 := by
    unfold w
    cases q i <;> cases l i <;> simp [phase,sign]
  have h (f : PolynomialSample n) :
      pairing (wave f.1) s =
        ((scale n * scale k : ℝ) : ℂ) * ∑ i, w i * phase (f.1 (e i)) := by
    symm
    rw [mul_sum]
    apply Fintype.sum_of_injective e (fun _ _ => he.1 _ _)
    · intro x hx
      simp [hz x hx]
    · intro i
      have hb (b) : star (phase b) = phase b := by cases b <;> simp [phase,sign]
      rw [hv, wave, star_mul, hb, Complex.ofReal_mul, show star (scale n : ℂ) = ↑(scale n) from Complex.conj_ofReal _]
      unfold w
      ac_rfl
  have hp : 0 ≤ scale n * scale k := by unfold scale; positivity
  simp_rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, mul_pow,
    ← mul_sum]
  exact mul_le_mul_of_nonneg_left (weighted_restriction m he w hw) (by unfold scale; positivity)

def bit (i : Fin k) : Bits k := fun j => decide (j = i)

theorem bits_induct {P : Bits k → Prop} (hz : P (fun _ => false))
    (hm : ∀ (x : Bits k) i, P x → P (add x (bit i))) (x : Bits k) : P x := by
  let supp := fun y : Bits k => univ.filter fun i => y i = true
  suffices ∀ t : Finset (Fin k), P (fun i => decide (i ∈ t)) by
    simpa [supp] using this (supp x)
  intro t
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    have he : (fun j => decide (j ∈ insert i s)) =
        add (fun j => decide (j ∈ s)) (bit i) := by
      funext j
      by_cases h : j = i
      · simp [h,hi,add,bit]
      · simp [h,add,bit]
    rw [he]
    exact hm _ i ih

def origin : Bits k := fun _ => false

theorem ze (x : Bits k) : add x origin = x := by funext i; simp [origin, add]

def record {α : Type} (f : Bits k → α) := (f origin, fun i => f (bit i))

theorem affine_ext {α : Type} {op : α → α → α} {f g : Bits k → α}
    (hf : ∀ x y z, f (add (add x y) z) = op (op (f x) (f y)) (f z))
    (hg : ∀ x y z, g (add (add x y) z) = op (op (g x) (g y)) (g z))
    (hr : record f = record g) : f = g := by
  have h0 : f origin = g origin := congrArg Prod.fst hr
  have hi (i) : f (bit i) = g (bit i) := congrFun (congrArg Prod.snd hr) i
  funext x
  apply bits_induct (P := fun y => f y = g y) h0 _ x
  intro y i he
  have h := hf y origin (bit i)
  have h' := hg y origin (bit i)
  rw [ze,he,h0,hi] at h
  rw [ze] at h'
  exact h.trans h'.symm

theorem second_zero_affine {q : Bits k → Bool} (h : ∀ a b x, diff b (diff a q) x = false) :
    ∀ x y z, q (add (add x y) z) = ((q x ^^ q y) ^^ q z) := by
  intro x y z
  have ht := h (add x y) (add x z) x
  simp only [diff, add_cancel] at ht
  have hz : add z (add x y) = add (add x y) z := xor_comm _ _
  simp only [hz] at ht
  revert ht
  cases q x <;> cases q y <;> cases q z <;> cases q (add (add x y) z) <;> decide

def qrecord (q : Bits k → Bool) := (q origin, fun i => record (diff (bit i) q))

theorem quadratic_ext {q t : Bits k → Bool} (hq : Quadratic q) (ht : Quadratic t)
    (h : qrecord q = qrecord t) : q = t := by
  have h0 : q origin = t origin := congrArg Prod.fst h
  have hd (i) : diff (bit i) q = diff (bit i) t :=
    affine_ext (op := Bool.xor) (second_zero_affine (hq _)) (second_zero_affine (ht _))
      (congrFun (congrArg Prod.snd h) i)
  funext x
  apply bits_induct (P := fun y => q y = t y) h0 _ x
  intro y i hy
  have he := congrFun (hd i) y
  simp only [diff,hy] at he
  simpa using congrArg (fun b => t y ^^ b) he

abbrev Test (n k : ℕ) := {s : Bits n → ℂ // Supported k s}

abbrev Code (n k : ℕ) :=
  (Bits n × (Fin k → Bits n)) × (Bool × Bits k) × (Bool × (Fin k → Bool × Bits k))

theorem coding (n k : ℕ) : ∃ f : Test n k → Code n k, Function.Injective f := by
  choose e l q h using fun s : Test n k => s.2
  refine ⟨fun s => (record (e s),record (l s),qrecord (q s)), ?_⟩
  intro s t heq
  simp only [Prod.mk.injEq] at heq
  have he := affine_ext (op := add) (h s).1.2 (h t).1.2 heq.1
  have hl (u : Test n k) (x y z : Bits k) :
      l u (add (add x y) z) = ((l u x ^^ l u y) ^^ l u z) := by rw [(h u).2.1,(h u).2.1]
  have hl' := affine_ext (op := Bool.xor) (hl s) (hl t) heq.2.1
  have hq := quadratic_ext (h s).2.2.1 (h t).2.2.1 heq.2.2
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Set.range (e s)
  · obtain ⟨y,rfl⟩ := hx
    rw [(h s).2.2.2.1, he, hl', hq, (h t).2.2.2.1]
  · rw [(h s).2.2.2.2 _ hx,(h t).2.2.2.2 _ (he ▸ hx)]

instance testFintype : Fintype (Test n k) :=
  Fintype.ofInjective _ (coding n k).choose_spec

theorem card_tests (hk : k ≤ n) (hn : 1 ≤ n) :
    Fintype.card (Test n k) ≤ 2 ^ (4*n*(k+1)) := by
  apply (Fintype.card_le_of_injective _ (coding n k).choose_spec).trans
  simp only [Code, Bits, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, ← pow_mul]
  have hc : (2^n * 2^(n*k)) * (2 * 2^k * (2 * (2 * 2^k)^k)) =
      (2:ℕ) ^ ((n+n*k) + ((1+k) + (1+(1+k)*k))) := by
    simp [pow_add,pow_mul]
  rw [hc]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

end ExtentGap
