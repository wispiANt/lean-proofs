module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Kernel.StarCheck

/-! Soundness of `StarBound.check`: the pentagon star bound over the reals. -/

@[expose] public section
noncomputable section
namespace StarBound
open Real

/-! The quantities in the pentagon star bound. -/
def t : ℝ := π/5
def s : ℝ := sin (t/2)
def c : ℝ := cos (t/2)
def r : ℝ := 2*s
def δ : ℝ := s/2
def ρ : ℝ := r + δ
def β : ℝ := 2*ρ
def α : ℝ := cot (t/2)/10
def C : ℝ := 10*sin t*(r^2 + δ^2) + 40*s*r*δ
def h : ℝ := 1.44
def W (n : ℕ) : ℝ := c*(n-1) - 0.286
def q (n : ℕ) : ℝ := W n - h
def D (q : ℝ) : ℝ := s^2*min (q*β/(10*s)) (β^2/sin t)
/-- Angle between the off vector and the five hub lines. -/
def θ : Fin 5 → ℝ := ![0, t, 2*t, 2*t, t]
/-- Slope and intercept `(b,f)` for an affected group on line `i` with supporting angle `z`, or no group. -/
def aff (i : Fin 5) : Option ℝ → ℝ × ℝ
  | some z => (max 0 (h*sin (θ i) + β*cos z - β), β*h*cos (θ i - z))
  | none => (0, β*h)
/-- The vector `b`: both slopes on their lines, the maximum on a common line. -/
def load (i j : Fin 5) (x y : ℝ) (l : Fin 5) : ℝ :=
  if i = j then (if l = i then max x y else 0) else (if l = i then x else 0) + (if l = j then y else 0)
def M (i j : Fin 5) : ℝ :=
  (2*cos t*(if i = j then 1 else 0) - (if j = i+1 ∨ i = j+1 then 1 else 0))/(2*sin t)
/-- The star bound with the constant `C` and the transfer charge `α h²`. -/
def star (n : ℕ) (i j : Fin 5) (x y : Option ℝ) : ℝ :=
  let b := load i j (aff i x).1 (aff j y).1
  let d := β/(5*s) + ∑ l, b l/5
  C + β*q n + α*q n^2 + (q n*d + (∑ k, ∑ l, b k*M k l*b l + 5*tan (t/2)*d^2)/2 + (aff i x).2 + (aff j y).2)
    - D (q n) + α*h^2
def T (n : ℕ) : ℝ := (T2 n).1*sin (π/5) + (T2 n).2*sin (2*π/5)

/-! Constants. -/
lemma s_eq : s = (√5-1)/4 := by
  have h5 : √5^2 = 5 := Real.sq_sqrt (by norm_num)
  have h1 : (1:ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h2 := cos_two_mul_eq_one_sub (t/2)
  rw [show 2*(t/2) = π/5 by unfold t; ring, cos_pi_div_five] at h2
  have h3 : 0 < s := sin_pos_of_pos_of_lt_pi (by unfold t; positivity) (by unfold t; linarith [pi_pos])
  have h4 : (s - (√5-1)/4)*(s + (√5-1)/4) = 0 := by unfold s at *; nlinarith
  rcases mul_eq_zero.1 h4 with h | h <;> linarith
lemma s_bd : 0.309016994 < s ∧ s < 0.309016995 := by
  rw [s_eq]
  have h1 : (2.2360679774:ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have h2 : √5 < (2.2360679775:ℝ) := by rw [Real.sqrt_lt'] <;> norm_num
  constructor <;> linarith
lemma s_pos : 0 < s := by linarith [s_bd.1]
lemma sc : s^2 + c^2 = 1 := sin_sq_add_cos_sq _
lemma c_pos : 0 < c := cos_pos_of_mem_Ioo ⟨by unfold t; linarith [pi_pos], by unfold t; linarith [pi_pos]⟩
lemma s_sq : s^2 = (1-2*s)/4 := by
  rw [s_eq]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
lemma c_bd : 0.951056516 < c ∧ c < 0.951056517 := by
  have := s_bd; have := c_pos; have := sc; have := s_sq
  constructor <;> nlinarith
lemma sin_t : sin t = 2*s*c := by rw [show t = 2*(t/2) by ring, sin_two_mul]; rfl
lemma cos_t : cos t = 1 - 2*s^2 := by rw [show t = 2*(t/2) by ring, cos_two_mul_eq_one_sub]; rfl
lemma sin_2t : sin (2*t) = c := by
  rw [show 2*t = π/2 - t/2 by unfold t; ring, sin_pi_div_two_sub]; rfl
lemma cos_2t : cos (2*t) = s := by
  rw [show 2*t = π/2 - t/2 by unfold t; ring, cos_pi_div_two_sub]; rfl
lemma st_bd : 0.587785252 < sin t ∧ sin t < 0.587785253 := by
  have := s_bd; have := c_bd; have := sc; have := s_sq
  have h1 : (sin t)^2 = (1-s)/2 := by
    rw [sin_t, show (2*s*c)^2 = 4*s^2*(1-s^2) by rw [← sc]; ring]; nlinarith
  have h2 : 0 < sin t := by rw [sin_t]; nlinarith
  constructor <;> nlinarith
lemma ct_bd : 0 < cos t ∧ cos t < 0.809016995 := by
  rw [cos_t, s_sq]; constructor <;> linarith [s_bd.1, s_bd.2]

/-! The checker says what it should. -/
lemma all_iff {A : Type} (f : A → Bool) (l : List A) : all f l = true ↔ ∀ x ∈ l, f x = true := by
  induction l with
  | nil => simp [all]
  | cons a l ih =>
    have : all f (a :: l) = cond (f a) (all f l) false := rfl
    rw [this]; cases h : f a <;> simp [h, ih]

/-- Twice the star expression without the terms that depend on `n` only. -/
def E (κ τ k b₁ b₂ g₁ g₂ : ℝ) : ℝ := g₁ + g₂ + (b₁+b₂)*(k + τ*(b₁+b₂)) - κ*(b₁*b₂)

lemma E_mono {κ κ' τ τ' k k' b₁ b₂ g₁ g₂ B₁ B₂ G₁ G₂ : ℝ} (hκ' : κ' ≤ κ) (hκ : 0 ≤ κ) (hk : κ*h ≤ k)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ τ') (hk' : k ≤ k') (h₁ : 0 ≤ b₁) (h₂ : 0 ≤ b₂) (h₃ : b₁ ≤ B₁) (h₄ : b₂ ≤ B₂)
    (h₅ : B₁ ≤ h) (h₆ : B₂ ≤ h) (h₇ : g₁ ≤ G₁) (h₈ : g₂ ≤ G₂) :
    E κ τ k b₁ b₂ g₁ g₂ ≤ E κ' τ' k' B₁ B₂ G₁ G₂ := by
  have a₁ : 0 ≤ (B₁-b₁)*(k-κ*b₂) := mul_nonneg (by linarith) (by nlinarith)
  have a₂ : 0 ≤ (B₂-b₂)*(k-κ*B₁) := mul_nonneg (by linarith) (by nlinarith)
  have a₃ : 0 ≤ (κ-κ')*(B₁*B₂) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have a₄ : 0 ≤ (B₁+B₂)*(k'-k) := mul_nonneg (by linarith) (by linarith)
  have a₅ : (b₁+b₂)^2 ≤ (B₁+B₂)^2 := by gcongr
  have a₆ : τ*(b₁+b₂)^2 ≤ τ'*(B₁+B₂)^2 := mul_le_mul hτ' a₅ (sq_nonneg _) (hτ.trans hτ')
  unfold E; nlinarith

lemma pairs_sound {k : ℕ} {X Y rows : List (ℕ × ℕ)} (hc : pairs k X Y rows = true) {r p p' : ℕ × ℕ}
    (hr : r ∈ rows) (hp : p ∈ X) (hp' : p' ∈ Y) :
    E (k/10^9) (64983940/10^9) (r.1/10^18) (p.1/10^9) (p'.1/10^9) (p.2/10^27) (p'.2/10^27) ≤ (r.2:ℝ)/10^27 := by
  simp only [pairs, all_iff] at hc
  have h := Nat.le_of_ble_eq_true (hc r hr p hp p' hp')
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have h' : ((p.2+p'.2+(p.1+p'.1)*(r.1+64983940*(p.1+p'.1)) : ℕ):ℝ) ≤ ((r.2+k*(p.1*p'.1) : ℕ):ℝ) := by
    exact_mod_cast h
  push_cast at h'
  unfold E
  linarith

/-- What a piece list gives: it dominates every slope `b` and `cot t b² + 2 f`. -/
def Dom (P : List (ℕ × ℕ)) (b f : ℝ) : Prop :=
  ∃ p ∈ P, b ≤ p.1/10^9 ∧ (p.1:ℝ)/10^9 ≤ h ∧ cos t/sin t*b^2 + 2*f ≤ p.2/10^27

lemma cot_bd : 0 < cos t/sin t ∧ cos t/sin t ≤ 1.376381930 := by
  have h1 := st_bd; have h2 := ct_bd
  refine ⟨div_pos h2.1 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith
lemma beta_eq : β = 5*s := by unfold β ρ r δ; ring

lemma cover_sound {sn cs : ℤ} {φ : ℝ} (h1 : 0 ≤ sin φ) (h2 : sin φ ≤ sn/10^9) (h3 : 0 ≤ cos φ) (h4 : cos φ ≤ cs/10^9) (z : ℝ) :
    ∀ (P Q : List (ℕ × ℕ)) (y : ℤ), cover sn cs y P Q = true → ((y:ℝ)/10^9)^2 ≤ 1 - cos z →
    h*sin φ + β*cos z - β ≤ 0 ∨ Dom P (max 0 (h*sin φ + β*cos z - β)) (β*h*cos (φ-z)) := by
  have hs := s_bd
  have hb : 5*0.309016994 ≤ β := by rw [beta_eq]; linarith
  have hb' : β ≤ 5*0.309016995 := by rw [beta_eq]; linarith
  intro P
  induction P with
  | nil =>
    intro Q y hc hy
    cases Q with
    | cons => simp [cover] at hc
    | nil =>
      left
      simp only [cover, decide_eq_true_eq] at hc
      have hc' : (1440000000*sn*10^9:ℝ) ≤ 5*309016994*y^2 := by exact_mod_cast hc
      have : h*sin φ ≤ h*(sn/10^9) := by unfold h; gcongr
      have : 5*0.309016994*((y:ℝ)/10^9)^2 ≤ β*(1-cos z) := by gcongr
      unfold h at *; linarith
  | cons p P ih =>
    intro Q y hc hy
    cases Q with
    | nil => simp [cover] at hc
    | cons w Q =>
      simp only [cover, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hw, hp, hS⟩, hB⟩, hG⟩, hc⟩ := hc
      by_cases hv : (((w.1:ℤ):ℝ)/10^9)^2 ≤ 1 - cos z
      · rcases ih Q _ hc hv with h5 | ⟨p', h5, h6⟩
        · exact .inl h5
        · exact .inr ⟨p', List.mem_cons_of_mem _ h5, h6⟩
      right
      rw [not_le] at hv
      set v := 1 - cos z with hvd
      have hw' : (w.1:ℝ) ≤ 10^9 := by exact_mod_cast hw
      have hp' : (p.1:ℝ) ≤ 1440000000 := by exact_mod_cast hp
      have hS' : (2*10^18*w.1^2:ℝ) ≤ w.2^2*10^18 + w.1^4 := by exact_mod_cast hS
      have hB' : (1440000000*sn*10^9:ℝ) ≤ p.1*10^18 + 5*309016994*y^2 := by exact_mod_cast hB
      have hY : ((w.1:ℝ)/10^9)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have hv' : v < ((w.1:ℝ)/10^9)^2 := by simpa using hv
      have b1 : max 0 (h*sin φ + β*cos z - β) ≤ (p.1:ℝ)/10^9 := by
        have : h*sin φ ≤ h*(sn/10^9) := by unfold h; gcongr
        have : 5*0.309016994*((y:ℝ)/10^9)^2 ≤ β*v := by gcongr
        refine max_le (by positivity) ?_
        unfold h at *; linarith
      have b2 : cos t/sin t*(max 0 (h*sin φ + β*cos z - β))^2 ≤ 1.376381930*((p.1:ℝ)/10^9)^2 := by
        have := cot_bd
        gcongr
        exact this.2
      have f1 : β*h*cos (φ-z) ≤ 5*0.309016995*1.44 := by
        have := cos_le_one (φ-z)
        have : β*h*cos (φ-z) ≤ β*h*1 := by unfold h; gcongr
        unfold h at *; linarith
      have hsz : sin z ≤ (w.2:ℝ)/10^9 := by
        apply le_of_sq_le_sq _ (by positivity)
        have h6 := sin_sq_add_cos_sq z
        have h7 : (0:ℝ) ≤ (((w.1:ℝ)/10^9)^2 - v)*(2 - ((w.1:ℝ)/10^9)^2 - v) := mul_nonneg (by linarith) (by linarith)
        rw [show cos z = 1 - v by rw [hvd]; ring] at h6
        nlinarith
      have f2 : β*h*cos (φ-z) ≤ 5*0.309016995*1.44*(cs/10^9*(1-((y:ℝ)/10^9)^2) + sn/10^9*(w.2/10^9)) := by
        have h6 : cos φ*cos z ≤ cs/10^9*(1-((y:ℝ)/10^9)^2) :=
          mul_le_mul h4 (by linarith) (by linarith) (h3.trans h4)
        have h7 : sin φ*sin z ≤ sn/10^9*(w.2/10^9) :=
          (mul_le_mul_of_nonneg_left hsz h1).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        have h8 : 0 ≤ cs/10^9*(1-((y:ℝ)/10^9)^2) + sn/10^9*(w.2/10^9) :=
          add_nonneg (mul_nonneg (h3.trans h4) (by linarith)) (mul_nonneg (h1.trans h2) (by positivity))
        have h9 : 0 ≤ β*h ∧ β*h ≤ 5*0.309016995*1.44 := by unfold h; constructor <;> linarith
        rw [cos_sub]
        exact (mul_le_mul_of_nonneg_left (add_le_add h6 h7) h9.1).trans (mul_le_mul_of_nonneg_right h9.2 h8)
      refine ⟨p, List.mem_cons_self, b1, ?_, ?_⟩
      · unfold h; linarith
      rcases hG with hG | hG
      · have : (1376381930*p.1^2 + 10*309016995*1440000000*10^9:ℝ) ≤ p.2 := by exact_mod_cast hG
        linarith
      have : (1376381930*p.1^2*10^18 + 10*309016995*1440000000*(cs*(10^18-y^2) + sn*w.2*10^9):ℝ) ≤ p.2*10^18 := by
        exact_mod_cast hG
      linarith

/-- Every admissible slope and intercept on a line at angle `φ` is dominated by a listed piece. -/
lemma pieces_sound {sn cs : ℤ} {φ : ℝ} (h1 : 0 ≤ sin φ) (h2 : sin φ ≤ sn/10^9) (h3 : 0 ≤ cos φ) (h4 : cos φ ≤ cs/10^9)
    {P Q : List (ℕ × ℕ)} (hc : pieces sn cs P Q = true) :
    (∀ z, Dom P (max 0 (h*sin φ + β*cos z - β)) (β*h*cos (φ-z))) ∧ Dom P 0 (β*h) := by
  cases P with
  | nil => simp [pieces] at hc
  | cons z₀ P =>
    simp only [pieces, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hz, hZ⟩, hc⟩ := hc
    have hz' : (z₀.1:ℝ) ≤ 1440000000 := by exact_mod_cast hz
    have hZ' : (10*309016995*1440000000*10^9:ℝ) ≤ z₀.2 := by exact_mod_cast hZ
    have hs := s_bd
    have h0 : ∀ f ≤ β*h, Dom (z₀ :: P) 0 f := fun f hf =>
      ⟨z₀, List.mem_cons_self, by positivity, by unfold h; linarith, by unfold h at hf; rw [beta_eq] at hf; linarith⟩
    refine ⟨fun z => ?_, h0 _ le_rfl⟩
    rcases cover_sound h1 h2 h3 h4 z P Q 0 hc (by simp [cos_le_one]) with h5 | ⟨p, h5, h6⟩
    · rw [max_eq_left h5]
      exact h0 _ (mul_le_of_le_one_right (by rw [beta_eq]; unfold h; linarith) (cos_le_one _))
    · exact ⟨p, List.mem_cons_of_mem _ h5, h6⟩


/-- The two lines are both at angle `2t`, so they are equal or adjacent. -/
def near (i j : Fin 5) : ℝ := if (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3) then 1/sin t else 0

lemma quad_le (i j : Fin 5) {k τ x y : ℝ} (hk : 1/sin t*h ≤ k) (hτ : 0 ≤ τ) (h1 : 0 ≤ x) (h2 : 0 ≤ y) (h3 : x ≤ h) (h4 : y ≤ h) :
    (∑ l, load i j x y l)*(k + τ*∑ l, load i j x y l) + ∑ k, ∑ l, load i j x y k*M k l*load i j x y l ≤
    E (near i j) τ k x y (cos t/sin t*x^2) (cos t/sin t*y^2) := by
  have hs := st_bd; have hA := cot_bd.1.le
  have hB : 0 < 1/sin t := by have : 0 < sin t := by linarith
                              positivity
  have hM : ∀ a b, M a b = if a = b then cos t/sin t else if b = a+1 ∨ a = b+1 then -(1/sin t)/2 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [M] <;> field_simp
  simp only [hM]
  unfold near
  generalize 1/sin t = B at *
  generalize cos t/sin t = A at *
  have h5 : 0 ≤ B*(x*y) := mul_nonneg hB.le (mul_nonneg h1 h2)
  have h6 : max x y*(k + τ*max x y) + max x y*A*max x y ≤ A*x^2 + A*y^2 + (x+y)*(k + τ*(x+y)) - B*(x*y) := by
    have hB' : 0 ≤ B := hB.le
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg h1 (sub_nonneg.2 ((mul_le_mul_of_nonneg_left h4 hB').trans hk)), mul_nonneg hA (sq_nonneg x),
        mul_nonneg hτ (mul_nonneg h1 h2), mul_nonneg hτ (sq_nonneg x)]
    · rw [max_eq_left h]
      nlinarith [mul_nonneg h2 (sub_nonneg.2 ((mul_le_mul_of_nonneg_left h3 hB').trans hk)), mul_nonneg hA (sq_nonneg y),
        mul_nonneg hτ (mul_nonneg h1 h2), mul_nonneg hτ (sq_nonneg y)]
  fin_cases i <;> fin_cases j <;> simp [load, E, Fin.sum_univ_five] <;> linarith

/-! The two sides that depend on `n`. -/
lemma tan_eq : tan (t/2) = s/c := tan_eq_sin_div_cos _
lemma tan_bd : 0 ≤ tan (t/2)/5 ∧ tan (t/2)/5 ≤ 0.064983940 := by
  have := s_bd; have := c_bd; rw [tan_eq]
  refine ⟨by have := c_pos; have := s_pos; positivity, ?_⟩
  rw [div_div, div_le_iff₀ (by linarith)]; linarith
lemma q_bd (n : ℕ) (hn : 13 ≤ n) : 9.68 ≤ q n ∧ q n ≤ 0.951056517*((n:ℝ)-1) - 1.726 := by
  have hc := c_bd
  have : (13:ℝ) ≤ n := by exact_mod_cast hn
  unfold q W h; constructor <;> nlinarith

lemma row_sound {n : ℕ} (hn : 13 ≤ n) {w : ℕ × ℕ} (hc : rowOK n w = true) :
    2*q n/5 + 2*tan (t/2) ≤ (w.1:ℝ)/10^18 ∧
    (w.2:ℝ)/10^27 < 2*(T n - C - β*q n - α*q n^2 - α*h^2 + D (q n)) - 2*q n - 5*tan (t/2) := by
  have hq := q_bd n hn; have hs := s_bd; have hcc := c_bd; have hst := st_bd; have hs0 := s_pos; have htan := tan_bd
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨ha, hb, hK⟩, hR⟩ := hc
  have hK' : ((2*(951056517*((n:ℝ)-1) - 1726000000) + 50*64983940)*10^9:ℝ) ≤ 5*w.1 := by exact_mod_cast hK
  refine ⟨by linarith, ?_⟩
  set Q : ℝ := 0.951056517*((n:ℝ)-1) - 1.726 with hQ
  have hR' : ((w.2:ℝ) + 2*3565801040*10^18 + 10*309016995*(951056517*((n:ℝ)-1) - 1726000000)*10^9
    + 2*307768360*((951056517*((n:ℝ)-1) - 1726000000)^2 + 1440000000^2) + 2*(951056517*((n:ℝ)-1) - 1726000000)*10^18
    + 25*64983940*10^18) < 2*((T2 n).1*587785252 + (T2 n).2*951056516)*10^18 + 2*387838300*10^18 := by exact_mod_cast hR
  rw [show 951056517*((n:ℝ)-1) - 1726000000 = Q*10^9 by rw [hQ]; ring] at hR'
  have hT : (T2 n).1*0.587785252 + (T2 n).2*0.951056516 ≤ T n := by
    have h1 : (0:ℝ) ≤ (T2 n).1 := by exact_mod_cast ha
    have h2 : (0:ℝ) ≤ (T2 n).2 := by exact_mod_cast hb
    unfold T
    rw [show 2*π/5 = 2*t by unfold t; ring, sin_2t, show π/5 = t from rfl]
    gcongr <;> linarith
  have hC : C ≤ 3.565801040 := by
    have h1 : C = 42.5*(sin t*s^2) + 40*s^3 := by unfold C r δ; ring
    have h2 : sin t*s^2 ≤ 0.587785253*0.309016995^2 := by
      have := hs.2.le; have := hst.2.le; gcongr
    have h3 : s^3 ≤ 0.309016995^3 := pow_le_pow_left₀ (by linarith) hs.2.le 3
    rw [h1]; norm_num at h2 h3 ⊢; linarith
  have hα : 0 ≤ α ∧ α ≤ 0.307768360 := by
    have h1 : α = c/s/10 := by unfold α; rw [cot_eq_cos_div_sin]; rfl
    rw [h1, div_div]
    exact ⟨by have := c_pos; positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have h1 : β*q n ≤ 5*0.309016995*Q := by rw [beta_eq]; gcongr <;> linarith
  have h2 : α*q n^2 ≤ 0.307768360*Q^2 := by gcongr <;> linarith
  have h3 : α*h^2 ≤ 0.307768360*1.44^2 := by unfold h; gcongr; exact hα.2
  have hD : 0.387838300 ≤ D (q n) := by
    have h1 : 0.309016994^2 ≤ s^2 := by gcongr; linarith
    have h2 : 4.061496 ≤ min (q n*β/(10*s)) (β^2/sin t) := by
      apply le_min
      · rw [beta_eq, le_div_iff₀ (by linarith)]; nlinarith
      · rw [le_div_iff₀ (by linarith), beta_eq]; nlinarith
    unfold D
    nlinarith
  linarith

lemma rows_sound (rows : List (ℕ × ℕ)) : ∀ m, rowsOK m rows = true → ∀ n, m ≤ n → n < m + rows.length →
    ∃ r ∈ rows, rowOK n r = true := by
  induction rows with
  | nil => intro m _ n h1 h2; simp at h2; omega
  | cons a l ih =>
    intro m hc n h1 h2
    simp only [rowsOK, Bool.and_eq_true] at hc
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨a, List.mem_cons_self, hc.1⟩
    obtain ⟨r, h3, h4⟩ := ih _ hc.2 n h1 (by simp at h2; omega)
    exact ⟨r, List.mem_cons_of_mem _ h3, h4⟩

/-- **Soundness.** If the integer check accepts, then for each `n` with a row, every pair of lines and all real
supporting angles (or an absent group), the star bound with its constant is below `T n`. -/
theorem star_lt_of_check {m : ℕ} {rows P₁ Q₁ P₂ Q₂ : List (ℕ × ℕ)} (hc : check m rows P₁ Q₁ P₂ Q₂ = true) (hm : 13 ≤ m)
    {n : ℕ} (h1 : m ≤ n) (h2 : n < m + rows.length) (i j : Fin 5) (x y : Option ℝ) : star n i j x y < T n := by
  have hs := s_bd; have hcc := c_bd; have hst := st_bd; have hct := ct_bd
  simp only [check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hr, hp₁⟩, hp₂⟩, ⟨c₁, c₂⟩, c₃⟩ := hc
  have d₁ := pieces_sound (φ := t) (by linarith) (by push_cast; linarith) hct.1.le (by push_cast; linarith) hp₁
  have d₂ := pieces_sound (φ := 2*t) (by rw [sin_2t]; linarith) (by rw [sin_2t]; push_cast; linarith)
    (by rw [cos_2t]; linarith) (by rw [cos_2t]; push_cast; linarith) hp₂
  have near₂ : ∀ i x, (i = 2 ∨ i = 3) → Dom P₂ (aff i x).1 (aff i x).2 := by
    intro i x hi
    have : θ i = 2*t := by rcases hi with rfl | rfl <;> simp [θ]
    cases x <;> simp only [aff, this]
    exacts [d₂.2, d₂.1 _]
  have near₁ : ∀ i x, ¬(i = 2 ∨ i = 3) → Dom P₁ (aff i x).1 (aff i x).2 := by
    intro i x hi
    cases x with
    | none => exact d₁.2
    | some z =>
      have : i = 0 ∨ θ i = t := by revert hi; fin_cases i <;> simp [θ]
      rcases this with rfl | h
      · obtain ⟨p, h5, h6, h7, h8⟩ := d₁.2
        have hb : 0 ≤ β*h := by rw [beta_eq]; unfold StarBound.h; linarith
        have e : (aff 0 (some z)).1 = 0 := by
          simp only [aff, θ, Matrix.cons_val_zero, sin_zero]
          exact max_eq_left (by have := cos_le_one z; rw [beta_eq]; nlinarith)
        have e' : (aff 0 (some z)).2 ≤ β*h := mul_le_of_le_one_right hb (cos_le_one _)
        rw [e]
        exact ⟨p, h5, h6, h7, by linarith⟩
      · simp only [aff, h]; exact d₁.1 _
  have range : ∀ i x, 0 ≤ (aff i x).1 ∧ (aff i x).1 ≤ h := by
    intro i x
    cases x with
    | none => exact ⟨le_rfl, by unfold h; norm_num [aff]⟩
    | some z =>
      refine ⟨le_max_left _ _, max_le (by unfold h; norm_num) ?_⟩
      have := sin_le_one (θ i); have := cos_le_one z
      rw [beta_eq]; unfold h; nlinarith
  obtain ⟨w, hw, hw'⟩ := rows_sound rows m hr n h1 h2
  obtain ⟨hk, hR⟩ := row_sound (hm.trans h1) hw'
  have htan := tan_bd; have hq := (q_bd n (hm.trans h1)).1
  have hcsc : 1.701301610 ≤ 1/sin t ∧ 1/sin t ≤ 1.8 := by
    rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]; constructor <;> linarith
  have hkk : 1/sin t*h ≤ 2*q n/5 + 2*tan (t/2) := by unfold h; linarith
  let K := fun i j x y => E (near i j) (tan (t/2)/5) (2*q n/5 + 2*tan (t/2)) (aff i x).1 (aff j y).1
      (cos t/sin t*(aff i x).1^2 + 2*(aff i x).2) (cos t/sin t*(aff j y).1^2 + 2*(aff j y).2) ≤ (w.2:ℝ)/10^27
  have fin : ∀ {i j x y} {κ : ℕ} {P P' : List (ℕ × ℕ)}, pairs κ P P' rows = true → (κ:ℝ)/10^9 ≤ near i j →
      Dom P (aff i x).1 (aff i x).2 → Dom P' (aff j y).1 (aff j y).2 → K i j x y := by
    rintro i j x y κ P P' hc hκ ⟨p, h5, h6, h7, h8⟩ ⟨p', g5, g6, g7, g8⟩
    have hn : 0 ≤ near i j ∧ near i j ≤ 1/sin t := by unfold near; split_ifs <;> constructor <;> linarith
    exact (E_mono hκ hn.1 ((mul_le_mul_of_nonneg_right hn.2 (by unfold h; norm_num)).trans hkk) htan.1 (by linarith)
      hk (range i x).1 (range j y).1 h6 g6 h7 g7 h8 g8).trans (pairs_sound hc hw h5 g5)
  have key : K i j x y := by
    by_cases hi : i = 2 ∨ i = 3 <;> by_cases hj : j = 2 ∨ j = 3
    · exact fin c₃ (by simp only [near, hi, hj]; push_cast; simp at *; linarith) (near₂ _ _ hi) (near₂ _ _ hj)
    · have := fin (i := j) (j := i) c₂ (by simp [near, hj]) (near₁ _ y hj) (near₂ _ x hi)
      simp only [K, E, near, hi, hj, false_and, and_false, ite_false] at this ⊢
      linarith
    · exact fin c₂ (by simp [near, hi]) (near₁ _ _ hi) (near₂ _ _ hj)
    · exact fin c₁ (by simp [near, hi]) (near₁ _ _ hi) (near₁ _ _ hj)
  have hquad := quad_le i j hkk htan.1 (range i x).1 (range j y).1 (range i x).2 (range j y).2
  have hd : β/(5*s) = 1 := by rw [beta_eq]; exact div_self (by linarith)
  simp only [star, hd, ← Finset.sum_div]
  simp only [K, E] at key hquad
  generalize (∑ l, load i j (aff i x).1 (aff j y).1 l) = u at *
  nlinarith

/-- The star bound for pentagons with `15 ≤ n ≤ 24`. -/
theorem star_lt (n : ℕ) (h1 : 15 ≤ n) (h2 : n ≤ 24) (i j : Fin 5) (x y : Option ℝ) : star n i j x y < T n :=
  star_lt_of_check check16 (by norm_num) h1 (Nat.lt_succ_of_le h2) i j x y

end StarBound
