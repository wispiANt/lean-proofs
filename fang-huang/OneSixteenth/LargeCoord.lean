module
public import OneSixteenth.SignGeneral
public import OneEighth.Cases
public import OneSixteenth.CertCell

@[expose] public section


/-! The large-coordinate clause `split.h3` of `alt_split` (Finite.lean), for down-closed families of
density one sixteenth whose largest bias `b` lies in `[37/100, 3/4]`.

The proof uses identity (2) (`ident_two`). In the `2b` branch it uses the Harris bounds
`τ_g ≤ (1-a)²`, `τ_h ≤ a²` with `a = (1-b)/2`.

Conventions. `F` is down-closed, `chi {i} = -1` on `x i = true`, so the large section is `x i = false`.
The sections are families in `Vertex n` that ignore coordinate `i`:
`G = {x | update x i false ∈ F}`, `H = {x | update x i true ∈ F}`, `g = 8·1_G`, `h = 8·1_H`.
Then `16·1_F = r + q·chi {i}` with `r = g + h`, `q = g - h`, both invariant under toggling `i`.

Main results: `split_h3` (hypothesis `h3` of `alt_split`); `split_large` (the case `b ≥ 3/4`);
`split_h4_le977` and `split_h4_le976` (the `g4tab` entries of `alt_split`'s `h4`
with right end at most `977`, resp. `976`). `OneSixteenth.LargeCoord.Split` plugs them into
`alt_split`. -/
namespace FangHuang
open Finset
variable {n : ℕ}

namespace LC

/-! ### Characters and functions that ignore one coordinate -/

/-- Flip membership of `i`: the symmetric difference with `{i}`. -/
def flipI (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) := if i ∈ S then S.erase i else insert i S

theorem flipI_flipI (i : Fin n) (S : Finset (Fin n)) : flipI i (flipI i S) = S := by
  unfold flipI
  by_cases h : i ∈ S
  · rw [ite_eq_left h, ite_eq_right (notMem_erase i S), insert_erase h]
  · rw [ite_eq_right h, ite_eq_left (mem_insert_self i S), erase_insert h]

theorem chi_insert_single (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) (x : Vertex n) :
    chi (insert i S) x = chi {i} x * chi S x := by
  unfold chi; rw [prod_insert hi, prod_singleton]

theorem chi_flipI (i : Fin n) (S : Finset (Fin n)) (x : Vertex n) :
    chi S x * chi {i} x = chi (flipI i S) x := by
  unfold flipI
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    have e : chi S x = chi {i} x * chi (S.erase i) x := by
      conv_lhs => rw [← insert_erase h]
      exact chi_insert_single i _ (notMem_erase i S) x
    rw [e, mul_comm, ← mul_assoc, ← sq, chi_sq, one_mul]
  · rw [ite_eq_right h, chi_insert_single i S h, mul_comm]

theorem ft_mul_chi (φ : Vertex n → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    ft (fun x => φ x * chi {i} x) S = ft φ (flipI i S) := by
  unfold ft
  refine ex_congr fun x => ?_
  rw [mul_assoc, mul_comm (chi {i} x), chi_flipI]

/-- Invariance under toggling coordinate `i`. -/
def TInv (i : Fin n) (φ : Vertex n → ℝ) : Prop := ∀ x, φ (toggle i x) = φ x

theorem ft_inv_zero (i : Fin n) (φ : Vertex n → ℝ) (hφ : TInv i φ) {S : Finset (Fin n)}
    (hS : i ∈ S) : ft φ S = 0 := by
  have e (x : Vertex n) : φ x * chi S x = (φ x * chi (S.erase i) x) * chi {i} x := by
    conv_lhs => rw [← insert_erase hS, chi_insert_single i _ (notMem_erase i S)]
    ring
  have z := sum_mul_chi_zero i (fun x => φ x * chi (S.erase i) x) fun x => by
    simp only [hφ x, chi_toggle (notMem_erase i S)]
  unfold ft ex
  simp_rw [e]
  rw [z, zero_div]

/-! ### Level masses of functions -/

/-- Level mass of an arbitrary function. -/
noncomputable def levF (φ : Vertex n → ℝ) (j : ℕ) : ℝ := ∑ S : Finset (Fin n) with S.card = j, ft φ S ^ 2

theorem levF_eq (φ : Vertex n → ℝ) (j : ℕ) :
    levF φ j = ∑ S : Finset (Fin n), (if S.card = j then (1:ℝ) else 0) * ft φ S ^ 2 := by
  rw [levF, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split <;> simp

theorem levF_zero (φ : Vertex n → ℝ) : levF φ 0 = ft φ ∅ ^ 2 := by
  have : (univ.filter fun s : Finset (Fin n) => s.card = 0) = {∅} := by ext s; simp
  rw [levF, this, sum_singleton]

theorem levF_one (φ : Vertex n → ℝ) : levF φ 1 = ∑ j, ft φ {j} ^ 2 := by
  have : (univ.filter fun s : Finset (Fin n) => s.card = 1) = univ.image (fun i => {i}) := by
    ext s; simp [card_eq_one, eq_comm]
  rw [levF, this, sum_image (by intro a _ b _ h; simpa using h)]

theorem lev_eq_levF (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (j : ℕ) :
    lev F j = levF (ind 16 F) j := by
  unfold lev levF
  exact sum_congr rfl fun S _ => by rw [ft_eq_coe F hF]

/-- Splitting the spectrum along coordinate `i`, for any weight of the level. -/
theorem split_sum (i : Fin n) (f r q : Vertex n → ℝ) (hr : TInv i r) (hq : TInv i q)
    (hf : ∀ x, f x = r x + q x * chi {i} x) (w : ℕ → ℝ) :
    ∑ S : Finset (Fin n), w S.card * ft f S ^ 2 =
      ∑ S : Finset (Fin n), w S.card * ft r S ^ 2 + ∑ S : Finset (Fin n), w (S.card + 1) * ft q S ^ 2 := by
  have hc (S : Finset (Fin n)) : ft f S = ft r S + ft q (flipI i S) := by
    rw [show f = fun x => r x + q x * chi {i} x from funext hf, ft_add, ft_mul_chi]
  have cross (S : Finset (Fin n)) : ft r S * ft q (flipI i S) = 0 := by
    by_cases h : i ∈ S
    · rw [ft_inv_zero i r hr h, zero_mul]
    · rw [flipI, ite_eq_right h, ft_inv_zero i q hq (mem_insert_self i S), mul_zero]
  have re : ∑ S : Finset (Fin n), w S.card * ft q (flipI i S) ^ 2 =
      ∑ S : Finset (Fin n), w (S.card + 1) * ft q S ^ 2 := by
    have e : ∑ S : Finset (Fin n), w (flipI i (flipI i S)).card * ft q (flipI i S) ^ 2 =
        ∑ T : Finset (Fin n), w (flipI i T).card * ft q T ^ 2 :=
      Equiv.sum_comp (Function.Involutive.toPerm (flipI i) (flipI_flipI i))
        (fun T => w (flipI i T).card * ft q T ^ 2)
    simp only [flipI_flipI] at e
    rw [e]
    refine sum_congr rfl fun T _ => ?_
    by_cases h : i ∈ T
    · rw [ft_inv_zero i q hq h]; ring
    · rw [flipI, ite_eq_right h, card_insert_of_notMem h]
  rw [← re, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [hc]
  linear_combination (2 * w S.card) * cross S

theorem levF_succ (i : Fin n) (f r q : Vertex n → ℝ) (hr : TInv i r) (hq : TInv i q)
    (hf : ∀ x, f x = r x + q x * chi {i} x) (j : ℕ) :
    levF f (j+1) = levF r (j+1) + levF q j := by
  rw [levF_eq, levF_eq, levF_eq, split_sum i f r q hr hq hf (fun k => if k = j+1 then (1:ℝ) else 0)]
  simp only [Nat.add_right_cancel_iff]

/-- The antipodal sum splits as `τ_r - τ_q`. -/
theorem tau_split (i : Fin n) (f r q : Vertex n → ℝ) (hr : TInv i r) (hq : TInv i q)
    (hf : ∀ x, f x = r x + q x * chi {i} x) :
    ∑ S : Finset (Fin n), (-1:ℝ)^S.card * ft f S ^ 2 =
      ex (fun x => r x * r (anti x)) - ex (fun x => q x * q (anti x)) := by
  rw [split_sum i f r q hr hq hf (fun k => (-1:ℝ)^k), ← parseval_anti, ← parseval_anti, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun S _ => ?_ <;> ring

/-- Parity: the second level is at most the even mass above level zero. -/
theorem levF_two_le (φ : Vertex n → ℝ) :
    levF φ 2 ≤ (ex (fun x => φ x * φ x) + ex (fun x => φ x * φ (anti x))) / 2 - ft φ ∅ ^ 2 := by
  have h1 := parseval_two φ φ
  have h2 := parseval_anti φ φ
  have key : ∑ S : Finset (Fin n), (2 * (if S.card = 2 then (1:ℝ) else 0) +
      2 * (if S.card = 0 then (1:ℝ) else 0)) * ft φ S ^ 2 ≤
      ∑ S : Finset (Fin n), (ft φ S * ft φ S + (-1:ℝ)^S.card * (ft φ S * ft φ S)) := by
    refine sum_le_sum fun S _ => ?_
    have e : ft φ S * ft φ S + (-1:ℝ)^S.card * (ft φ S * ft φ S) = (1 + (-1:ℝ)^S.card) * ft φ S ^ 2 := by
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases Nat.even_or_odd S.card with he | ho
    · rw [he.neg_one_pow]
      by_cases c2 : S.card = 2
      · rw [ite_eq_left c2, ite_eq_right (by omega)]; norm_num
      · by_cases c0 : S.card = 0
        · rw [ite_eq_right c2, ite_eq_left c0]; norm_num
        · rw [ite_eq_right c2, ite_eq_right c0]; norm_num
    · rw [ho.neg_one_pow]
      have c2 : S.card ≠ 2 := fun h => by rw [h] at ho; exact absurd ho (by decide)
      have c0 : S.card ≠ 0 := fun h => by rw [h] at ho; exact absurd ho (by decide)
      rw [ite_eq_right c2, ite_eq_right c0]; norm_num
  rw [sum_add_distrib, h1, h2] at key
  have e2 := levF_eq φ 2
  have e0 := levF_eq φ 0
  rw [levF_zero] at e0
  have : ∑ S : Finset (Fin n), (2 * (if S.card = 2 then (1:ℝ) else 0) +
      2 * (if S.card = 0 then (1:ℝ) else 0)) * ft φ S ^ 2 = 2 * levF φ 2 + 2 * ft φ ∅ ^ 2 := by
    rw [e2, e0, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun S _ => by ring
  rw [this] at key
  linarith

/-! ### The two sections -/

section
variable (F : Finset (Vertex n)) (i : Fin n)

/-- The section `x i = c`, extended to ignore coordinate `i`. -/
def sec (c : Bool) : Finset (Vertex n) := univ.filter fun x => Function.update x i c ∈ F

theorem mem_sec (c : Bool) (x : Vertex n) : x ∈ sec F i c ↔ Function.update x i c ∈ F := by
  simp [sec]

theorem update_toggle_same (c : Bool) (x : Vertex n) :
    Function.update (toggle i x) i c = Function.update x i c := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update, toggle, h]

theorem update_toggle_ne {l : Fin n} (hl : l ≠ i) (c : Bool) (x : Vertex n) :
    Function.update (toggle l x) i c = toggle l (Function.update x i c) := by
  funext j
  by_cases h : j = i
  · subst h; simp [Function.update, toggle, Ne.symm hl]
  · by_cases h' : j = l
    · subst h'; simp [Function.update, toggle, h]
    · simp [Function.update, toggle, h, h']

theorem sec_downClosed (hd : DownClosed F) (c : Bool) : DownClosed (sec F i c) := by
  intro x hx l hl
  rw [mem_sec] at hx ⊢
  by_cases h : l = i
  · subst h; rwa [update_toggle_same]
  · rw [update_toggle_ne i h]
    refine hd _ hx l ?_
    rw [Function.update_of_ne h]; exact hl

theorem sec_true_sub (hd : DownClosed F) : sec F i true ⊆ sec F i false := by
  intro x hx
  rw [mem_sec] at hx ⊢
  have := hd _ hx i (by simp)
  have e : toggle i (Function.update x i true) = Function.update x i false := by
    funext j
    by_cases h : j = i
    · subst h; simp [toggle]
    · simp [Function.update, toggle, h]
  rwa [e] at this

theorem ind_sec_inv (c : ℝ) (b : Bool) : TInv i (ind c (sec F i b)) := by
  intro x
  simp only [ind, mem_sec, update_toggle_same]

/-- `16·1_F = (g + h) + (g - h)·chi {i}`. -/
theorem decomp (x : Vertex n) :
    ind 16 F x = (ind 8 (sec F i false) x + ind 8 (sec F i true) x) +
      (ind 8 (sec F i false) x - ind 8 (sec F i true) x) * chi {i} x := by
  simp only [ind, mem_sec, chi_single]
  cases hx : x i
  · have e : Function.update x i false = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [e]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num
  · have e : Function.update x i true = x := by rw [← hx]; exact Function.update_eq_self i x
    rw [e]
    simp only [↓reduceIte]
    split_ifs <;> norm_num

end

/-! ### Coefficient and antipodal bounds for one section -/

theorem ft_single_nonneg (G : Finset (Vertex n)) (hG : DownClosed G) (j : Fin n) :
    0 ≤ ft (ind 8 G) {j} := by
  rw [ft_ind]
  have := abs_sum_chi_le G hG {j} j (mem_singleton_self j)
  have h0 : 0 ≤ ∑ x ∈ G, chi {j} x := (abs_nonneg _).trans this
  exact div_nonneg (mul_nonneg (by norm_num) h0) two_pow_pos'.le

/-- Antipodal pairs cancel in a first-level coefficient: `|ĝ_j| ≤ v = E g - τ_g/8`. -/
theorem abs_ft_single_le (G : Finset (Vertex n)) (j : Fin n) :
    |ft (ind 8 G) {j}| ≤ ex (ind 8 G) - ex (fun x => ind 8 G x * ind 8 G (anti x)) / 8 := by
  rw [ft_ind, ex_ind, ex_anti_ind]
  have hD : ∑ x ∈ G with anti x ∈ G, chi {j} x = 0 := by
    refine sum_involution (fun x _ => anti x) ?_ ?_ ?_ ?_
    · intro x _
      rw [chi_anti, card_singleton]; ring
    · intro x _ _ h
      have := congrFun h j
      cases hx : x j <;> simp [anti, hx] at this
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h2, by rwa [anti_anti]⟩
    · intro x _; exact anti_anti x
  have hs := sum_filter_add_sum_filter_not G (fun x => anti x ∈ G) (fun x => chi {j} x)
  rw [hD, zero_add] at hs
  have hc := card_filter_add_card_filter_not (s := G) (fun x => anti x ∈ G)
  have hb : |∑ x ∈ G, chi {j} x| ≤ (G.card : ℝ) - (G.filter fun x => anti x ∈ G).card := by
    rw [← hs]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_chi]
    rw [sum_const, nsmul_eq_mul, mul_one]
    have : ((G.filter fun x => ¬ anti x ∈ G).card : ℝ) =
        G.card - (G.filter fun x => anti x ∈ G).card := by
      rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast hc
    rw [this]
  have p := two_pow_pos' (n := n)
  rw [abs_div, abs_mul, abs_of_pos p, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  have : (8:ℝ) * G.card / 2^n - 8^2 * (G.filter fun x => anti x ∈ G).card / 2^n / 8 =
      8 * ((G.card : ℝ) - (G.filter fun x => anti x ∈ G).card) / 2^n := by ring
  rw [this]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) p.le

/-- Harris: `τ_g ≤ (E g)²` for a down-closed section. -/
theorem tau_harris (G : Finset (Vertex n)) (hG : DownClosed G) :
    ex (fun x => ind 8 G x * ind 8 G (anti x)) ≤ ex (ind 8 G) ^ 2 := by
  rw [ex_anti_ind, ex_ind]
  have h := anti_card_le G G hG hG
  have p := two_pow_pos' (n := n)
  rw [div_pow, mul_pow, div_le_div_iff₀ p (pow_pos p 2)]
  nlinarith

theorem ind_nonneg (G : Finset (Vertex n)) (x : Vertex n) : 0 ≤ ind 8 G x := by
  unfold ind; split <;> norm_num

theorem ind_mono {G H : Finset (Vertex n)} (hHG : H ⊆ G) (x : Vertex n) : ind 8 H x ≤ ind 8 G x := by
  unfold ind
  by_cases hx : x ∈ H
  · rw [ite_eq_left hx, ite_eq_left (hHG hx)]
  · rw [ite_eq_right hx]; split <;> norm_num

theorem sq_sum_ind {G H : Finset (Vertex n)} (hHG : H ⊆ G) (x : Vertex n) :
    (ind 8 G x + ind 8 H x) * (ind 8 G x + ind 8 H x) = 8 * ind 8 G x + 24 * ind 8 H x := by
  unfold ind
  by_cases hx : x ∈ H
  · rw [ite_eq_left (hHG hx), ite_eq_left hx]; norm_num
  · rw [ite_eq_right hx]; split <;> norm_num

/-! ### Identity (2) -/

section
variable (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card) (hd : DownClosed F) (i : Fin n)

local notation "gg" => ind 8 (sec F i false)
local notation "hh" => ind 8 (sec F i true)

include hF in
/-- Coefficients of `F` through the two sections. -/
theorem coe_split (S : Finset (Fin n)) :
    coe F S = (ft gg S + ft hh S) + (ft gg (flipI i S) - ft hh (flipI i S)) := by
  rw [← ft_eq_coe F hF, show ind 16 F = fun x => (gg x + hh x) + (gg x - hh x) * chi {i} x from
    funext (decomp F i), ft_add, ft_mul_chi, ft_add, ft_sub]

theorem ft_sec_i (c : Bool) : ft (ind 8 (sec F i c)) {i} = 0 :=
  ft_inv_zero i _ (ind_sec_inv F i 8 c) (mem_singleton_self i)

include hF in
theorem mean_g : ex gg = (1 + coe F {i}) / 2 := by
  have e0 := coe_split F hF i ∅
  have e1 := coe_split F hF i {i}
  have f0 : flipI i ∅ = {i} := by simp [flipI]
  have f1 : flipI i {i} = ∅ := by simp [flipI]
  rw [f0, coe_empty F (by exact_mod_cast card_pos16 F hF), ft_sec_i, ft_sec_i] at e0
  rw [f1, ft_sec_i, ft_sec_i] at e1
  rw [ft_empty, ft_empty] at e0 e1
  linarith

include hF in
theorem mean_h : ex hh = (1 - coe F {i}) / 2 := by
  have e0 := coe_split F hF i ∅
  have e1 := coe_split F hF i {i}
  have f0 : flipI i ∅ = {i} := by simp [flipI]
  have f1 : flipI i {i} = ∅ := by simp [flipI]
  rw [f0, coe_empty F (by exact_mod_cast card_pos16 F hF), ft_sec_i, ft_sec_i] at e0
  rw [f1, ft_sec_i, ft_sec_i] at e1
  rw [ft_empty, ft_empty] at e0 e1
  linarith

include hF hd in
/-- **Identity (2)**, as an inequality:
`W₁ + W₂ ≤ b² + 2W₁(g) + 2W₁(h) + 7 - 4b + (τ_g + τ_h)/2 + τ/4`. -/
theorem ident_two :
    lev F 1 + lev F 2 ≤ coe F {i} ^ 2 + 2 * ∑ j, ft gg {j} ^ 2 + 2 * ∑ j, ft hh {j} ^ 2 + 7 -
      4 * coe F {i} + (ex (fun x => gg x * gg (anti x)) + ex (fun x => hh x * hh (anti x))) / 2 +
      tau F / 4 := by
  have ig := ind_sec_inv F i 8 false
  have ih := ind_sec_inv F i 8 true
  have ir : TInv i (fun x => gg x + hh x) := fun x => by simp only [ig x, ih x]
  have iq : TInv i (fun x => gg x - hh x) := fun x => by simp only [ig x, ih x]
  have hf := decomp F i
  have mg := mean_g F hF i
  have mh := mean_h F hF i
  -- the two levels
  have e1 := levF_succ i (ind 16 F) _ _ ir iq hf 0
  have e2 := levF_succ i (ind 16 F) _ _ ir iq hf 1
  simp only [Nat.reduceAdd] at e1 e2
  rw [← lev_eq_levF F hF] at e1 e2
  rw [levF_zero, ft_sub, ft_empty, ft_empty, mg, mh, levF_one] at e1
  rw [levF_one] at e2
  have par : ∑ j, ft (fun x => gg x + hh x) {j} ^ 2 + ∑ j, ft (fun x => gg x - hh x) {j} ^ 2 =
      2 * ∑ j, ft gg {j} ^ 2 + 2 * ∑ j, ft hh {j} ^ 2 := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [ft_add, ft_sub]; ring
  -- parity for `r`
  have p2 := levF_two_le (fun x => gg x + hh x)
  rw [ft_empty, ex_add, mg, mh] at p2
  have er2 : ex (fun x => (gg x + hh x) * (gg x + hh x)) = 16 - 8 * coe F {i} := by
    rw [ex_congr (sq_sum_ind (sec_true_sub F i hd)), ex_add, ex_mul, ex_mul, mg, mh]; ring
  rw [er2] at p2
  -- antipodal sums
  have ht : tau F = ex (fun x => (gg x + hh x) * (gg (anti x) + hh (anti x))) -
      ex (fun x => (gg x - hh x) * (gg (anti x) - hh (anti x))) := by
    unfold tau
    rw [← sum_levels F (fun j => (-1:ℝ)^j)]
    simp only [← ft_eq_coe F hF]
    exact tau_split i _ _ _ ir iq hf
  have hs : ex (fun x => (gg x + hh x) * (gg (anti x) + hh (anti x))) +
      ex (fun x => (gg x - hh x) * (gg (anti x) - hh (anti x))) =
      2 * ex (fun x => gg x * gg (anti x)) + 2 * ex (fun x => hh x * hh (anti x)) := by
    rw [← ex_add, ← ex_mul, ← ex_mul, ← ex_add]
    exact ex_congr fun x => by ring
  linarith

end

/-! ### The endpoint algebra -/

/-- Both branches of the case `.35 ≤ b ≤ .75`, as an inequality between reals. -/
theorem branch_alg (b A B tg th t L : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hL : L ≤ b^2 + 2*A + 2*B + 7 - 4*b + (tg + th)/2 + t/4)
    (hA : A ≤ (2*b)^2 ∨ A ≤ (1 + 3*b/4 - 3*tg/16)^2)
    (hB : B ≤ (1 - 3*b/4 - 3*th/16)^2) (hBn : 0 ≤ 1 - 3*b/4 - 3*th/16)
    (t0 : 0 ≤ th) (t1 : th ≤ tg) (t2 : tg ≤ ((1 + b)/2)^2) (t3 : th ≤ ((1 - b)/2)^2) :
    L ≤ 10 - min (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2) + t/4 := by
  have tg1 : tg ≤ 1 := by nlinarith
  rcases hA with hA | hA
  · -- the `2b` branch, with the Harris bounds
    have hB' : B ≤ (1 - 3*b/4)^2 := by
      refine hB.trans ?_
      have : 1 - 3*b/4 - 3*th/16 ≤ 1 - 3*b/4 := by linarith
      nlinarith
    have := min_le_right (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2)
    nlinarith
  · -- the second term of the maximum
    have := min_le_left (4*b - 1 - 13/4*b^2) (3/4 + 7*b - 83/8*b^2)
    have q1 : tg * tg ≤ tg := by nlinarith
    have q2 : th * th ≤ th := by nlinarith
    have q3 : 0 ≤ b * (tg - th) := mul_nonneg hb0 (by linarith)
    nlinarith

end LC

open LC in
/-- **The large-coordinate clause** for `37/100 ≤ b ≤ 3/4`, from identity (2) and the
Harris bounds. This is exactly the hypothesis `h3` of `alt_split`. -/
theorem split_h3 {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (i : Fin n) (h0 : ∀ j, coe F {j} ≤ coe F {i})
    (b0 : 37/100 ≤ coe F {i}) (b1 : coe F {i} ≤ 3/4) :
    lev F 1 + lev F 2 ≤ 10 - min (4*coe F {i} - 1 - 13/4*coe F {i}^2)
      (3/4 + 7*coe F {i} - 83/8*coe F {i}^2) + tau F / 4 := by
  have hb0 : 0 ≤ coe F {i} := coe_nonneg F hd i
  have hG := sec_downClosed F i hd false
  have hH := sec_downClosed F i hd true
  have hHG := sec_true_sub F i hd
  have mg := mean_g F hF i
  have mh := mean_h F hF i
  -- first-level coefficients of `g` are at most `b`
  have hMg : ∀ j, |ft (ind 8 (sec F i false)) {j}| ≤ coe F {i} := by
    intro j
    rw [abs_of_nonneg (ft_single_nonneg _ hG j)]
    by_cases hj : j = i
    · rw [hj, ft_sec_i]; exact hb0
    · have e := coe_split F hF i {j}
      have fj : flipI i {j} = insert i {j} := by
        simp [flipI, Ne.symm hj]
      rw [fj, ft_inv_zero i _ (ind_sec_inv F i 8 false) (mem_insert_self i _),
        ft_inv_zero i _ (ind_sec_inv F i 8 true) (mem_insert_self i _)] at e
      have := ft_single_nonneg _ hH j
      linarith [h0 j]
  -- the section sign bounds
  have sg := section_sign_bound (sec F i false) (coe F {i}) hMg
  have sh := section_sign_bound (sec F i true) _ (abs_ft_single_le (sec F i true))
  rw [mg] at sg
  rw [mh] at sh
  have th0 : 0 ≤ ex (fun x => ind 8 (sec F i true) x * ind 8 (sec F i true) (anti x)) :=
    ex_nonneg fun x => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  have th1 : ex (fun x => ind 8 (sec F i true) x * ind 8 (sec F i true) (anti x)) ≤
      ex (fun x => ind 8 (sec F i false) x * ind 8 (sec F i false) (anti x)) :=
    ex_mono fun x => mul_le_mul (ind_mono hHG x) (ind_mono hHG _) (ind_nonneg _ _) (ind_nonneg _ _)
  have tg2 := tau_harris _ hG
  have th2 := tau_harris _ hH
  rw [mg] at tg2
  rw [mh] at th2
  -- squares
  have hA : ∑ j, ft (ind 8 (sec F i false)) {j} ^ 2 ≤ (2 * coe F {i})^2 ∨
      ∑ j, ft (ind 8 (sec F i false)) {j} ^ 2 ≤ (1 + 3 * coe F {i} / 4 -
        3 * ex (fun x => ind 8 (sec F i false) x * ind 8 (sec F i false) (anti x)) / 16)^2 := by
    rcases le_max_iff.mp sg with h | h
    · exact Or.inl (Real.sqrt_le_iff.mp h).2
    · right
      have := (Real.sqrt_le_iff.mp h).2
      convert this using 2; ring
  have hB : Real.sqrt (∑ j, ft (ind 8 (sec F i true)) {j} ^ 2) ≤ 1 - 3 * coe F {i} / 4 -
      3 * ex (fun x => ind 8 (sec F i true) x * ind 8 (sec F i true) (anti x)) / 16 := by
    rcases le_max_iff.mp sh with h | h
    · refine h.trans ?_; linarith
    · refine h.trans_eq ?_; ring
  have hB2 := Real.sqrt_le_iff.mp hB
  have I2 := ident_two F hF hd i
  exact branch_alg _ _ _ _ _ _ _ hb0 (by linarith) I2 hA hB2.2 hB2.1 th0 th1 tg2 th2


/-! ## The case `b ≥ 3/4` -/

namespace LC

/-- Fang–Huang's truncated moment at length `√3`: `E(|X| - 2)₊ ≤ 1/4` for `0 ≤ bᵢ ≤ 1`, `Σ bᵢ² = 3`
(the majorant `Phi` and the product estimate of the one-eighth proof). -/
theorem exc_two_le (b : Fin n → ℝ) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1)
    (hs : ∑ i, b i ^ 2 = 3) : exc 2 b ≤ 1/4 := by
  have hP : ∑ x : Vertex n, Phi (lin b x) = 2^n * (∑ i, b i ^ 2 - 1 +
      4/Real.pi * ∏ i, Real.cos (Real.pi * b i / 2) - 27/200 * (1 + ∏ i, Real.cos (Real.pi * b i))) := by
    have e (x : Vertex n) : Phi (lin b x) = lin b x ^ 2 - 1 + 4/Real.pi * Real.cos (Real.pi/2 * lin b x) -
        27/200 * (1 + Real.cos (Real.pi * lin b x)) := by
      unfold Phi; rw [show Real.pi * lin b x / 2 = Real.pi/2 * lin b x by ring]
    simp_rw [e, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      sum_cos_lin, sum_lin_sq]
    have c1 : ∑ _x : Vertex n, (1 : ℝ) = 2^n := by simp
    rw [c1, prod_congr rfl fun i _ => show Real.cos (Real.pi/2 * b i) = Real.cos (Real.pi * b i / 2) by
      ring_nf]
    ring
  have g := (products b h0 h1 3 _ hs.symm (by norm_num) le_rfl rfl).1
  unfold prodA prodB at g
  have hm : exc 2 b ≤ ex (fun x => (1/8) * Phi (lin b x)) := by
    unfold exc
    exact ex_mono fun x => by have := majorant (lin b x); linarith
  rw [ex_mul] at hm
  have : ex (fun x => Phi (lin b x)) = ∑ i, b i ^ 2 - 1 +
      4/Real.pi * ∏ i, Real.cos (Real.pi * b i / 2) - 27/200 * (1 + ∏ i, Real.cos (Real.pi * b i)) := by
    unfold ex; rw [hP]; field_simp
  rw [this, hs] at hm
  linarith

/-- **Section bound at length `√3`**: `W₁(u) ≤ (1 + 2v)²/3` for `u = 8·1_G`, `G`
down-closed, `v = E u - τ_u/8 ≤ 1`. -/
theorem section_sqrt3_bound (G : Finset (Vertex n)) (hG : DownClosed G)
    (hv : ex (ind 8 G) - ex (fun x => ind 8 G x * ind 8 G (anti x)) / 8 ≤ 1) :
    ∑ i, ft (ind 8 G) {i} ^ 2 ≤
      (1 + 2 * (ex (ind 8 G) - ex (fun x => ind 8 G x * ind 8 G (anti x)) / 8))^2 / 3 := by
  obtain ⟨v, hvdef⟩ : ∃ v, v = ex (ind 8 G) - ex (fun x => ind 8 G x * ind 8 G (anti x)) / 8 :=
    ⟨_, rfl⟩
  rw [← hvdef] at hv ⊢
  have hv' : v = 8 * ((G.card : ℝ) - (G.filter fun x => anti x ∈ G).card) / 2^n := by
    rw [hvdef, ex_ind, ex_anti_ind]; ring
  have hDG : ((G.filter fun x => anti x ∈ G).card : ℝ) ≤ G.card := by
    exact_mod_cast card_filter_le _ _
  have hv0 : 0 ≤ v := by rw [hv']; exact div_nonneg (by linarith) two_pow_pos'.le
  have hM (j : Fin n) : ft (ind 8 G) {j} ≤ v := by
    have := abs_ft_single_le G j
    rw [← hvdef] at this
    exact (le_abs_self _).trans this
  have hW0 : 0 ≤ ∑ i, ft (ind 8 G) {i} ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (∑ i, ft (ind 8 G) {i} ^ 2) := ⟨_, rfl⟩
  have hss : ∑ i, ft (ind 8 G) {i} ^ 2 = s ^ 2 := by rw [hsdef, Real.sq_sqrt hW0]
  have hs0 : 0 ≤ s := hsdef ▸ Real.sqrt_nonneg _
  have r3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have r30 : 0 < Real.sqrt 3 := by positivity
  rw [hss]
  by_cases hc : s ≤ Real.sqrt 3 * v
  · have : s ^ 2 ≤ 3 * v ^ 2 := by
      have := mul_self_le_mul_self hs0 hc
      nlinarith
    nlinarith
  · push Not at hc
    have hs : 0 < s := lt_of_le_of_lt (by positivity) hc
    have hb1 (i : Fin n) : Real.sqrt 3 / s * ft (ind 8 G) {i} ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hs]
      have := hM i
      nlinarith
    have hb0 (i : Fin n) : 0 ≤ Real.sqrt 3 / s * ft (ind 8 G) {i} :=
      mul_nonneg (div_nonneg r30.le hs.le) (ft_single_nonneg G hG i)
    have hbs : ∑ i, (Real.sqrt 3 / s * ft (ind 8 G) {i}) ^ 2 = 3 := by
      simp_rw [mul_pow, ← mul_sum, hss, div_pow, r3]
      field_simp
    have hB := exc_two_le _ hb0 hb1 hbs
    have key := first_of_exc 8 2 (Real.sqrt 3) (1 / 4) s G (by norm_num) (by norm_num) r30 hs hss hB
    rw [← hv'] at key
    have : Real.sqrt 3 * s ≤ 1 + 2 * v := by linarith
    have := mul_self_le_mul_self (by positivity) this
    nlinarith

/-- The exponential moment of a sign form: `Σ_x exp(t·Σ cⱼχⱼ(x)) ≤ 2ⁿ exp(t² Σ cⱼ²/2)`. -/
theorem sum_exp_lin_le (c : Fin n → ℝ) (t : ℝ) :
    ∑ x : Vertex n, Real.exp (t * lin c x) ≤ 2^n * Real.exp (t^2 * (∑ j, c j ^ 2) / 2) := by
  have hp := Fintype.prod_sum (fun (j : Fin n) (s : Bool) => Real.exp (t * c j * if s then -1 else 1))
  have e : ∑ x : Vertex n, Real.exp (t * lin c x) =
      ∑ x : Vertex n, ∏ j, Real.exp (t * c j * if x j then -1 else 1) := by
    refine sum_congr rfl fun x _ => ?_
    rw [lin, mul_sum, Real.exp_sum]
    refine prod_congr rfl fun j _ => ?_
    rw [chi_single, mul_assoc]
  rw [e, ← hp]
  have l (j : Fin n) : ∑ s : Bool, Real.exp (t * c j * if s then -1 else 1) = 2 * Real.cosh (t * c j) := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_neg, mul_one]
    ring
  simp_rw [l]
  have hb : ∏ j : Fin n, 2 * Real.cosh (t * c j) ≤ ∏ j : Fin n, 2 * Real.exp ((t * c j) ^ 2 / 2) :=
    prod_le_prod₀ (fun j _ => by positivity) fun j _ =>
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) (by norm_num)
  refine hb.trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, mul_sum, sum_div]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  ring

/-- **The level-one inequality** `W₁(h) ≤ 2a² log(8/a)` for `h = 8·1_H` with mean `a > 0`
(Jensen for the exponential of the linear form along the coefficients). -/
theorem first_level_log (H : Finset (Vertex n)) (ha : 0 < ex (ind 8 H)) :
    ∑ j, ft (ind 8 H) {j} ^ 2 ≤ 2 * ex (ind 8 H) ^ 2 * Real.log (8 / ex (ind 8 H)) := by
  obtain ⟨a, hadef⟩ : ∃ a, a = ex (ind 8 H) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : Fin n → ℝ, c = fun j => ft (ind 8 H) {j} := ⟨_, rfl⟩
  have hWc : ∑ j, ft (ind 8 H) {j} ^ 2 = ∑ j, c j ^ 2 := by rw [hcdef]
  rw [← hadef] at ha ⊢
  rw [hWc]
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ j, c j ^ 2 := ⟨_, rfl⟩
  rw [← hW]
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2^n := ⟨_, rfl⟩
  have p : 0 < N := hN ▸ two_pow_pos'
  have haH : a = 8 * H.card / N := by rw [hadef, ex_ind, hN]
  have hH0 : (0:ℝ) < H.card := by
    rw [haH] at ha
    have := (div_pos_iff_of_pos_right p).mp ha
    linarith
  -- the linear form summed over `H`
  have hlin : ∑ x ∈ H, lin c x = N / 8 * W := by
    unfold lin
    rw [sum_comm, hW, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, hcdef]
    simp only
    rw [ft_ind, ← hN]
    field_simp
  -- Jensen through `y + 1 ≤ exp y`
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / a := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x ∈ H, Real.exp (t * lin c x) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Real.log (S / H.card) := ⟨_, rfl⟩
  have hS0 : 0 < S := hS ▸
    sum_pos (fun x _ => Real.exp_pos _) (card_pos.mp (by exact_mod_cast hH0))
  have hem : Real.exp m = S / H.card := hm ▸ Real.exp_log (div_pos hS0 hH0)
  have jen : t * ∑ x ∈ H, lin c x ≤ m * H.card := by
    have h1 : ∑ x ∈ H, (t * lin c x - m + 1) ≤ ∑ x ∈ H, Real.exp (t * lin c x - m) :=
      sum_le_sum fun x _ => Real.add_one_le_exp _
    have h2 : ∑ x ∈ H, Real.exp (t * lin c x - m) = H.card := by
      simp_rw [Real.exp_sub, ← sum_div, ← hS, hem]
      field_simp
    rw [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one] at h1
    linarith
  -- the exponential moment
  have hall : S ≤ N * Real.exp (t^2 * W / 2) := by
    rw [hS]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ H) fun x _ _ => (Real.exp_pos _).le).trans ?_
    have := sum_exp_lin_le c t
    rw [← hW, ← hN] at this
    exact this
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (8 / a) := ⟨_, rfl⟩
  rw [← hℓ]
  have hmle : m ≤ ℓ + t^2 * W / 2 := by
    rw [hm, hℓ]
    have : S / H.card ≤ 8 / a * Real.exp (t^2 * W / 2) := by
      rw [div_le_iff₀ hH0, haH]
      field_simp
      linarith
    refine (Real.log_le_log (div_pos hS0 hH0) this).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  rw [hlin] at jen
  have hcard : (H.card : ℝ) = a * N / 8 := by rw [haH]; field_simp
  rw [hcard] at jen
  have k : t * (N / 8 * W) ≤ (ℓ + t ^ 2 * W / 2) * (a * N / 8) :=
    jen.trans (mul_le_mul_of_nonneg_right hmle (by positivity))
  have k2 := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 16 * a)
  have l1 : 16 * a * (t * (N / 8 * W)) = 2 * N * W := by
    rw [ht]; field_simp; ring
  have l2 : 16 * a * ((ℓ + t ^ 2 * W / 2) * (a * N / 8)) = 2 * ℓ * a^2 * N + N * W := by
    rw [ht]; field_simp; ring
  rw [l1, l2] at k2
  have : N * W ≤ N * (2 * a^2 * ℓ) := by linarith
  exact le_of_mul_le_mul_left this p

end LC

open LC in
/-- **The case `b ≥ 3/4`**: for `3/4 ≤ b < 1`, `a = (1-b)/2`,
`W₁ + W₂ ≤ 10 - (4a - (43/6 + 4 log(8/a))a²) + τ/4`. -/
theorem split_large {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (i : Fin n) (b0 : 3/4 ≤ coe F {i}) (b1 : coe F {i} < 1) :
    lev F 1 + lev F 2 ≤ 10 - (4 * ((1 - coe F {i})/2) -
      (43/6 + 4 * Real.log (8 / ((1 - coe F {i})/2))) * ((1 - coe F {i})/2)^2) + tau F / 4 := by
  have hG := sec_downClosed F i hd false
  have hH := sec_downClosed F i hd true
  have hHG := sec_true_sub F i hd
  have mg := mean_g F hF i
  have mh := mean_h F hF i
  have tg0 : 0 ≤ ex (fun x => ind 8 (sec F i false) x * ind 8 (sec F i false) (anti x)) :=
    ex_nonneg fun x => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  have th1 : ex (fun x => ind 8 (sec F i true) x * ind 8 (sec F i true) (anti x)) ≤
      ex (fun x => ind 8 (sec F i false) x * ind 8 (sec F i false) (anti x)) :=
    ex_mono fun x => mul_le_mul (ind_mono hHG x) (ind_mono hHG _) (ind_nonneg _ _) (ind_nonneg _ _)
  have tg2 := tau_harris _ hG
  have th2 := tau_harris _ hH
  rw [mg] at tg2
  rw [mh] at th2
  have Ag := section_sqrt3_bound _ hG (by rw [mg]; linarith)
  rw [mg] at Ag
  have Bh := first_level_log (sec F i true) (by rw [mh]; linarith)
  rw [mh] at Bh
  have I2 := ident_two F hF hd i
  set b := coe F {i}
  set ℓ := Real.log (8 / ((1 - b)/2))
  set tg := ex (fun x => ind 8 (sec F i false) x * ind 8 (sec F i false) (anti x))
  set th := ex (fun x => ind 8 (sec F i true) x * ind 8 (sec F i true) (anti x))
  have tg1 : tg ≤ 1 := by nlinarith
  have key : tg * (-1/2 + (1 - b)/3 + tg/24) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos tg0 (by linarith)
  nlinarith

/-! ## The entries of `g4tab` with right end at most `976` (and the entry `(976, 977)`)

`L(a) = 4a - (43/6 + 4 log(8/a))a²` is bounded below on each entry `[a₁, a₂]` (with `a = (1-b)/2`)
by a cubic: `log(8/a)` lies below its chord (`log x ≤ x - 1`), the endpoint logarithms are bounded
above by `log 2 < 0.6931471808` and twelve terms of the series of `-log(1-x)`, and the cubic is
concave on the entry. The rational checks run in the kernel (`decide +kernel`). -/

namespace LC

/-- Partial sums of `-log(1-x)`. -/
def ser (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => ser x k + x^(k+1) / (k+1)

theorem ser_eq (x : ℚ) (N : ℕ) : ser x N = ∑ i ∈ range N, x^(i+1) / (i+1) := by
  induction N with
  | zero => simp [ser]
  | succ k ih => rw [ser, ih, sum_range_succ]

/-- Exponent of the power of two below `p/q`. -/
def logK (p q : ℕ) : ℕ := Nat.log2 (p / q)
/-- `p/q = 2^k/(1-x)`. -/
def logX (p q : ℕ) : ℚ := 1 - (q * 2^(logK p q) : ℚ) / p
/-- An upper bound for `log (p/q)`. -/
def logUB (p q N : ℕ) : ℚ :=
  logK p q * (6931471808/10^10) + ser (logX p q) N + logX p q ^ (N+1) / (1 - logX p q)

theorem log_le_logUB (p q N : ℕ) (hp : 0 < p) (hq : 0 < q) (hx0 : 0 ≤ logX p q)
    (hx1 : logX p q < 1) : Real.log ((p:ℝ) / q) ≤ (logUB p q N : ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((logX p q : ℚ) : ℝ) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact_mod_cast hx0
  have x1 : x < 1 := by rw [hx]; exact_mod_cast hx1
  have hxr : x = 1 - (q * 2^(logK p q) : ℝ) / p := by rw [hx, logX]; push_cast; ring
  have e : (p:ℝ) / q = 2^(logK p q) / (1 - x) := by
    rw [hxr]; field_simp; ring
  have hU : ((logUB p q N : ℚ) : ℝ) = (logK p q : ℝ) * (6931471808/10^10) +
      ∑ i ∈ range N, x^(i+1) / (i+1) + x^(N+1) / (1 - x) := by
    rw [logUB, ser_eq, hx]; push_cast; ring
  rw [hU, e, Real.log_div (by positivity) (by linarith), Real.log_pow]
  have hs := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_nonneg x0]; exact x1) N
  rw [abs_of_nonneg x0] at hs
  have h2 := Real.log_two_lt_d9
  have hk : (logK p q : ℝ) * Real.log 2 ≤ (logK p q : ℝ) * (6931471808/10^10) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    norm_num at h2 ⊢; linarith
  have := neg_abs_le (∑ i ∈ range N, x ^ (i + 1) / (↑i + 1) + Real.log (1 - x))
  linarith

/-- `log(8/a)` lies below its chord, by `log x ≤ x - 1`. -/
theorem log_chord (a1 a2 a : ℝ) (h1 : 0 < a1) (ha1 : a1 ≤ a) (ha2 : a ≤ a2) :
    Real.log (8/a) * (a2 - a1) ≤ Real.log (8/a1) * (a2 - a) + Real.log (8/a2) * (a - a1) := by
  have ha : 0 < a := lt_of_lt_of_le h1 ha1
  have h2 : 0 < a2 := lt_of_lt_of_le ha ha2
  rw [Real.log_div (by norm_num) ha.ne', Real.log_div (by norm_num) h1.ne',
    Real.log_div (by norm_num) h2.ne']
  have l1 := Real.log_le_sub_one_of_pos (div_pos h1 ha)
  have l2 := Real.log_le_sub_one_of_pos (div_pos h2 ha)
  rw [Real.log_div h1.ne' ha.ne'] at l1
  rw [Real.log_div h2.ne' ha.ne'] at l2
  have m1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ a2 - a by linarith)
  have m2 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ a - a1 by linarith)
  have e : (a2 - a) * (a1 / a - 1) + (a - a1) * (a2 / a - 1) = 0 := by field_simp; ring
  nlinarith

/-- A concave cubic below `L` on `[a₁, a₂]` is at least `g` when its endpoint values are. -/
theorem cubic_lower (a1 a2 l1 l2 s g a lg : ℝ) (h12 : a1 < a2) (hs : s * (a2 - a1) = l2 - l1)
    (ha1 : a1 ≤ a) (ha2 : a ≤ a2) (hlg : lg * (a2 - a1) ≤ l1 * (a2 - a) + l2 * (a - a1))
    (hP1 : g ≤ (-4*s) * a1^3 + (-43/6 - 4*l1 + 4*s*a1) * a1^2 + 4*a1)
    (hP2 : g ≤ (-4*s) * a2^3 + (-43/6 - 4*l1 + 4*s*a1) * a2^2 + 4*a2)
    (hC1 : (-43/6 - 4*l1 + 4*s*a1) + (-4*s) * (2*a1 + a2) ≤ 0)
    (hC2 : (-43/6 - 4*l1 + 4*s*a1) + (-4*s) * (a1 + 2*a2) ≤ 0) :
    g ≤ 4*a - (43/6 + 4*lg) * a^2 := by
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = -4*s := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = -43/6 - 4*l1 + 4*s*a1 := ⟨_, rfl⟩
  rw [← hc3, ← hc2] at hP1 hP2 hC1 hC2
  have hD : 0 < a2 - a1 := by linarith
  have hu : 0 ≤ a - a1 := by linarith
  have hv : 0 ≤ a2 - a := by linarith
  -- the cubic is below the target
  have k1 : (4*a - (43/6 + 4*lg) * a^2 - (c3 * a^3 + c2 * a^2 + 4*a)) * (a2 - a1) =
      4 * a^2 * (l1 * (a2 - a) + l2 * (a - a1) - lg * (a2 - a1)) := by
    rw [hc3, hc2]; linear_combination (4 * a^2 * (a - a1)) * hs
  have k1' : 0 ≤ (4*a - (43/6 + 4*lg) * a^2 - (c3 * a^3 + c2 * a^2 + 4*a)) * (a2 - a1) := by
    rw [k1]; exact mul_nonneg (by positivity) (by linarith)
  -- concavity of the cubic on the interval
  have k2 : (c3 * a^3 + c2 * a^2 + 4*a) * (a2 - a1) - (a2 - a) * (c3 * a1^3 + c2 * a1^2 + 4*a1) -
      (a - a1) * (c3 * a2^3 + c2 * a2^2 + 4*a2) = -((a - a1) * (a2 - a)) *
      ((a2 - a) * (c2 + c3 * (2*a1 + a2)) + (a - a1) * (c2 + c3 * (a1 + 2*a2))) := by ring
  have k3 : (a - a1) * (a2 - a) * ((a2 - a) * (c2 + c3 * (2*a1 + a2)) +
      (a - a1) * (c2 + c3 * (a1 + 2*a2))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hv)
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hv hC1, mul_nonpos_of_nonneg_of_nonpos hu hC2])
  have k4 := mul_le_mul_of_nonneg_left hP1 hv
  have k5 := mul_le_mul_of_nonneg_left hP2 hu
  have : g * (a2 - a1) ≤ (4*a - (43/6 + 4*lg) * a^2) * (a2 - a1) := by nlinarith
  exact le_of_mul_le_mul_right this hD

/-- Slope of the chord. -/
def cS (a1 a2 l1 l2 : ℚ) : ℚ := (l2 - l1) / (a2 - a1)

/-- The rational checks of one entry: endpoint values and concavity of the cubic. -/
def cubicOK (a1 a2 l1 l2 g : ℚ) : Bool :=
  decide (a1 < a2) && decide (0 < a1) &&
  decide (g ≤ (-4 * cS a1 a2 l1 l2) * a1^3 + (-43/6 - 4*l1 + 4 * cS a1 a2 l1 l2 * a1) * a1^2 + 4*a1) &&
  decide (g ≤ (-4 * cS a1 a2 l1 l2) * a2^3 + (-43/6 - 4*l1 + 4 * cS a1 a2 l1 l2 * a1) * a2^2 + 4*a2) &&
  decide ((-43/6 - 4*l1 + 4 * cS a1 a2 l1 l2 * a1) + (-4 * cS a1 a2 l1 l2) * (2*a1 + a2) ≤ 0) &&
  decide ((-43/6 - 4*l1 + 4 * cS a1 a2 l1 l2 * a1) + (-4 * cS a1 a2 l1 l2) * (a1 + 2*a2) ≤ 0)

/-- `a = (1 - m/1000)/2`. -/
def gA (m : ℕ) : ℚ := (1000 - (m:ℚ)) / 2000
/-- Upper bound for `log(8/a) = log(16000/(1000-m))`. -/
def gL (m : ℕ) : ℚ := logUB 16000 (1000 - m) 12

/-- The checks for one entry `(l, r, G)` with `750 ≤ l` and `r ≤ 977`. -/
def entryOK (e : ℕ × ℕ × ℕ) : Bool :=
  decide (750 ≤ e.1) && decide (e.2.1 ≤ 977) &&
  decide (0 ≤ logX 16000 (1000 - e.2.1)) && decide (logX 16000 (1000 - e.2.1) < 1) &&
  decide (0 ≤ logX 16000 (1000 - e.1)) && decide (logX 16000 (1000 - e.1) < 1) &&
  cubicOK (gA e.2.1) (gA e.1) (gL e.2.1) (gL e.1) ((e.2.2 : ℚ) / 1000)

theorem g4_check : g4tab.all (fun e => !decide (e.2.1 ≤ 977) || entryOK e) = true := by
  decide +kernel

theorem gL_bound (m : ℕ) (hm : m ≤ 977) (hx0 : 0 ≤ logX 16000 (1000 - m))
    (hx1 : logX 16000 (1000 - m) < 1) : Real.log (8 / ((gA m : ℚ) : ℝ)) ≤ ((gL m : ℚ) : ℝ) := by
  have h := log_le_logUB 16000 (1000 - m) 12 (by norm_num) (by omega) hx0 hx1
  have e : (8:ℝ) / ((gA m : ℚ) : ℝ) = ((16000:ℕ):ℝ) / ((1000 - m : ℕ) : ℝ) := by
    have hm' : (m:ℝ) ≤ 977 := by exact_mod_cast hm
    rw [gA, Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  rw [e]; exact h

end LC

open LC in
/-- The entries of `g4tab` with right end at most `977`, in the form of the `h4`
hypothesis of `alt_split`. The right end `977` adds the single entry `(976, 977, 41)`. -/
theorem split_h4_le977 {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (i : Fin n) : ∀ e ∈ g4tab, e.2.1 ≤ 977 →
      (e.1 : ℝ)/1000 ≤ coe F {i} → coe F {i} ≤ (e.2.1 : ℝ)/1000 →
      lev F 1 + lev F 2 ≤ 10 - (e.2.2 : ℝ)/1000 + tau F/4 := by
  rintro ⟨l, r, G⟩ he hr hl hu
  dsimp only at hr hl hu ⊢
  have hok := List.all_eq_true.mp g4_check _ he
  simp only [hr, decide_true, Bool.not_true, Bool.false_or] at hok
  unfold entryOK cubicOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h750, -⟩, xr0⟩, xr1⟩, xl0⟩, xl1⟩, ⟨⟨⟨⟨⟨c12, c0⟩, cP1⟩, cP2⟩, cC1⟩, cC2⟩⟩ := hok
  have h750' : (750:ℝ) ≤ l := by exact_mod_cast h750
  have hr' : (r:ℝ) ≤ 977 := by exact_mod_cast hr
  have S := split_large F hF hd i (by linarith) (by linarith)
  suffices hL : (G:ℝ)/1000 ≤ 4 * ((1 - coe F {i})/2) -
      (43/6 + 4 * Real.log (8 / ((1 - coe F {i})/2))) * ((1 - coe F {i})/2)^2 by linarith
  have hlr : l ≤ r := by
    have : (l:ℝ) ≤ r := by linarith
    exact_mod_cast this
  have lr := gL_bound r hr xr0 xr1
  have ll := gL_bound l (by omega) xl0 xl1
  have ga1 : ((gA r : ℚ) : ℝ) = (1000 - r) / 2000 := by rw [gA]; push_cast; ring
  have ga2 : ((gA l : ℚ) : ℝ) = (1000 - l) / 2000 := by rw [gA]; push_cast; ring
  have hA1 : ((gA r : ℚ) : ℝ) ≤ (1 - coe F {i})/2 := by rw [ga1]; linarith
  have hA2 : (1 - coe F {i})/2 ≤ ((gA l : ℚ) : ℝ) := by rw [ga2]; linarith
  have c12' : ((gA r : ℚ) : ℝ) < ((gA l : ℚ) : ℝ) := by exact_mod_cast c12
  have c0' : (0:ℝ) < ((gA r : ℚ) : ℝ) := by exact_mod_cast c0
  have hch := log_chord _ _ _ c0' hA1 hA2
  have hlg : Real.log (8 / ((1 - coe F {i})/2)) * (((gA l : ℚ) : ℝ) - ((gA r : ℚ) : ℝ)) ≤
      ((gL r : ℚ) : ℝ) * (((gA l : ℚ) : ℝ) - (1 - coe F {i})/2) +
      ((gL l : ℚ) : ℝ) * ((1 - coe F {i})/2 - ((gA r : ℚ) : ℝ)) := by
    have m1 := mul_le_mul_of_nonneg_right lr (show 0 ≤ ((gA l : ℚ) : ℝ) - (1 - coe F {i})/2 by linarith)
    have m2 := mul_le_mul_of_nonneg_right ll (show 0 ≤ (1 - coe F {i})/2 - ((gA r : ℚ) : ℝ) by linarith)
    linarith
  have hs : ((cS (gA r) (gA l) (gL r) (gL l) : ℚ) : ℝ) * (((gA l : ℚ) : ℝ) - ((gA r : ℚ) : ℝ)) =
      ((gL l : ℚ) : ℝ) - ((gL r : ℚ) : ℝ) := by
    rw [cS]; push_cast; field_simp [sub_ne_zero.mpr c12'.ne']
  have cP1' := (Rat.cast_le (K := ℝ)).mpr cP1
  have cP2' := (Rat.cast_le (K := ℝ)).mpr cP2
  have cC1' := (Rat.cast_le (K := ℝ)).mpr cC1
  have cC2' := (Rat.cast_le (K := ℝ)).mpr cC2
  push_cast at cP1' cP2' cC1' cC2'
  exact cubic_lower _ _ _ _ _ _ _ _ c12' hs hA1 hA2 hlg cP1' cP2' cC1' cC2'

/-- The restriction of `split_h4_le977` to right end at most `976`. -/
theorem split_h4_le976 {n : ℕ} (F : Finset (Vertex n)) (hF : (2:ℝ)^n = 16 * F.card)
    (hd : DownClosed F) (i : Fin n) : ∀ e ∈ g4tab, e.2.1 ≤ 976 →
      (e.1 : ℝ)/1000 ≤ coe F {i} → coe F {i} ≤ (e.2.1 : ℝ)/1000 →
      lev F 1 + lev F 2 ≤ 10 - (e.2.2 : ℝ)/1000 + tau F/4 :=
  fun e he hr => split_h4_le977 F hF hd i e he (by omega)


end FangHuang
