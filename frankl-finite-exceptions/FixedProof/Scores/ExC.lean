module

public import FixedProof.Scores.ExB
public import FixedProof.Scores.Trans

@[expose] public section

/-! # Squares of the steps of `H(X_j)` almost increase down the chain -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {κ e B : ℤ}

/-- the position `z` -/
def ps {N : ℕ} (z : ℤ) (h : 0 ≤ z ∧ z < N) : Fin N := ⟨z.toNat, by omega⟩
theorem ps_val {N : ℕ} {z : ℤ} (h : 0 ≤ z ∧ z < N) : ((ps z h : Fin N) : ℤ) = z := by simp only [ps]; omega

/-- a permutation of the positions that moves nothing in the clip, and sets `A`, `A'` of further fixed positions, below and above it -/
structure Fre (U V : Finset α) (κ e B : ℤ) (g : Equiv.Perm (Fin U.card)) (g' : Equiv.Perm (Fin V.card)) (A : Finset (Fin U.card)) (A' : Finset (Fin V.card)) : Prop where
  B0 : 0 ≤ B
  k0 : B + 2 ≤ κ
  k1 : κ + B ≤ U.card
  e0 : B + 1 ≤ e
  e1 : e + B + 2 ≤ V.card
  cI : ∀ i : Fin U.card, κ - B - 1 ≤ i → (i : ℤ) < κ + B → g i = i
  cO : ∀ i : Fin V.card, e - B ≤ i → (i : ℤ) < e + B + 1 → g' i = i
  hA : ∀ i ∈ A, (i : ℤ) < κ - B - 1 ∧ g i = i
  hA' : ∀ i ∈ A', e + B + 1 ≤ (i : ℤ) ∧ g' i = i
  nA : A.Nonempty
  nA' : A'.Nonempty

variable {g : Equiv.Perm (Fin U.card)} {g' : Equiv.Perm (Fin V.card)} {A : Finset (Fin U.card)} {A' : Finset (Fin V.card)}

theorem mem_pI {j : ℤ} {i : Fin U.card} : i ∈ pI U κ j ↔ (i : ℤ) < κ + j := by unfold pI; rw [mem_iv]; exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩
theorem mem_pO {j : ℤ} {i : Fin V.card} : i ∈ pO V e j ↔ (i : ℤ) < e - j := by unfold pO; rw [mem_iv]; exact ⟨fun h => h.2, fun h => ⟨by positivity, h⟩⟩

theorem mem_img {ι : Type*} [DecidableEq ι] {S : Finset ι} {g : Equiv.Perm ι} {i : ι} (h : g i = i) : i ∈ S.image g ↔ i ∈ S := by
  constructor
  · intro hi
    obtain ⟨y, hy, e⟩ := mem_image.1 hi
    rwa [← g.injective (e.trans h.symm)]
  · exact fun hi => mem_image.2 ⟨i, hi, h⟩

/-- `ω` sees only rows of the chain and of the moved chain at ranks `≥ j` -/
def Sees (κ e j : ℤ) (g : Equiv.Perm (Fin U.card)) (g' : Equiv.Perm (Fin V.card)) (ω : Od U → Od V → ℝ) : Prop :=
  ∀ (s : Equiv.Perm (Fin U.card)) (s' : Equiv.Perm (Fin V.card)),
    (∀ l, j ≤ l → (pI U κ l).image s = pI U κ l ∧ ((pI U κ l).image g).image s = (pI U κ l).image g ∧
      (pO V e l).image s' = pO V e l ∧ ((pO V e l).image g').image s' = (pO V e l).image g') → ∀ w w', ω (s.trans w) (s'.trans w') = ω w w'

theorem Sees.mul {j : ℤ} {ω χ : Od U → Od V → ℝ} (h : Sees κ e j g g' ω) (h' : Sees κ e j g g' χ) : Sees κ e j g g' fun w w' => ω w w' * χ w w' :=
  fun s s' q w w' => by
    show ω _ _ * χ _ _ = ω _ _ * χ _ _
    rw [h s s' q, h' s s' q]

theorem Sees.mono {i j : ℤ} (hij : i ≤ j) {ω : Od U → Od V → ℝ} (h : Sees κ e j g g' ω) : Sees κ e i g g' ω := fun s s' q => h s s' fun l hl => q l (hij.trans hl)

theorem sees_row {j l : ℤ} (hl : j ≤ l) (H : Finset α → Finset α → ℝ) : Sees (U := U) (V := V) κ e j g g' (atR κ e l H) := fun s s' q w w' => by
  unfold atR; rw [im_act, im_act, (q l hl).1, (q l hl).2.2.1]

theorem sees_row' {j l : ℤ} (hl : j ≤ l) (H : Finset α → Finset α → ℝ) :
    Sees (U := U) (V := V) κ e j g g' fun w w' => atR κ e l H (g.trans w) (g'.trans w') := fun s s' q w w' => by
  simp only [atR, im_act]; rw [ (q l hl).2.1, (q l hl).2.2.2]

/-- exchanges of two fixed positions on one side of the rank `j` are not seen -/
theorem swaps_unseen {j : ℤ} {a x : Fin U.card} {b y : Fin V.card} (ha : (a : ℤ) < κ + j) (hx : (x : ℤ) < κ + j) (hb : e - j ≤ (b : ℤ)) (hy : e - j ≤ (y : ℤ))
    (ga : g a = a) (gx : g x = x) (gb : g' b = b) (gy : g' y = y) : ∀ l, j ≤ l → (pI U κ l).image (Equiv.swap a x) = pI U κ l ∧
      ((pI U κ l).image g).image (Equiv.swap a x) = (pI U κ l).image g ∧ (pO V e l).image (Equiv.swap b y) = pO V e l ∧
      ((pO V e l).image g').image (Equiv.swap b y) = (pO V e l).image g' := by
  intro l hl
  refine ⟨swap_image ?_, swap_image ?_, swap_image ?_, swap_image ?_⟩
  · rw [mem_pI, mem_pI]; constructor <;> intro <;> linarith
  · rw [mem_img ga, mem_img gx, mem_pI, mem_pI]; constructor <;> intro <;> linarith
  · rw [mem_pO, mem_pO]; constructor <;> intro <;> linarith
  · rw [mem_img gb, mem_img gy, mem_pO, mem_pO]; constructor <;> intro <;> linarith

theorem Sees.swap {j : ℤ} {ω : Od U → Od V → ℝ} (h : Sees κ e j g g' ω) {a x : Fin U.card} {b y : Fin V.card} (ha : (a : ℤ) < κ + j) (hx : (x : ℤ) < κ + j)
    (hb : e - j ≤ (b : ℤ)) (hy : e - j ≤ (y : ℤ)) (ga : g a = a) (gx : g x = x) (gb : g' b = b) (gy : g' y = y) (w : Od U) (w' : Od V) :
    ω ((Equiv.swap a x).trans w) ((Equiv.swap b y).trans w') = ω w w' := h _ _ (swaps_unseen ha hx hb hy ga gx gb gy) w w'

variable {H : Finset α → Finset α → ℝ} {A₄ a s : ℝ}

/-- the step from `X_j` to `X_{j-1}` in positions -/
theorem step_pos (f : Fre U V κ e B g g' A A') {j : ℤ} (h1 : -B ≤ j) (h2 : j ≤ B) : ∃ (x : Fin U.card) (y : Fin V.card), (x : ℤ) = κ + j - 1 ∧ (y : ℤ) = e - j ∧ g x = x ∧ g' y = y ∧
    x ∈ pI U κ j ∧ y ∉ pO V e j ∧ (pI U κ j).erase x = pI U κ (j - 1) ∧ insert y (pO V e j) = pO V e (j - 1) := by
  have := f.k0; have := f.k1; have := f.e0; have := f.e1; have := f.B0
  have x0 : 0 ≤ κ + j - 1 ∧ κ + j - 1 < U.card := by constructor <;> linarith
  have y0 : 0 ≤ e - j ∧ e - j < V.card := by constructor <;> linarith
  refine ⟨ps _ x0, ps _ y0, ps_val x0, ps_val y0, f.cI _ (by rw [ps_val]; linarith) (by rw [ps_val]; linarith), f.cO _ (by rw [ps_val]; linarith) (by rw [ps_val]; linarith),
    by rw [mem_pI, ps_val]; linarith, by rw [mem_pO, ps_val]; linarith, ?_, ?_⟩
  · ext i
    rw [mem_erase, mem_pI, mem_pI, Ne, Fin.ext_iff]
    have := ps_val x0
    constructor
    · rintro ⟨h3, h4⟩; omega
    · intro h3; constructor <;> omega
  · ext i
    rw [mem_insert, mem_pO, mem_pO, Fin.ext_iff]
    have := ps_val y0
    constructor
    · rintro (h3 | h3) <;> omega
    · intro h3; omega

/-- the drift at the rank `j`, for the exchange of any inside label of `X_j` that is fixed by `g`, against a function that sees the chains at ranks `≥ j` -/
theorem Ste.free (h : Ste U V κ e B H A₄ a s) (f : Fre U V κ e B g g' A A') {j : ℤ} (h1 : -B < j) (h2 : j ≤ B) {x : Fin U.card} {y : Fin V.card}
    (hx : x ∈ pI U κ j) (hy : y ∉ pO V e j) {φ : Od U → Od V → ℝ} (f1 : ∀ z ∈ A, ∀ w w', φ ((Equiv.swap x z).trans w) w' = φ w w')
    (f2 : ∀ z ∈ A', ∀ w w', φ w ((Equiv.swap y z).trans w') = φ w w') :
    |E2 U V fun w w' => φ w w' * dE H (pI U κ j) (pO V e j) x y w w'| ≤ n2 U V φ * √(4 * a ^ 2 + 5 * (1 / A.card + 1 / A'.card) * s) := by
  obtain ⟨x₀, y₀, -, -, -, -, hx₀, hy₀, e1, e2⟩ := step_pos f h1.le h2
  have hj : |j| ≤ B ∧ |j - 1| ≤ B := ⟨abs_le.2 ⟨by linarith, h2⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have e3 : ∀ w w', dE H (pI U κ j) (pO V e j) x₀ y₀ w w' = atR κ e j H w w' - atR κ e (j - 1) H w w' := fun w w' => by unfold dE atR; rw [e1, e2]
  have := f.k0; have := f.k1; have := f.e0; have := f.e1; have := f.B0
  refine drift_free hx hy h.a0 h.s0 ?_ (fun ψ => ?_) ?_ ?_ (fun i hi => ?_) (fun i hi => ?_) f.nA f.nA' f1 f2
  · have := dE_one (H := H) hx hx₀ hy hy₀ (fun _ _ => 1) fun z => z ^ 2
    simp only [one_mul] at this
    rw [this]; simp only [e3]; exact h.sq j hj
  · rw [dE_one (H := H) hx hx₀ hy hy₀ ψ fun z => z]
    simp only [e3]; exact h.drift j hj ψ
  · have := card_iv (N := U.card) le_rfl (by linarith : 0 ≤ κ + j) (by linarith)
    unfold pI; omega
  · have := card_iv (N := V.card) le_rfl (by linarith : 0 ≤ e - j) (by linarith)
    rw [card_compl, Fintype.card_fin]; unfold pO; omega
  · rw [mem_pI]; linarith [(f.hA i hi).1]
  · rw [mem_pO]; linarith [(f.hA' i hi).1]

end Last
