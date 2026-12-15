module

public import Fusible.ExceptionalRoofCharacterization
public import Fusible.CellSync
public import Fusible.AnchorProof
public import Fusible.R2w

@[expose] public section

/-! # Cell and block prices

* Part A. Cells. Under IH, the price of a cell 𝒞(y,i)=Sy+1-b_K is one
  more than the point y+1-b_K, and the gate price at 1 is 2K+3.
* Part B. block price (16): the bases S^T B_{iJ} in [L_i,L_{i+1}),
  their heights i+J+4+T, the gate recurrence H_i(z)=(z-2)^2+H_{i-1}(2z),
  H_0(z)=(z+1)^2+1, and the exact price H_i(P₁)+J(P₁-J-4)+T. Also the
  price (K+2)^2+1 at 3/2 and the index increment.
* Part C. (14): a finite F whose right grid neighbour is infinite descends
  in p strict steps to the seed 2-b_j, j≥3, with t=h(F)=p+2j+2=N+j+2 and
  h(F-ε)=t-2.
* Part D. (17): with (13) and failure, h(r-ε)=t-2, h(r)=t-1, r has exact
  rank j+1 and a nonsingleton terminal deficit of weight b₀≥2 with first
  position j+b₀-1 and depth at least j+2b₀-2, so q≤p-2.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos bit_succ bit_le bit_lt Digits Ordered Point value Word)
noncomputable section

/-! ## Part A. Cells -/

theorem edge_eq_succ (v : ℚ) (n : ℕ) :
    Theorem6.edge v n = Theorem6.S v + 1 - bit (hmax v + 1 + n) := by
  rw [Theorem6.edge_eq]
  unfold Theorem6.Z Theorem6.S gapOf
  ring

/-- The cell 𝒞(y,i) is `cellR y i`, at precision K=h(y)+1+i. -/
theorem cellR_eq (y : ℚ) (n : ℕ) : cellR y n = Theorem6.S y + 1 - bit (hmax y + 1 + n) := by
  rw [← edge_eq_succ]
  unfold cellR Theorem6.edge Theorem6.S
  ring

/-- One priced step: under IH the cell at precision K over an occupied base
y ≥ 1 costs one more than the point y+1-b_K, which is occupied. -/
theorem cell_step {P y : ℚ} {K : ℕ} (ih : IH P) (fy : IsFusible y) (y1 : 1 ≤ y)
    (hK : hmax y + 1 ≤ K) (lt : Theorem6.S y + 1 - bit K < P) :
    IsFusible (y + 1 - bit K) ∧
      hmax (Theorem6.S y + 1 - bit K) = hmax (y + 1 - bit K) + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = hmax y + 1 + n := ⟨K - (hmax y + 1), by omega⟩
  have ce := edge_eq_succ y n
  have fe : IsFusible (Theorem6.edge y n) := (Theorem6.edge_limit fy (by linarith) n).1
  have iv := Theorem6.iv_of_edges fy (le_refl _) (Theorem6.edge_strict y (Nat.lt_succ_self n))
  have gd := ih _ fe (by rw [ce]; exact lt) _ _ _ iv
  have pe : partner y (Theorem6.S y) (Theorem6.edge y n) n = y + 1 - bit (hmax y + 1 + n) := by
    rw [Theorem6.partner_eq, Theorem6.edge_eq]
    unfold Theorem6.Z gapOf
    ring
  rw [pe, ce] at gd
  exact gd

private theorem S_gt (y : ℚ) : y < Theorem6.S y := by
  unfold Theorem6.S; linarith [gapOf_pos y]

private theorem S_fus {y : ℚ} (fy : IsFusible y) : IsFusible (Theorem6.S y) := (succ_eq fy).1

private theorem S_hmax {y : ℚ} (fy : IsFusible y) : hmax (Theorem6.S y) = hmax y + 1 :=
  hmax_succ fy

/-- Successor iterates: occupancy, height and closed form. -/
theorem succ_iter {x : ℚ} (fx : IsFusible x) (T : ℕ) :
    IsFusible (Theorem6.S^[T] x) ∧ hmax (Theorem6.S^[T] x) = hmax x + T ∧
      Theorem6.S^[T] x = x + bit (hmax x) - bit (hmax x + T) := by
  induction T with
  | zero => exact ⟨fx, by simp, by simp⟩
  | succ T ih =>
    obtain ⟨f, h, e⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨S_fus f, by have := S_hmax f; omega, ?_⟩
    have b2 : bit (hmax x + T) = 2 * bit (hmax x + T + 1) := by
      rw [bit_succ]; ring
    have g : gapOf (Theorem6.S^[T] x) = bit (hmax x + T + 1) := by
      unfold gapOf; rw [h]
    show Theorem6.S^[T] x + gapOf (Theorem6.S^[T] x) = _
    rw [g, e, show hmax x + (T + 1) = hmax x + T + 1 by omega]
    linarith

private theorem le_iter {x : ℚ} (fx : IsFusible x) (T : ℕ) : x ≤ Theorem6.S^[T] x := by
  rw [(succ_iter fx T).2.2]
  linarith [bit_le (show hmax x ≤ hmax x + T by omega)]

private theorem S_le_S_iter {x : ℚ} (fx : IsFusible x) (T : ℕ) :
    Theorem6.S x ≤ Theorem6.S (Theorem6.S^[T] x) := by
  have e1 := (succ_iter fx (T + 1)).2.2
  have e0 := (succ_iter fx 1).2.2
  rw [Function.iterate_succ_apply'] at e1
  simp only [Function.iterate_one] at e0
  rw [e1, e0]
  linarith [bit_le (show hmax x + 1 ≤ hmax x + (T + 1) by omega)]

/-- A successor run costs one per successor at fixed precision. -/
theorem run_price {P x : ℚ} {K : ℕ} (ih : IH P) (fx : IsFusible x) (x1 : 1 ≤ x) :
    ∀ T, hmax x + T + 1 ≤ K → Theorem6.S (Theorem6.S^[T] x) + 1 - bit K < P →
      hmax (Theorem6.S (Theorem6.S^[T] x) + 1 - bit K) =
        T + hmax (Theorem6.S x + 1 - bit K) := by
  intro T
  induction T with
  | zero => intro _ _; simp
  | succ T rec =>
    intro hK lt
    obtain ⟨fT, hT, _⟩ := succ_iter fx (T + 1)
    have y1 : 1 ≤ Theorem6.S^[T+1] x := x1.trans (le_iter fx _)
    obtain ⟨_, step⟩ := cell_step ih fT y1 (by rw [hT]; omega) lt
    rw [Function.iterate_succ_apply'] at step lt ⊢
    have lt' : Theorem6.S (Theorem6.S^[T] x) + 1 - bit K < P := by
      linarith [S_gt (Theorem6.S (Theorem6.S^[T] x))]
    rw [step, rec (by omega) lt']
    omega

/-- A limit step: drop to y-b_K and restart at index zero. -/
theorem limit_price {P y : ℚ} {K : ℕ} (ih : IH P) (fy : IsFusible y) (y1 : 1 ≤ y)
    (hK : hmax y + 1 ≤ K) (lt : Theorem6.S y + 1 - bit K < P) :
    Theorem6.S (y - bit K) + 1 - bit (hmax (y - bit K) + 1) < P ∧
      hmax (Theorem6.S y + 1 - bit K) =
        hmax (Theorem6.S (y - bit K) + 1 - bit (hmax (y - bit K) + 1)) + 1 := by
  have e : Theorem6.S (y - bit K) + 1 - bit (hmax (y - bit K) + 1) = y + 1 - bit K := by
    unfold Theorem6.S gapOf; ring
  rw [e]
  exact ⟨by linarith [S_gt y], (cell_step ih fy y1 hK lt).2⟩

/-- The gate: the cell over 1 at precision K has price 2K+3. -/
theorem gate_price {P : ℚ} {K : ℕ} (ih : IH P) (hK : 3 ≤ K)
    (lt : Theorem6.S 1 + 1 - bit K < P) : hmax (Theorem6.S 1 + 1 - bit K) = 2 * K + 3 := by
  have h1 : hmax (1:ℚ) = 2 := R2.hmax_one_eq
  obtain ⟨_, step⟩ := cell_step ih R2.one_fus le_rfl (by rw [h1]; omega) lt
  have word : Digits [K] := ⟨List.pairwise_singleton _ _, by simp <;> omega⟩
  have data := Theorem6.level_one_height word
  have pt : Point 1 [K] = (1:ℚ) + 1 - bit K := by simp [Point, value]
  have f := data.1.mpr (by simp)
  have hh : hmax (Point 1 [K]) = 2 * K + 2 := by rw [data.2.2 f]; simp [Theorem6.endBit]
  rw [pt] at hh
  rw [step]
  omega

/-! ## Part B. The block price (16) -/

/-- Digit-law data for a point of [1,2) given by its deficit word. -/
private theorem pt_data {a : ℕ} {r : Word} (hw : Digits (a :: r)) (len : (a :: r).length ≤ a + 2) :
    IsFusible (Point 1 (a :: r)) ∧ hmax (Point 1 (a :: r)) =
      if (a :: r).length = 1 then 2 * Theorem6.endBit (a :: r) + 2
      else Theorem6.endBit (a :: r) + a + 2 - (a :: r).length :=
  have h := Theorem6.level_one_height hw
  ⟨h.1.mpr len, h.2.2 (h.1.mpr len)⟩

/-- Lower gates L_i = 7/4 - b_{i+2}; L_0 = 3/2. -/
def L (i : ℕ) : ℚ := 7/4 - bit (i + 2)

/-- B_{iJ} = L_{i+1} - b_{i+J+3}. -/
def blockBase (i J : ℕ) : ℚ := L (i + 1) - bit (i + J + 3)

/-- Z_I = 3/2 - b_{I+1}; Z_0 = 1. -/
def Zlow (I : ℕ) : ℚ := 3/2 - bit (I + 1)

private theorem bit_double (k : ℕ) : bit k = 2 * bit (k + 1) := by
  rw [bit_succ]; ring

theorem blockBase_zero (i : ℕ) : blockBase i 0 = L i := by
  unfold blockBase L
  rw [show i + 1 + 2 = i + 2 + 1 by omega, show i + 0 + 3 = i + 2 + 1 by omega,
    bit_double (i + 2)]
  ring

theorem L_zero : L 0 = 3/2 := by norm_num [L, bit]

theorem Zlow_zero : Zlow 0 = 1 := by norm_num [Zlow, bit]

theorem Zlow_data (I : ℕ) : IsFusible (Zlow I) ∧ hmax (Zlow I) = I + 2 := by
  cases I with
  | zero => rw [Zlow_zero]; exact ⟨R2.one_fus, R2.hmax_one_eq⟩
  | succ I =>
    have w : Digits [1, I + 2] := ⟨by simp [Ordered], by simp⟩
    obtain ⟨f, h⟩ := pt_data w (by simp)
    have pt : Point 1 [1, I + 2] = Zlow (I + 1) := by
      simp only [Point, value, Zlow, List.map, List.sum_cons, List.sum_nil]
      norm_num [bit]
      ring
    rw [pt] at f h
    refine ⟨f, ?_⟩
    rw [h]; simp [Theorem6.endBit]

theorem three_halves_data : IsFusible (3/2 : ℚ) ∧ hmax (3/2 : ℚ) = 4 := by
  have w : Digits [1] := ⟨List.pairwise_singleton _ _, by simp⟩
  obtain ⟨f, h⟩ := pt_data w (by simp)
  have pt : Point 1 [1] = 3/2 := by
    simp only [Point, value, List.map, List.sum_cons, List.sum_nil]
    norm_num [bit]
  rw [pt] at f h
  exact ⟨f, by rw [h]; simp [Theorem6.endBit]⟩

theorem L_data (i : ℕ) : IsFusible (L i) ∧ hmax (L i) = i + 4 := by
  cases i with
  | zero => rw [L_zero]; exact three_halves_data
  | succ i =>
    have w : Digits [2, i + 3] := ⟨by simp [Ordered], by simp⟩
    obtain ⟨f, h⟩ := pt_data w (by simp)
    have pt : Point 1 [2, i + 3] = L (i + 1) := by
      simp only [Point, value, L, List.map, List.sum_cons, List.sum_nil]
      rw [show i + 1 + 2 = i + 3 by omega]
      norm_num [bit]
      ring
    rw [pt] at f h
    refine ⟨f, ?_⟩
    rw [h]; simp [Theorem6.endBit] <;> omega

theorem blockBase_data (i J : ℕ) : IsFusible (blockBase i J) ∧ hmax (blockBase i J) = i + J + 4 := by
  cases J with
  | zero => rw [blockBase_zero]; simpa using L_data i
  | succ J =>
    have w : Digits [2, i + 3, i + J + 4] := ⟨by simp [Ordered] <;> omega, by simp⟩
    obtain ⟨f, h⟩ := pt_data w (by simp)
    have pt : Point 1 [2, i + 3, i + J + 4] = blockBase i (J + 1) := by
      simp only [Point, value, blockBase, L, List.map, List.sum_cons, List.sum_nil]
      rw [show i + (J + 1) + 3 = i + J + 4 by omega, show i + 1 + 2 = i + 3 by omega]
      norm_num [bit]
      ring
    rw [pt] at f h
    refine ⟨f, ?_⟩
    rw [h]; simp [Theorem6.endBit] <;> omega

private theorem bit_le_quarter {k : ℕ} (hk : 2 ≤ k) : bit k ≤ 1/4 := by
  have := bit_le hk; norm_num [bit] at this ⊢; linarith

private theorem one_le_blockBase (i J : ℕ) : 1 ≤ blockBase i J := by
  unfold blockBase L
  linarith [bit_le_quarter (show 2 ≤ i + 1 + 2 by omega), bit_le_quarter (show 2 ≤ i + J + 3 by omega)]

private theorem one_le_L (i : ℕ) : 1 ≤ L i := by
  rw [← blockBase_zero]; exact one_le_blockBase i 0

private theorem one_le_Zlow (I : ℕ) : 1 ≤ Zlow I := by
  unfold Zlow
  have a := bit_le (show 1 ≤ I + 1 by omega)
  norm_num [bit] at a ⊢
  linarith

/-- The block bases: S^T B_{iJ} is occupied, of height i+J+4+T, in [L_i,L_{i+1}). -/
theorem block_bases (i J T : ℕ) :
    IsFusible (Theorem6.S^[T] (blockBase i J)) ∧
      hmax (Theorem6.S^[T] (blockBase i J)) = i + J + 4 + T ∧
      L i ≤ Theorem6.S^[T] (blockBase i J) ∧ Theorem6.S^[T] (blockBase i J) < L (i + 1) := by
  obtain ⟨f, h⟩ := blockBase_data i J
  obtain ⟨fT, hT, eT⟩ := succ_iter f T
  refine ⟨fT, by rw [hT, h], ?_, ?_⟩
  · have := le_iter f T
    have lo : L i ≤ blockBase i J := by
      rw [← blockBase_zero]
      unfold blockBase
      linarith [bit_le (show i + 0 + 3 ≤ i + J + 3 by omega)]
    linarith
  · rw [eT, h]
    have e : blockBase i J + bit (i + J + 4) = L (i + 1) - bit (i + J + 4) := by
      unfold blockBase
      rw [bit_double (i + J + 3), show i + J + 3 + 1 = i + J + 4 by omega]
      ring
    linarith [bit_pos (i + J + 4 + T), bit_pos (i + J + 4)]

/-- A_i = (4^{i+1}-1)/3, as a recursion. -/
def blockA : ℕ → ℤ
  | 0 => 1
  | i + 1 => 4 * blockA i + 1

theorem blockA_eq (i : ℕ) : 3 * blockA i = 4 ^ (i + 1) - 1 := by
  induction i with
  | zero => norm_num [blockA]
  | succ i ih =>
    show 3 * (4 * blockA i + 1) = 4 ^ (i + 1 + 1) - 1
    rw [pow_succ]; linarith

/-- B_i = 4 - 2^{i+1}. -/
def blockB (i : ℕ) : ℤ := 4 - 2 ^ (i + 1)

/-- H_i(z) = A_i z^2 + B_i z + 4i + 2. -/
def gateH (i : ℕ) (z : ℤ) : ℤ := blockA i * z ^ 2 + blockB i * z + 4 * i + 2

theorem gateH_zero (z : ℤ) : gateH 0 z = (z + 1) ^ 2 + 1 := by
  simp only [gateH, blockA, blockB]; push_cast; ring

/-- The gate recurrence. -/
theorem gateH_succ (i : ℕ) (z : ℤ) : gateH (i + 1) z = (z - 2) ^ 2 + gateH i (2 * z) := by
  simp only [gateH, blockA, blockB, pow_succ]
  push_cast
  ring

/-- Prices on the low row: the cell over Z_I at precision K is (I+2)(K+1)+1. -/
theorem low_price {P : ℚ} (ih : IH P) :
    ∀ I K, I + 3 ≤ K → Theorem6.S (Zlow I) + 1 - bit K < P →
      hmax (Theorem6.S (Zlow I) + 1 - bit K) = (I + 2) * (K + 1) + 1 := by
  intro I
  induction I with
  | zero =>
    intro K hK lt
    rw [Zlow_zero] at lt ⊢
    rw [gate_price ih (by omega) lt]; ring
  | succ I rec =>
    intro K hK lt
    obtain ⟨fy, hy⟩ := Zlow_data (I + 1)
    obtain ⟨fx, hx⟩ := Zlow_data I
    obtain ⟨m, rfl⟩ : ∃ m, K = I + 4 + m := ⟨K - (I + 4), by omega⟩
    have z : Zlow (I + 1) - bit (I + 4 + m) = Theorem6.S^[m + 2] (Zlow I) := by
      rw [(succ_iter fx (m + 2)).2.2, hx]
      unfold Zlow
      rw [bit_double (I + 1), show I + 1 + 1 = I + 2 by omega,
        show I + 2 + (m + 2) = I + 4 + m by omega]
      ring
    obtain ⟨_, hz, _⟩ := succ_iter fx (m + 2)
    obtain ⟨lt', step⟩ := limit_price ih fy (one_le_Zlow _) (by rw [hy]; omega) lt
    rw [z, hz, hx, show I + 2 + (m + 2) + 1 = I + 4 + m + 1 by omega] at lt' step
    have run := run_price ih fx (one_le_Zlow I) (m + 2) (by rw [hx]; omega) lt'
    have base := rec (I + 4 + m + 1) (by omega)
      (by linarith [S_le_S_iter fx (m + 2)])
    rw [step, run, base]
    ring

/-- The cell over 3/2 at precision K costs (K+2)^2+1. -/
theorem three_halves_price {P : ℚ} {K : ℕ} (ih : IH P) (hK : 5 ≤ K)
    (lt : Theorem6.S (3/2) + 1 - bit K < P) :
    hmax (Theorem6.S (3/2) + 1 - bit K) = (K + 2) ^ 2 + 1 := by
  obtain ⟨fy, hy⟩ := three_halves_data
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have z : (3/2 : ℚ) - bit (m + 1) = Zlow m := rfl
  obtain ⟨_, hz⟩ := Zlow_data m
  obtain ⟨lt', step⟩ := limit_price ih fy (by norm_num) (by rw [hy]; omega) lt
  rw [z, hz] at lt' step
  rw [step, low_price ih m (m + 2 + 1) (by omega) lt']
  ring

/-- One group: B_{i,J+1} at precision K returns to B_{iJ} at K+1
after K-i-J-3 steps. -/
private theorem block_step_J {P : ℚ} (ih : IH P) {i J : ℕ}
    (recJ : ∀ K, i + J + 5 ≤ K → Theorem6.S (blockBase i J) + 1 - bit K < P →
      (hmax (Theorem6.S (blockBase i J) + 1 - bit K) : ℤ) =
        gateH i ((K : ℤ) - i + 1 + J) + J * (((K : ℤ) - i + 1 + J) - J - 4)) :
    ∀ K, i + (J + 1) + 5 ≤ K → Theorem6.S (blockBase i (J + 1)) + 1 - bit K < P →
      (hmax (Theorem6.S (blockBase i (J + 1)) + 1 - bit K) : ℤ) =
        gateH i ((K : ℤ) - i + 1 + (J + 1 : ℕ)) +
          (J + 1 : ℕ) * (((K : ℤ) - i + 1 + (J + 1 : ℕ)) - (J + 1 : ℕ) - 4) := by
  intro K hK lt
  obtain ⟨fy, hy⟩ := blockBase_data i (J + 1)
  obtain ⟨fx, hx⟩ := blockBase_data i J
  obtain ⟨m, rfl⟩ : ∃ m, K = i + J + 6 + m := ⟨K - (i + J + 6), by omega⟩
  have z : blockBase i (J + 1) - bit (i + J + 6 + m) = Theorem6.S^[m + 2] (blockBase i J) := by
    rw [(succ_iter fx (m + 2)).2.2, hx]
    unfold blockBase
    rw [bit_double (i + J + 3), show i + J + 3 + 1 = i + J + 4 by omega,
      show i + J + 4 + (m + 2) = i + J + 6 + m by omega,
      show i + (J + 1) + 3 = i + J + 4 by omega]
    ring
  obtain ⟨_, hz, _⟩ := succ_iter fx (m + 2)
  obtain ⟨lt', step⟩ := limit_price ih fy (one_le_blockBase _ _) (by rw [hy]; omega) lt
  rw [z, hz, hx, show i + J + 4 + (m + 2) + 1 = i + J + 6 + m + 1 by omega] at lt' step
  have run := run_price ih fx (one_le_blockBase i J) (m + 2) (by rw [hx]; omega) lt'
  have base := recJ (i + J + 6 + m + 1) (by omega) (by linarith [S_le_S_iter fx (m + 2)])
  have e1 : hmax (Theorem6.S (blockBase i (J + 1)) + 1 - bit (i + J + 6 + m)) =
      (m + 2) + hmax (Theorem6.S (blockBase i J) + 1 - bit (i + J + 6 + m + 1)) + 1 := by
    rw [step, run]
  have e2 : (hmax (Theorem6.S (blockBase i (J + 1)) + 1 - bit (i + J + 6 + m)) : ℤ) =
      ((m : ℤ) + 2) + (hmax (Theorem6.S (blockBase i J) + 1 - bit (i + J + 6 + m + 1)) : ℤ) + 1 := by
    exact_mod_cast e1
  rw [e2, base]
  simp only [gateH]
  push_cast
  ring

/-- Prices at the block bases B_{iJ} (no trailing successors), precision K,
with P₁ = K-i+1+J. -/
private theorem block_core {P : ℚ} (ih : IH P) :
    ∀ i J K, i + J + 5 ≤ K → Theorem6.S (blockBase i J) + 1 - bit K < P →
      (hmax (Theorem6.S (blockBase i J) + 1 - bit K) : ℤ) =
        gateH i ((K : ℤ) - i + 1 + J) + J * (((K : ℤ) - i + 1 + J) - J - 4) := by
  intro i
  induction i with
  | zero =>
    intro J
    induction J with
    | zero =>
      intro K hK lt
      rw [blockBase_zero, L_zero] at lt ⊢
      rw [three_halves_price ih (by omega) lt]
      simp only [gateH, blockA, blockB]
      push_cast; ring
    | succ J recJ => exact block_step_J ih recJ
  | succ i reci =>
    intro J
    induction J with
    | zero =>
      intro K hK lt
      rw [blockBase_zero] at lt ⊢
      obtain ⟨fy, hy⟩ := L_data (i + 1)
      obtain ⟨m, rfl⟩ : ∃ m, K = i + 6 + m := ⟨K - (i + 6), by omega⟩
      have z : L (i + 1) - bit (i + 6 + m) = blockBase i (m + 3) := by
        unfold blockBase; rw [show i + (m + 3) + 3 = i + 6 + m by omega]
      obtain ⟨_, hz⟩ := blockBase_data i (m + 3)
      obtain ⟨lt', step⟩ := limit_price ih fy (one_le_L _) (by rw [hy]; omega) lt
      rw [z, hz] at lt' step
      have recI := reci (m + 3) (i + (m + 3) + 4 + 1) (by omega) lt'
      have e2 : (hmax (Theorem6.S (L (i + 1)) + 1 - bit (i + 6 + m)) : ℤ) =
          (hmax (Theorem6.S (blockBase i (m + 3)) + 1 - bit (i + (m + 3) + 4 + 1)) : ℤ) + 1 := by
        exact_mod_cast step
      rw [e2, recI]
      simp only [gateH, blockA, blockB, pow_succ]
      push_cast
      ring
    | succ J recJ => exact block_step_J ih recJ

/-- **(16)** The exact block price at precision K: for the base S^T B_{iJ}
in [L_i,L_{i+1}) and K ≥ h+1, with P₁ = K-i+1+J (≥ 2J+T+6), the cell
S a+1-b_K below P has height H_i(P₁)+J(P₁-J-4)+T. -/
theorem block_price {P : ℚ} (ih : IH P) (i J T K : ℕ) (hK : i + J + T + 5 ≤ K)
    (lt : Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit K < P) :
    (hmax (Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit K) : ℤ) =
      gateH i ((K : ℤ) - i + 1 + J) + J * (((K : ℤ) - i + 1 + J) - J - 4) + T := by
  obtain ⟨fx, hx⟩ := blockBase_data i J
  have run := run_price ih fx (one_le_blockBase i J) T (by rw [hx]; omega) lt
  have core := block_core ih i J K (by omega) (by linarith [S_le_S_iter fx T])
  have e2 : (hmax (Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit K) : ℤ) =
      (T : ℤ) + (hmax (Theorem6.S (blockBase i J) + 1 - bit K) : ℤ) := by
    exact_mod_cast run
  rw [e2, core]
  ring

/-- (16) in cell form: 𝒞(S^T B_{iJ}, n) = `cellR` at index n has
P₁ = 2J+T+6+n. -/
theorem block_price_cell {P : ℚ} (ih : IH P) (i J T n : ℕ)
    (lt : cellR (Theorem6.S^[T] (blockBase i J)) n < P) :
    (hmax (cellR (Theorem6.S^[T] (blockBase i J)) n) : ℤ) =
      gateH i (2 * J + T + 6 + n) + J * ((2 * J + T + 6 + n : ℤ) - J - 4) + T := by
  have hb := (block_bases i J T).2.1
  rw [cellR_eq, hb] at lt ⊢
  rw [block_price ih i J T _ (by omega) lt]
  simp only [gateH]
  push_cast
  ring

/-- "price increment": one more unit of precision at a fixed block base
raises the price by 2A_iP₁+A_i+B_i+J. -/
theorem index_increment {P : ℚ} (ih : IH P) (i J T K : ℕ) (hK : i + J + T + 5 ≤ K)
    (lt : Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit (K + 1) < P) :
    (hmax (Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit (K + 1)) : ℤ) -
      hmax (Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit K) =
      2 * blockA i * ((K : ℤ) - i + 1 + J) + blockA i + blockB i + J := by
  have lt0 : Theorem6.S (Theorem6.S^[T] (blockBase i J)) + 1 - bit K < P := by
    linarith [bit_lt (show K < K + 1 by omega)]
  rw [block_price ih i J T (K + 1) (by omega) lt, block_price ih i J T K hK lt0]
  simp only [gateH]
  push_cast
  ring

/-! ## Part C. The finite source price (14) -/

/-- `Descends n y x`: x reaches y after n strict canonical steps
(`StrictRankEdge`, base at least 1, interior of its window). -/
inductive Descends : ℕ → ℚ → ℚ → Prop
  | refl (x : ℚ) : Descends 0 x x
  | step {n : ℕ} {y r q : ℚ} : StrictRankEdge r q → Descends n y r → Descends (n + 1) y q

private theorem two_grid (k : ℕ) : EnxLimit.Grid (2:ℚ) k := by
  simpa only [one_add_one_eq_two] using gAdd (gOne k) (gOne k)

private theorem seed_word {j : ℕ} (j0 : 0 < j) :
    IsFusible (2 - bit j) ∧ hmax (2 - bit j) = 2 * j + 2 := by
  have w : Digits [j] := ⟨List.pairwise_singleton _ _, by simp <;> omega⟩
  obtain ⟨f, h⟩ := pt_data w (by simp)
  have pt : Point 1 [j] = 2 - bit j := by
    simp only [Point, value, List.map, List.sum_cons, List.sum_nil]
    push_cast; ring
  rw [pt] at f h
  exact ⟨f, by rw [h]; simp [Theorem6.endBit]⟩

private theorem seed_least {j k : ℕ} (j1 : 1 ≤ j) (g : EnxLimit.Grid (2 - bit j) k)
    (ng : ¬EnxLimit.Grid (2 - bit j) (k - 1)) : k = j := by
  have gj : EnxLimit.Grid (2 - bit j) j := gSub (two_grid j) (gPow j j le_rfl)
  have ngj : ¬EnxLimit.Grid (2 - bit j) (j - 1) := by
    intro gg
    have bad := gSub (two_grid (j - 1)) gg
    have e : (2:ℚ) - (2 - bit j) = 1 / 2 ^ ((j - 1) + 1) := by
      rw [Nat.sub_add_cancel j1]; ring
    rw [e] at bad
    exact not_grid_half _ bad
  rcases Nat.lt_or_ge k j with h | h
  · exact absurd (gUp g (by omega)) ngj
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · exact h'.symm
    · exact absurd (gUp gj (by omega)) ng

/-- Along an exceptional chain under IH: occupancy, the seed bound j=i-1≥3,
the strict step count, and h(x-b_k)=h(x)-2 at the least grid k. -/
private theorem reach_shift {P : ℚ} (ih : IH P) {i : ℕ} {x : ℚ}
    (reach : RankExceptionReach i x) :
    x < P → 15/8 ≤ x → IsFusible x ∧ 4 ≤ i ∧
      ∀ k, EnxLimit.Grid x k → ¬EnxLimit.Grid x (k - 1) →
        ∃ n, Descends n (2 - bit (i - 1)) x ∧ k = i - 1 + n ∧
          IsFusible (x - bit k) ∧ hmax (x - bit k) + 2 = hmax x := by
  induction reach with
  | seed =>
    intro _ lo
    have i4 : 4 ≤ i := by
      by_contra! small
      have h1 := bit_le (show i - 1 ≤ 2 by omega)
      have h2 : bit 2 = 1/4 := by norm_num [bit]
      rw [h2] at h1
      linarith
    obtain ⟨fx, hx⟩ := seed_word (j := i - 1) (by omega)
    refine ⟨fx, i4, fun k g ng => ?_⟩
    have kk := seed_least (by omega) g ng
    subst kk
    have e : (2:ℚ) - bit (i - 1) - bit (i - 1) = 2 - bit (i - 2) := by
      rw [show i - 1 = (i - 2) + 1 by omega, bit_succ]; ring
    obtain ⟨fs, hs⟩ := seed_word (j := i - 2) (by omega)
    refine ⟨0, .refl _, by omega, by rw [e]; exact fs, ?_⟩
    rw [e, hs, hx]; omega
  | @image r q prev e rec =>
    intro qP qlo
    obtain ⟨δpos, δsmall, _⟩ := e.deficit_bounds
    simp only [StrictRankEdge.deficit, StrictRankEdge.scale] at δpos δsmall
    have hpr : partner e.base (Theorem6.S e.base) q e.idx = r := e.reference
    have rq : r < q := by
      have d := (Theorem6.Interior.step e.occupied (by linarith [e.one]) e.lower e.upper).descends
      rwa [hpr] at d
    have b1 : bit (hmax e.base + 1 + e.idx) ≤ 1 :=
      (bit_le (Nat.zero_le _)).trans (by norm_num [bit])
    have bP : e.base < P := by linarith
    have hb2 : 2 ≤ hmax e.base := by
      have := anchor_height (C := 1) le_rfl ih e.base e.occupied (by exact_mod_cast e.one) bP
      omega
    have b3 : bit (hmax e.base + 1 + e.idx) ≤ 1/8 :=
      (bit_le (show 3 ≤ hmax e.base + 1 + e.idx by omega)).trans (by norm_num [bit])
    have rlo : 15/8 ≤ r := by linarith [e.one]
    obtain ⟨fr, i4, hr⟩ := rec (rq.trans qP) rlo
    have wf := Theorem6.window_fusion e.lower.le e.upper
    rw [hpr] at wf
    have fq : IsFusible q := by
      rw [← wf.2]; exact IsFusible.fuse _ _ (sj_fus e.occupied _).1 fr wf.1
    have gq := ih q fq qP _ _ _ (Theorem6.iv_of_edges e.occupied e.lower.le e.upper)
    rw [hpr] at gq
    refine ⟨fq, i4, fun k gk ngk => ?_⟩
    classical
    have ex : ∃ m, EnxLimit.Grid r m := ⟨hmax r, gridF fr le_rfl⟩
    have gkr : EnxLimit.Grid r (Nat.find ex) := Nat.find_spec ex
    have vb : EnxLimit.Grid (e.base + 1) (hmax e.base + 1 + e.idx) :=
      gAdd (gridF e.occupied (by omega)) (gOne _)
    have cap : hmax e.base + 1 + e.idx < Nat.find ex := by
      by_contra! le
      have st := gStep (gUp gkr le) vb (by linarith)
      change r + bit _ ≤ e.base + 1 at st
      linarith
    have nkr : ¬EnxLimit.Grid r (Nat.find ex - 1) := Nat.find_min ex (by omega)
    obtain ⟨gq1, ngq1⟩ := e.exact_grid_step gkr nkr
    have kk : k = Nat.find ex + 1 := by
      rcases Nat.lt_or_ge k (Nat.find ex + 1) with h | h
      · exact absurd (gUp gk (by omega)) ngq1
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact h'.symm
        · exact absurd (gUp gq1 (by omega)) ngk
    subst kk
    obtain ⟨n, desc, kn, fs, hs⟩ := hr (Nat.find ex) gkr nkr
    have ge0 : EnxLimit.Grid (Theorem6.S e.base + 1 - bit (hmax e.base + 1 + e.idx))
        (hmax e.base + 1 + e.idx) :=
      gSub (gAdd (gridF (S_fus e.occupied) (by rw [S_hmax e.occupied]; omega)) (gOne _))
        (gPow _ _ le_rfl)
    have ge : EnxLimit.Grid (Theorem6.edge e.base e.idx) (Nat.find ex + 1) := by
      rw [edge_eq_succ]; exact gUp ge0 (by omega)
    have lo2 : Theorem6.edge e.base e.idx ≤ q - bit (Nat.find ex + 1) := by
      have st := gStep ge gk e.lower
      change _ + bit (Nat.find ex + 1) ≤ q at st
      linarith
    have hi2 : q - bit (Nat.find ex + 1) < Theorem6.edge e.base (e.idx + 1) := by
      linarith [e.upper, bit_pos (Nat.find ex + 1)]
    have shift : partner e.base (Theorem6.S e.base) (q - bit (Nat.find ex + 1)) e.idx =
        r - bit (Nat.find ex) := by
      have lin : partner e.base (Theorem6.S e.base) (q - bit (Nat.find ex + 1)) e.idx =
          partner e.base (Theorem6.S e.base) q e.idx - 2 * bit (Nat.find ex + 1) := by
        unfold partner; ring
      rw [lin, hpr, bit_succ]; ring
    have wf2 := Theorem6.window_fusion lo2 hi2
    rw [shift] at wf2
    have f2 : IsFusible (q - bit (Nat.find ex + 1)) := by
      rw [← wf2.2]; exact IsFusible.fuse _ _ (sj_fus e.occupied _).1 fs wf2.1
    have g2 := ih _ f2 (by linarith [bit_pos (Nat.find ex + 1)]) _ _ _
      (Theorem6.iv_of_edges e.occupied lo2 hi2)
    rw [shift] at g2
    have g2h := g2.2
    have gqh := gq.2
    exact ⟨n + 1, .step e desc, by omega, f2, by omega⟩

/-- **(14)** A finite source F ≥ 15/8 of least depth N=d+1 and exact rank i,
whose right grid neighbour F+b_N ≤ P is infinite, has i=j+1 with j≥3, descends
in p=N-j strict steps to the seed 2-b_j, and t=h(F)=p+2j+2=N+j+2 with
h(F-ε)=t-2 (ε=b_N). -/
theorem finite_source_price {P F : ℚ} (ih : IH P) {i d : ℕ}
    (lo : 15/8 ≤ F) (g : EnxLimit.Grid F (d + 1)) (ng : ¬EnxLimit.Grid F d)
    (rank : HasLeftRank i F) (no : ¬HasLeftRank (i + 1) F)
    (room : F + bit (d + 1) ≤ P) (inf : InfiniteLeftRank (F + bit (d + 1))) :
    ∃ j p, i = j + 1 ∧ 3 ≤ j ∧ d + 1 = p + j ∧ Descends p (2 - bit j) F ∧
      RankExceptionReach i F ∧ hmax F = p + 2 * j + 2 ∧ hmax F = d + 1 + j + 2 ∧
      IsFusible (F - bit (d + 1)) ∧ hmax (F - bit (d + 1)) + 2 = hmax F := by
  obtain ⟨hF, _, reach⟩ :=
    finite_rank_of_infinite_exact_right_anchor ih F lo d g ng rank no room inf
  have FP : F < P := by linarith [bit_pos (d + 1)]
  obtain ⟨_, i4, data⟩ := reach_shift ih reach FP lo
  obtain ⟨n, desc, kn, fs, hs⟩ := data (d + 1) g (by simpa using ng)
  exact ⟨i - 1, n, by omega, by omega, by omega, desc, reach, by omega, by omega, fs, hs⟩

/-! ## Part D. The finite reference (17) -/

/-- The three comparisons of (13) at the last proper truncation, with
strict failure h(r) < t = h(F). -/
structure SourceComparison (F r : ℚ) (N : ℕ) : Prop where
  floors : hmax (F - bit N) ≤ hmax (r - bit N)
  gain : hmax (r - bit N) + 1 ≤ hmax r
  failure : hmax r < hmax F

/-- A finite-rank occupied point at least 15/8 descends strictly below 2,
keeping its exact rank, dropping one depth and one height per step. -/
private theorem finite_descent {P : ℚ} (ih : IH P) {i : ℕ} :
    ∀ x, IsFusible x → 15/8 ≤ x → x < P → ∀ d, EnxLimit.Grid x (d + 1) →
      ¬EnxLimit.Grid x d → HasLeftRank i x → ¬HasLeftRank (i + 1) x →
      ∃ q y, Descends q y x ∧ 15/8 ≤ y ∧ y < 2 ∧ IsFusible y ∧ q ≤ d ∧
        EnxLimit.Grid y (d - q + 1) ∧ ¬EnxLimit.Grid y (d - q) ∧
        HasLeftRank i y ∧ ¬HasLeftRank (i + 1) y ∧ hmax x = q + hmax y := by
  suffices key : ∀ s : {x : ℚ // IsFusible x}, 15/8 ≤ s.val → s.val < P → ∀ d,
      EnxLimit.Grid s.val (d + 1) → ¬EnxLimit.Grid s.val d → HasLeftRank i s.val →
      ¬HasLeftRank (i + 1) s.val →
      ∃ q y, Descends q y s.val ∧ 15/8 ≤ y ∧ y < 2 ∧ IsFusible y ∧ q ≤ d ∧
        EnxLimit.Grid y (d - q + 1) ∧ ¬EnxLimit.Grid y (d - q) ∧
        HasLeftRank i y ∧ ¬HasLeftRank (i + 1) y ∧ hmax s.val = q + hmax y by
    exact fun x fx => key ⟨x, fx⟩
  intro s
  induction s using wellFounded_lt.induction with
  | h s rec =>
    intro slo sp d g ng rank no
    by_cases sx : s.val < 2
    · exact ⟨0, s.val, .refl _, slo, sx, s.property, Nat.zero_le _, by simpa using g,
        by simpa using ng, rank, no, by simp⟩
    have x2 := le_of_not_gt sx
    obtain ⟨fv, v1, lo, hi⟩ := strict_canonical_edges x2 (finite_rank_not_bottom x2 no)
    let v := base s.val
    let n := idx s.val
    let r := ref s.val v n
    have iv := Theorem6.iv_of_edges fv lo.le hi
    have gd := ih s.val s.property sp _ _ _ iv
    change IsFusible r ∧ hmax s.val = hmax r + 1 at gd
    have rr : HasLeftRank i r := rank_push_reference fv ih i lo hi sp.le rank
    have nr : ¬HasLeftRank (i + 1) r := fun h => no (rank_pull_reference fv (i + 1) lo hi h)
    have lt : r < s.val := (Theorem6.Interior.step fv (by linarith) lo hi).descends
    have least : LeastGrid s.val (d + 1) := ⟨g, fun j hj gj => ng (gUp gj (by omega))⟩
    have gr : LeastGrid r d := by
      have t := (interior_grid_step x2 (finite_rank_not_canonical_bottom x2 no) least).2
      simpa only [T_eq iv, Nat.add_sub_cancel] using t
    obtain ⟨dp, rlo⟩ := ref_scale_and_lower fv v1 lo hi gr.1
    have gr' : EnxLimit.Grid r (d - 1 + 1) := by simpa only [Nat.sub_add_cancel dp] using gr.1
    have nr' : ¬EnxLimit.Grid r (d - 1) := gr.2 _ (by omega)
    obtain ⟨q, y, desc, ylo, y2, fy, qd, gy, ngy, ry, ny, hy⟩ :=
      rec ⟨r, gd.1⟩ lt rlo (lt.trans sp) (d - 1) gr' nr' rr nr
    have e1 : d - 1 - q + 1 = d - (q + 1) + 1 := by omega
    have e2 : d - 1 - q = d - (q + 1) := by omega
    rw [e1] at gy
    rw [e2] at ngy
    have gdh := gd.2
    exact ⟨q + 1, y, .step ⟨v, n, fv, v1, lo, hi, rfl⟩ desc, ylo, y2, fy, by omega, gy, ngy,
      ry, ny, by rw [gdh, hy]; omega⟩

private theorem below_two_word {x : ℚ} {i e : ℕ} (fx : IsFusible x) (lo : 15/8 ≤ x)
    (hi : x < 2) (g : EnxLimit.Grid x (e + 1)) (ng : ¬EnxLimit.Grid x e)
    (rank : HasLeftRank i x) (no : ¬HasLeftRank (i + 1) x) :
    ∃ a rest, Digits (a :: rest) ∧ Point 1 (a :: rest) = x ∧
      Theorem6.endBit (a :: rest) = e + 1 ∧ (a :: rest).length + i = a + 2 ∧
      hmax x = if (a :: rest).length = 1 then 2 * (e + 1) + 2
        else e + 1 + a + 2 - (a :: rest).length := by
  have gg : EnxLimit.Grid (2:ℚ) (e + 1) := two_grid _
  obtain ⟨w, ord, eq, bits⟩ := Theorem6.digits_of_grid (e + 1) 0 (2 - x)
    (by simpa using gSub gg g) (by linarith) (by norm_num [bit]; linarith)
  cases w with
  | nil => rw [Theorem6.value_nil] at eq; linarith
  | cons a r =>
    have wd : Digits (a :: r) := ⟨ord, fun j jj => (bits j jj).1⟩
    have pe : Point 1 (a :: r) = x := by
      change (1:ℚ) + 1 - value (a :: r) = x
      linarith
    have rank_data := exact_digit_rank wd (pe.symm ▸ fx) (pe.symm ▸ rank) (pe.symm ▸ no)
    have hEnd : Theorem6.endBit (a :: r) = e + 1 := by
      apply le_antisymm
      · simpa only [Nat.zero_add] using (bits _ (Theorem6.endBit_mem (by simp))).2
      · by_contra! small
        have gv : EnxLimit.Grid (value (a :: r)) e :=
          Theorem6.value_grid (fun j hj => (Theorem6.endBit_bound ord j hj).trans (by omega))
        exact ng (by convert gSub (two_grid e) gv using 1; linarith)
    have hh := (Theorem6.level_one_height wd).2.2 (pe.symm ▸ fx)
    rw [pe, hEnd] at hh
    exact ⟨a, r, wd, pe, hEnd, rank_data, hh⟩

private theorem ordered_endBit : ∀ (a : ℕ) (rest : Word), Ordered (a :: rest) →
    a + rest.length ≤ Theorem6.endBit (a :: rest)
  | a, [], _ => by simp [Theorem6.endBit]
  | a, b :: rest, h => by
    have hab : a < b := List.rel_of_pairwise_cons h (by simp)
    have h' : Ordered (b :: rest) := h.of_cons
    have ih := ordered_endBit b rest h'
    have e : Theorem6.endBit (a :: b :: rest) = Theorem6.endBit (b :: rest) := by
      simp [Theorem6.endBit]
    rw [e]
    simp only [List.length_cons] at ih ⊢
    omega

/-- **(17)** Under the hypotheses of (14) for F, let r ≥ 15/8 be finite,
below P, of least depth N=d+1, with rank at least the rank i=j+1 of F
(fusion with rank zero on g, then strict transfer), and let (13) and strict
failure hold. Then h(F-ε)=h(r-ε)=t-2, h(r)=t-1, r has exact rank j+1, and r
descends in q strict steps to a point of [15/8,2) whose deficit word has
weight b₀ ≥ 2, first position j+b₀-1 and depth N-q ≥ j+2b₀-2; so q ≤ p-2. -/
theorem finite_reference_price {P F r : ℚ} (ih : IH P) {i d : ℕ}
    (lo : 15/8 ≤ F) (g : EnxLimit.Grid F (d + 1)) (ng : ¬EnxLimit.Grid F d)
    (rank : HasLeftRank i F) (no : ¬HasLeftRank (i + 1) F)
    (room : F + bit (d + 1) ≤ P) (inf : InfiniteLeftRank (F + bit (d + 1)))
    (rlo : 15/8 ≤ r) (rP : r < P) (gr : EnxLimit.Grid r (d + 1)) (ngr : ¬EnxLimit.Grid r d)
    (rfin : ¬InfiniteLeftRank r) (rrank : HasLeftRank i r)
    (c13 : SourceComparison F r (d + 1)) :
    ∃ j p q y w, i = j + 1 ∧ d + 1 = p + j ∧ Descends p (2 - bit j) F ∧
      hmax F = d + 1 + j + 2 ∧
      hmax (F - bit (d + 1)) = hmax (r - bit (d + 1)) ∧
      hmax (r - bit (d + 1)) + 2 = hmax F ∧ hmax r + 1 = hmax F ∧
      ¬HasLeftRank (i + 1) r ∧
      Descends q y r ∧ y = Point 1 w ∧ Digits w ∧ 2 ≤ w.length ∧
      w.headI + 1 = j + w.length ∧ Theorem6.endBit w + q = d + 1 ∧
      j + 2 * w.length + q ≤ d + 3 ∧ q + 2 ≤ p ∧ hmax r = q + hmax y := by
  obtain ⟨j, p, ij, _, dp, desc, _, _, hF2, _, hs⟩ :=
    finite_source_price ih lo g ng rank no room inf
  have c1 := c13.floors
  have c2 := c13.gain
  have c3 := c13.failure
  classical
  have ex : ∃ m, ¬HasLeftRank (m + 1) r := by
    by_contra! h
    exact rfin (fun n => by
      cases n with
      | zero => exact rrank.fusible
      | succ n => exact h n)
  have ni' : ¬HasLeftRank (Nat.find ex + 1) r := Nat.find_spec ex
  have ri' : HasLeftRank (Nat.find ex) r := by
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | hp
    · rw [h0]; exact rrank.fusible
    · have := Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
      push_neg at this
      rwa [Nat.sub_add_cancel hp] at this
  have ii' : i ≤ Nat.find ex := by
    by_contra! small
    exact ni' (rank_weaken (by omega) rrank)
  obtain ⟨q, y, ydesc, ylo, y2, fy, qd, gy, ngy, ry, ny, hy⟩ :=
    finite_descent ih r rrank.fusible rlo rP d gr ngr ri' ni'
  obtain ⟨a, rest, wd, pe, hEnd, rk, hh⟩ := below_two_word fy ylo y2 gy ngy ry ny
  have ob := ordered_endBit a rest wd.1
  rcases rest with _ | ⟨b, rest⟩
  · exfalso
    simp [Theorem6.endBit] at hEnd hh rk
    omega
  · have hl2 : (a :: b :: rest).length ≠ 1 := by simp
    rw [if_neg hl2] at hh
    simp only [List.length_cons] at hh rk ob
    have i'eq : Nat.find ex = i := by omega
    rw [i'eq] at ni'
    refine ⟨j, p, q, y, a :: b :: rest, ij, dp, desc, by omega, by omega, by omega, by omega,
      ni', ydesc, pe.symm, wd, by simp, ?_, by omega, ?_, by omega, hy⟩
    · simp only [List.headI_cons, List.length_cons]; omega
    · simp only [List.length_cons]; omega

end
end FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.cell_step
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.gate_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.block_bases
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.blockA_eq
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.gateH_zero
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.gateH_succ
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.low_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.three_halves_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.block_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.block_price_cell
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.index_increment
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.finite_source_price
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.PriceLaws.finite_reference_price
