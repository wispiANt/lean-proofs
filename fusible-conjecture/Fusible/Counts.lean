module

public import Fusible.MinimalFailure
public import Fusible.ExactOmegaCellPrice
public import Fusible.FiniteRoofCells
public import Fusible.DyadicPrice

@[expose] public section

/-!
# counting rows: the exact-omega price calculations

Calculation 1 (inequalities (1)–(2)) and calculation 2 (the reversed price calculation).

Notation: width `ω = b_k`, `u = b_H`, operand offsets
`a, a'` (odd, `a + a' = 2^(H-k)`), tail `θ = T/2^N` (either `T = 0, N = H`, or
`T` odd with `H < N`, `T < 2^(N-H)`), `cθ = pc T`.
-/

namespace FusibleNumber.TheoremC.HeightBridge.EB.CountRows
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos bit_succ)
open Theorem6.GridCredit
noncomputable section

/-! ## Bit counting on naturals -/

theorem pc_le_log_succ {n : ℕ} (hn : n ≠ 0) : pc n ≤ Nat.log 2 n + 1 := by
  unfold pc
  rw [← Nat.length_digits 2 n (by norm_num) hn]
  exact List.count_le_length

theorem pc_div_le (T e : ℕ) : pc (T / 2^e) ≤ pc T := by
  have h := pc_split e (T / 2^e) (T % 2^e) (Nat.mod_lt _ (by positivity))
  rw [Nat.div_add_mod] at h
  omega

theorem pc_div_anti (T : ℕ) {e e' : ℕ} (h : e ≤ e') : pc (T / 2^e') ≤ pc (T / 2^e) := by
  have : T / 2^e' = T / 2^e / 2^(e'-e) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show e + (e' - e) = e' by omega]
  rw [this]
  exact pc_div_le _ _

/-- The odd deficit numerator `2^j a - T` of `a u - θ` on grid `N = H + j`
(calc. 1: "au−θ has odd numerator of weight pc(a)+N−H−cθ on
grid N, with log floor N−H+⌊log₂ a⌋"). -/
theorem deficit_numerator {a T j : ℕ} (aodd : a % 2 = 1)
    (hT : (T = 0 ∧ j = 0) ∨ (T % 2 = 1 ∧ 0 < j ∧ T < 2^j)) :
    T ≤ 2^j * a ∧ (2^j * a - T) % 2 = 1 ∧ pc (2^j * a - T) + pc T = pc a + j ∧
      (3 ≤ a → Nat.log 2 (2^j * a - T) = j + Nat.log 2 a ∧ 3 ≤ 2^j * a - T) := by
  rcases hT with ⟨rfl, rfl⟩ | ⟨Todd, jpos, Tlt⟩
  · refine ⟨by simp, by simpa using aodd, by simp [pc_zero], fun h => ⟨by simp, by simpa using h⟩⟩
  · obtain ⟨Q', hQ'⟩ : ∃ Q', 2^j = 2 * Q' :=
      ⟨2^(j-1), by rw [← pow_succ', show j - 1 + 1 = j by omega]⟩
    have a1 : 1 ≤ a := by omega
    have Qa : 2^j * a = 2^j * (a-1) + 2^j := by
      rw [Nat.mul_sub_one]; have := Nat.le_mul_of_pos_right (2^j) a1; omega
    have Qa' : 2^j * (a-1) = 2 * (Q' * (a-1)) := by rw [hQ']; ring
    have TleQ : T ≤ 2^j * a := by omega
    have split : 2^j * a - T = 2^j * (a-1) + (2^j - T) := by omega
    have Tcs : 2^j - T < 2^j := by omega
    have pcs := pc_split j (a-1) (2^j - T) Tcs
    have comp := complementary_odd_numerator_weight (k := j) Todd (show T + (2^j - T) = 2^j by omega)
    have pca : pc a = pc (a-1) + 1 := by
      rw [pc_rec a, pc_rec (a-1)]
      have : (a-1)/2 = a/2 := by omega
      rw [this]; omega
    refine ⟨TleQ, by omega, ?_, ?_⟩
    · rw [split, pcs]; omega
    · intro a3
      have L1 : 1 ≤ Nat.log 2 a := Nat.log_pos (by norm_num) (by omega)
      have lo : 2^(Nat.log 2 a) ≤ a := Nat.pow_log_le_self 2 (by omega)
      have hi : a < 2^(Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
      have ev : 2^(Nat.log 2 a) % 2 = 0 := by
        obtain ⟨c, hc⟩ : ∃ c, 2^(Nat.log 2 a) = 2 * c :=
          ⟨2^(Nat.log 2 a - 1), by rw [← pow_succ', show Nat.log 2 a - 1 + 1 = Nat.log 2 a by omega]⟩
        omega
      have lo' : 2^(Nat.log 2 a) ≤ a - 1 := by omega
      have m1 := Nat.mul_le_mul_left (2^j) lo'
      have m2 := mul_lt_mul_of_pos_left hi (show 0 < 2^j by positivity)
      have p1 : 2^(j + Nat.log 2 a) = 2^j * 2^(Nat.log 2 a) := pow_add 2 j _
      have p2 : 2^(j + Nat.log 2 a + 1) = 2^j * 2^(Nat.log 2 a + 1) := by rw [add_assoc, pow_add]
      have ge2 : 2 ≤ 2^j * (a-1) := by
        have := Nat.le_mul_of_pos_right (2^j) (show 0 < a-1 by omega); omega
      exact ⟨Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega), by omega⟩

/-- Two odd dyadic numerators with the same value have the same exponent. -/
theorem odd_dyadic_unique {m1 m2 N1 N2 : ℕ} (o1 : N1 % 2 = 1) (o2 : N2 % 2 = 1)
    (h : (N1:ℚ)/2^m1 = (N2:ℚ)/2^m2) : m1 = m2 ∧ N1 = N2 := by
  have cross : N1 * 2^m2 = N2 * 2^m1 := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact_mod_cast h
  have key : ∀ {x y p q : ℕ}, x % 2 = 1 → y % 2 = 1 → x * 2^q = y * 2^p → p < q → False := by
    intro x y p q _ oy c lt
    have e : 2^q = 2^p * 2^(q-p) := by rw [← pow_add, show p + (q - p) = q by omega]
    rw [e] at c
    have hy : y = x * 2^(q-p) := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^p by positivity)
      rw [← c]; ring
    obtain ⟨c', hc'⟩ : ∃ c', 2^(q-p) = 2 * c' :=
      ⟨2^(q-p-1), by rw [← pow_succ', show q - p - 1 + 1 = q - p by omega]⟩
    rw [hc'] at hy
    have : y = 2 * (x * c') := by rw [hy]; ring
    omega
  rcases lt_trichotomy m1 m2 with lt | eq | gt
  · exact (key o1 o2 cross lt).elim
  · subst eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) cross⟩
  · exact (key o2 o1 cross.symm gt).elim

/-- An occupied point at an odd deficit on grid `N` below a coarser grid point
has height at least `N` (its least depth). -/
theorem depth_le_height {A Z : ℚ} {j N Nn : ℕ} (fA : IsFusible A) (gZ : EnxLimit.Grid Z j)
    (jN : j < N) (odd : Nn % 2 = 1) (eq : A = Z - (Nn:ℚ)/2^N) : N ≤ hmax A := by
  by_contra h
  have gA : EnxLimit.Grid A (N-1) := Splits.gridF fA (by omega)
  obtain ⟨M, hM⟩ := gSub (gUp gZ (show j ≤ N-1 by omega)) gA
  have e1 : Z - A = (Nn:ℚ)/2^N := by rw [eq]; ring
  rw [e1] at hM
  have hN : (2:ℚ)^N = 2^(N-1) * 2 := by rw [← pow_succ, show N - 1 + 1 = N by omega]
  rw [hN, div_eq_div_iff (by positivity) (by positivity)] at hM
  have p : (2:ℚ)^(N-1) ≠ 0 := by positivity
  have h2 : (Nn:ℚ) = 2 * M := by
    apply mul_right_cancel₀ p
    linear_combination hM
  have hz : (Nn:ℤ) = 2 * M := by exact_mod_cast h2
  omega

theorem bit_anti {i j : ℕ} (h : i ≤ j) : bit j ≤ bit i :=
  one_div_pow_le_one_div_pow_of_le (by norm_num) h

theorem bit_mul_pow (i m : ℕ) : bit i * (2^i * 2^m) = (2:ℚ)^m := by
  simp only [bit]
  field_simp

theorem bit_le_one (i : ℕ) : bit i ≤ 1 := by
  have := bit_anti (show 0 ≤ i by omega); simpa using this

theorem tail_lt {T N H : ℕ}
    (tail : (T = 0 ∧ N = H) ∨ (T % 2 = 1 ∧ H < N ∧ T < 2^(N-H))) :
    H ≤ N ∧ 0 ≤ (T:ℚ)/2^N ∧ (T:ℚ)/2^N < bit H ∧ T < 2^(N-H) := by
  rcases tail with ⟨rfl, rfl⟩ | ⟨_, lt, Tl⟩
  · exact ⟨le_rfl, by simp, by simp [bit_pos], by simp⟩
  · refine ⟨lt.le, by positivity, ?_, Tl⟩
    have e : (2:ℚ)^N = 2^H * 2^(N-H) := by rw [← pow_add, show H + (N - H) = N by omega]
    have Tq : (T:ℚ) < 2^(N-H) := by exact_mod_cast Tl
    rw [e, div_lt_iff₀ (by positivity), bit_mul_pow]
    exact Tq

/-- `(2^j a - T)/2^(H+j) = a/2^H - T/2^(H+j)`. -/
theorem deficit_rat {a T j H : ℕ} (le : T ≤ 2^j * a) :
    ((2^j * a - T : ℕ):ℚ)/2^(H+j) = (a:ℚ)/2^H - (T:ℚ)/2^(H+j) := by
  rw [Nat.cast_sub le]
  push_cast
  rw [pow_add]
  field_simp <;> ring

/-! ## Adding the ones of a tail -/

/-- Adding the ones of a terminating offset to an occupied point, most
significant first (below (3)). Before the one at
column `c` the current height is at least `c - 1`, so rounding the current
successor reaches the next point, and right-grid gain buys one height. -/
theorem climb {P x : ℚ} (ih : IH P) (x1 : 1 ≤ x) (fx : IsFusible x) {j : ℕ}
    (gx : EnxLimit.Grid x j) : ∀ (d T : ℕ), T < 2^d → (T = 0 ∨ j + d ≤ hmax x + pc T) →
    x + (T:ℚ)/2^(j+d) < P →
    IsFusible (x + (T:ℚ)/2^(j+d)) ∧ hmax x + pc T ≤ hmax (x + (T:ℚ)/2^(j+d)) := by
  intro d
  induction d with
  | zero =>
    intro T size _ _
    have : T = 0 := by simpa using size
    subst this
    simp [pc_zero, fx]
  | succ d rec =>
    intro T size cond yp
    rcases Nat.eq_zero_or_pos T with rfl | Tpos
    · simp [pc_zero, fx]
    have cond' : j + (d+1) ≤ hmax x + pc T := by
      rcases cond with h | h
      · omega
      · exact h
    obtain ⟨b, e, he, rfl⟩ : ∃ b e, e < 2 ∧ T = 2*b + e :=
      ⟨T/2, T%2, Nat.mod_lt _ (by norm_num), by omega⟩
    have bs : b < 2^d := by rw [pow_succ] at size; omega
    have pcT : pc (2*b + e) = pc b + e := by
      have := pc_split 1 b e (by simpa using he)
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
      · simpa [pc_zero] using this
      · simpa [pc_one] using this
    rw [pcT] at cond'
    obtain ⟨z, hzdef⟩ : ∃ z, z = x + (b:ℚ)/2^(j+d) := ⟨_, rfl⟩
    have gz : EnxLimit.Grid z (j+d) := by
      rw [hzdef]; exact gAdd (gUp gx (by omega)) ⟨(b:ℤ), by simp⟩
    have zx : x ≤ z := by rw [hzdef]; exact le_add_of_nonneg_right (by positivity)
    have yz : x + ((2*b+e : ℕ):ℚ)/2^(j+(d+1)) = z + (e:ℚ) * bit (j+d+1) := by
      rw [hzdef, show j+(d+1) = j+d+1 by omega]
      simp only [bit]
      push_cast
      rw [pow_succ]
      field_simp <;> ring
    rw [yz] at yp ⊢
    rw [pcT]
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul, add_zero] at yp ⊢
      have cb : b = 0 ∨ j + d ≤ hmax x + pc b := by
        rcases Nat.eq_zero_or_pos b with h | h
        · exact Or.inl h
        · right; omega
      have r := rec b bs cb (by rw [← hzdef]; exact yp)
      rw [← hzdef] at r
      exact r
    · simp only [Nat.cast_one, one_mul] at yp ⊢
      have cb : b = 0 ∨ j + d ≤ hmax x + pc b := by right; omega
      have zp : z < P := by linarith [bit_pos (j+d+1)]
      have r := rec b bs cb (by rw [← hzdef]; exact zp)
      rw [← hzdef] at r
      obtain ⟨fz, hz⟩ := r
      have fs := (succ_eq fz).1
      have gy : EnxLimit.Grid (z + bit (j+d+1)) (j+d+1) :=
        gAdd (gUp gz (by omega)) (gPow (j+d+1) (j+d+1) le_rfl)
      have gap_le : (1:ℚ)/2^(hmax z+1) ≤ bit (j+d+1) := bit_anti (by omega)
      have gpos : (0:ℚ) < 1/2^(hmax z+1) := by positivity
      have tk : StrictProof.tick (j+d+1) = bit (j+d+1) := rfl
      have fy : IsFusible (z + bit (j+d+1)) := by
        refine Shape.rounded fs gy (by linarith) ?_ ?_
        · rw [tk]; linarith
        · rw [tk]; linarith [bit_pos (j+d+1)]
      have last := aligned_height_gain ih fz (x1.trans zx) (j+d) gz fy yp
      exact ⟨fy, by omega⟩

/-! ## Inequality (3): the competing arm cannot outgrow the attaining operand -/

/-- If `Z` and `x + θ` form a split of
`P` (both below `P`, sum `2P-1`), every legal split at `P` has height at most
`t` (`t + 1 = h(P)`), and `θ`'s last column is at most `t`, then
`h(x) + cθ ≤ t`. -/
theorem theta_price {P x Z : ℚ} {j d T t : ℕ} (ih : IH P) (x1 : 1 ≤ x) (fx : IsFusible x)
    (gx : EnxLimit.Grid x j) (size : T < 2^d) (fZ : IsFusible Z) (zp : Z < P)
    (yp : x + (T:ℚ)/2^(j+d) < P) (sum : Z + (x + (T:ℚ)/2^(j+d)) = 2*P - 1)
    (att : t + 1 = hmax P) (deep : j + d ≤ t) : hmax x + pc T ≤ t := by
  by_contra h
  have c := climb ih x1 fx gx d T size
    (by rcases Nat.eq_zero_or_pos T with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (by omega)) yp
  have legal : |Z - (x + (T:ℚ)/2^(j+d))| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have lb := (Splits.fuse_lb fZ c.1 legal
    (show P = (Z + (x + (T:ℚ)/2^(j+d)) + 1)/2 by linarith)).2.2
  omega

/-! ## Calculation 1 -/

/-- Calculation 1 (inequality (2) there).
The moving roof `V = V_k` is exact omega with least depth `E ≤ k`, below `P`.
`A = V - a u + θ` is the attaining operand, `Z = S X_k` the competing arm and
`τ = b_{k+γ}` (`γ = h(X_k)+1-k`). Attainment and the exact-omega prices at `A`
and `V - τ` give `2γ ≤ s + λ`; with `s = H-k+1-pc a` and
`λ = H-k-1-⌊log₂ a⌋` this reads `2γ + pc a + ⌊log₂ a⌋ ≤ 2(H-k)`. -/
theorem calc1_bound {P V A Z : ℚ} {E k H N a T γ : ℕ} (ih : IH P) (v2 : 2 < V) (vp : V < P)
    (rank : ExactOmega V) (grid : LeastGrid V E) (Ek : E ≤ k)
    (aodd : a % 2 = 1) (a3 : 3 ≤ a) (asmall : a < 2^(H-k))
    (tail : (T = 0 ∧ N = H) ∨ (T % 2 = 1 ∧ H < N ∧ T < 2^(N-H)))
    (hA : A = V - (a:ℚ)/2^H + (T:ℚ)/2^N) (fA : IsFusible A) (att : hmax A + 1 = hmax P)
    (γ1 : 1 ≤ γ) (γH : k + γ ≤ H)
    (fZ : IsFusible Z) (zp : Z < P) (sum : Z + (V - bit (k+γ) + (T:ℚ)/2^N) = 2*P - 1) :
    2*γ + pc a + Nat.log 2 a ≤ 2*(H-k) := by
  obtain ⟨HN, θ0, θH, Tl⟩ := tail_lt tail
  have tail' : (T = 0 ∧ N - H = 0) ∨ (T % 2 = 1 ∧ 0 < N - H ∧ T < 2^(N - H)) := by
    rcases tail with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  obtain ⟨le, nodd, npc, nlog⟩ := deficit_numerator aodd tail'
  obtain ⟨nlog, n3⟩ := nlog a3
  have hdef : ((2^(N-H) * a - T : ℕ):ℚ)/2^N = (a:ℚ)/2^H - (T:ℚ)/2^N := by
    have := deficit_rat (H := H) le
    rwa [show H + (N - H) = N by omega] at this
  generalize hNn : 2^(N-H) * a - T = Nn at nodd npc nlog n3 hdef
  have hA' : A = V - (Nn:ℚ)/2^N := by rw [hA, hdef]; ring
  have kH : k < H := by
    by_contra h'
    have : H - k = 0 := by omega
    rw [this, pow_zero] at asmall; omega
  have aq : (a:ℚ)/2^H < bit k := by
    have e : (2:ℚ)^H = 2^k * 2^(H-k) := by rw [← pow_add, show k + (H - k) = H by omega]
    have aq' : (a:ℚ) < 2^(H-k) := by exact_mod_cast asmall
    rw [e, div_lt_iff₀ (by positivity), bit_mul_pow]
    exact aq'
  have inside : (Nn:ℚ)/2^N < bit E := by
    rw [hdef]; linarith [bit_anti Ek]
  have price := exact_omega_cell_height ih v2 vp rank grid (show E < N by omega) nodd n3 inside
    (hA' ▸ fA)
  rw [← hA'] at price
  obtain ⟨fx, tick⟩ := earlier_exact_omega_one_tick_height ih v2 vp rank grid
    (show E < k+γ by omega)
  have deep : N ≤ hmax A := depth_le_height fA grid.1 (by omega) nodd hA'
  have x1 : 1 ≤ V - bit (k+γ) := by linarith [bit_le_one (k+γ)]
  have gx : EnxLimit.Grid (V - bit (k+γ)) (k+γ) :=
    gSub (gUp grid.1 (by omega)) (gPow (k+γ) (k+γ) le_rfl)
  have dsize : T < 2^(N-(k+γ)) :=
    lt_of_lt_of_le Tl (Nat.pow_le_pow_right (by norm_num) (by omega))
  have expo : (T:ℚ)/2^N = (T:ℚ)/2^((k+γ)+(N-(k+γ))) := by
    rw [show (k+γ)+(N-(k+γ)) = N by omega]
  have θτ : (T:ℚ)/2^N < bit (k+γ) := lt_of_lt_of_le θH (bit_anti γH)
  have yp : V - bit (k+γ) + (T:ℚ)/2^((k+γ)+(N-(k+γ))) < P := by rw [← expo]; linarith
  have three := theta_price ih x1 fx gx dsize fZ zp yp (by rw [← expo]; exact sum) att
    (by omega)
  omega

/-- Calculation 1 excludes the transition: with the stationary finite roof on
`B` (`γ = s = pc a'`, "the finite roof on B gives γ=s"), (2) is
impossible since `λ ≤ s - 1`. -/
theorem calc1_impossible {P V A Z : ℚ} {E k H N a a' T γ : ℕ} (ih : IH P) (v2 : 2 < V)
    (vp : V < P) (rank : ExactOmega V) (grid : LeastGrid V E) (Ek : E ≤ k)
    (aodd : a % 2 = 1) (a3 : 3 ≤ a) (comp : a + a' = 2^(H-k))
    (tail : (T = 0 ∧ N = H) ∨ (T % 2 = 1 ∧ H < N ∧ T < 2^(N-H)))
    (hA : A = V - (a:ℚ)/2^H + (T:ℚ)/2^N) (fA : IsFusible A) (att : hmax A + 1 = hmax P)
    (γs : γ = pc a') (γ1 : 1 ≤ γ) (γH : k + γ ≤ H)
    (fZ : IsFusible Z) (zp : Z < P) (sum : Z + (V - bit (k+γ) + (T:ℚ)/2^N) = 2*P - 1) :
    False := by
  have a'pos : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · subst h; simp [pc_zero] at γs; omega
    · exact h
  have asmall : a < 2^(H-k) := by omega
  have b := calc1_bound ih v2 vp rank grid Ek aodd a3 asmall tail hA fA att γ1 γH fZ zp sum
  have w := complementary_odd_numerator_weight aodd comp
  have l := pc_le_log_succ (show a ≠ 0 by omega)
  omega

/-! ## Calculation 2 -/

/-- The finite roof on `B` gives `γ = s` (calculation 1): `U_k = X + ω` finite and at
most `P`, `X ≥ 2` occupied on grid `k`, `B = U_k - a' u` occupied of height
`H` with `a'` odd, `a' u < ω`. Then `h(X) ≥ k` and `h(X) + 1 - k = pc a'`. -/
theorem finite_roof_gamma {P X B : ℚ} {k H a' n : ℕ} (ih : IH P) (x2 : 2 ≤ X)
    (fX : IsFusible X) (gX : EnxLimit.Grid X k) (top : X + bit k ≤ P)
    (fin : ¬ HasLeftRank n (X + bit k)) (a'odd : a' % 2 = 1) (a'lt : a' < 2^(H-k))
    (hB : B = X + bit k - (a':ℚ)/2^H) (fB : IsFusible B) (hgt : hmax B = H) :
    k ≤ hmax X ∧ hmax X + 1 = k + pc a' := by
  have kH : k < H := by
    by_contra h'
    have : H - k = 0 := by omega
    rw [this, pow_zero] at a'lt; omega
  have small : (a':ℚ)/2^H < bit k := by
    have e : (2:ℚ)^H = 2^k * 2^(H-k) := by rw [← pow_add, show k + (H - k) = H by omega]
    have c : (a':ℚ) < 2^(H-k) := by exact_mod_cast a'lt
    rw [e, div_lt_iff₀ (by positivity), bit_mul_pow]; exact c
  have pos : 0 < (a':ℚ)/2^H := by
    have : (0:ℚ) < a' := by exact_mod_cast (show 0 < a' by omega)
    positivity
  have xB : X < B := by rw [hB]; linarith
  have Bu : B < X + bit k := by rw [hB]; linarith
  have kX : k ≤ hmax X := by
    by_contra h'
    apply (succ_eq fX).2 B fB
    have hb : bit k ≤ 1/2^(hmax X+1) := bit_anti (show hmax X + 1 ≤ k by omega)
    exact ⟨xB, by linarith⟩
  obtain ⟨m, M, _, Modd, _, eqM, _, hM, _⟩ :=
    finite_roof_cell_operand ih x2 fX gX top (show hmax X = k + (hmax X - k) by omega) fin
      fB xB Bu
  obtain ⟨rfl, rfl⟩ := odd_dyadic_unique Modd a'odd
    (show (M:ℚ)/2^m = (a':ℚ)/2^H by rw [← eqM, hB]; ring)
  exact ⟨kX, by omega⟩

/-- Calculation 1 assembled on the data: at width
`ω = b_k` the F roof `V = V_k` moves and is exact omega (least depth `E ≤ k`,
below `P`), the B roof `U_k = X + ω` is finite and at most `P`, `B = X + a u`
is the successor operand of height `H` below `P` (`a ≥ 3` odd, `a + a' = q_ω`),
and `A = V - a u + θ` is the attaining operand with `A + B = 2P - 1`. The
competing split `S X, V - τ + θ` contradicts attainment. -/
theorem calc1_transition {P V X A B : ℚ} {E k H N a a' T n : ℕ} (ih : IH P) (v2 : 2 < V)
    (vp : V < P) (rank : ExactOmega V) (grid : LeastGrid V E) (Ek : E ≤ k)
    (aodd : a % 2 = 1) (a3 : 3 ≤ a) (comp : a + a' = 2^(H-k))
    (x2 : 2 ≤ X) (fX : IsFusible X) (gX : EnxLimit.Grid X k) (top : X + bit k ≤ P)
    (fin : ¬ HasLeftRank n (X + bit k))
    (hB : B = X + (a:ℚ)/2^H) (fB : IsFusible B) (hgt : hmax B = H) (bp : B < P)
    (tail : (T = 0 ∧ N = H) ∨ (T % 2 = 1 ∧ H < N ∧ T < 2^(N-H)))
    (hA : A = V - (a:ℚ)/2^H + (T:ℚ)/2^N) (fA : IsFusible A) (att : hmax A + 1 = hmax P)
    (sum : A + B = 2*P - 1) : False := by
  have kH : k < H := by
    by_contra h'
    have : H - k = 0 := by omega
    rw [this, pow_zero] at comp; omega
  have a'odd : a' % 2 = 1 := by
    have : 2^(H-k) = 2 * 2^(H-k-1) := by
      rw [← pow_succ', show H - k - 1 + 1 = H - k by omega]
    omega
  have sumq : (a:ℚ)/2^H + (a':ℚ)/2^H = bit k := by
    have eH : (2:ℚ)^H = 2^k * 2^(H-k) := by rw [← pow_add, show k + (H - k) = H by omega]
    rw [← add_div, eH]
    have : (a:ℚ) + a' = 2^(H-k) := by exact_mod_cast comp
    rw [this]; simp only [bit]; field_simp <;> ring
  obtain ⟨kX, γs⟩ := finite_roof_gamma ih x2 fX gX top fin a'odd (by omega)
    (by rw [hB]; linarith) fB hgt
  -- the competing arm S X = X + b_{k+γ}
  have apos : (0:ℚ) < a/2^H := by
    have : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    positivity
  have a'pos : (0:ℚ) < a'/2^H := by
    have : (0:ℚ) < a' := by exact_mod_cast (show 0 < a' by omega)
    positivity
  have xB : X < B := by rw [hB]; linarith
  have gain := right_grid_gain ih (by linarith) gX fB xB (by rw [hB]; linarith) bp
  have fZ := (succ_eq fX).1
  have ZB : X + 1/2^(hmax X+1) ≤ B := by
    by_contra h'
    exact (succ_eq fX).2 B fB ⟨xB, lt_of_not_ge h'⟩
  have eγ : k + (hmax X + 1 - k) = hmax X + 1 := by omega
  refine calc1_impossible (γ := hmax X + 1 - k) (Z := X + 1/2^(hmax X+1)) ih v2 vp rank grid Ek
    aodd a3 comp tail hA fA att (by omega) (by omega) (by omega) fZ (by linarith) ?_
  rw [eγ]
  have : (bit (hmax X + 1) : ℚ) = 1/2^(hmax X+1) := rfl
  rw [this]
  linarith

/-- The height bookkeeping of calculation 2: the second arm outgrows `t`. -/
theorem calc2_arith {tA hU hx2 hY pcNn pcT pca pca' pcT0 pcR N H k E c i0 : ℕ}
    (tick2 : hx2 + 2 = hU + 2*(c+1-E)) (priceU : H + pca' + (H-k-1) + 2 = hU + 2*(H-E))
    (hM : tA + pcNn = N + (hY - k) + 1) (npc : pcNn + pcT = pca + (N-H))
    (weight : pca + pca' = H-k+1) (pcT_ : pcT = pcT0 + pcR) (G : pcT0 = i0)
    (hc : hY + i0 = c) (kY : k ≤ hY) (Ek : E ≤ k) (kH : k + 2 ≤ H) (HN : H ≤ N) :
    tA + 1 ≤ hx2 + pcR := by
  omega

set_option maxHeartbeats 1600000 in
/-- Calculation 2 (the reversed price calculation).
The g roof `U = X_k + ω` moves: it is exact omega with least depth `E ≤ k`,
below `P`. The F roof `V_k = Y + ω` is finite (`¬HasLeftRank n`) and at most
`P`, with `Y ≥ 2` occupied on grid `k`. `B = U - a' u` is the successor operand
of height `H`, `A = V_k - a u + θ` the attaining operand (`a < q_ω/2`), and
`A + B = 2P - 1`. Then attainment fails. -/
theorem calc2_impossible {P U Y A B : ℚ} {E k H N a a' T n : ℕ} (ih : IH P)
    (u2 : 2 < U) (up : U < P) (rank : ExactOmega U) (grid : LeastGrid U E) (Ek : E ≤ k)
    (aodd : a % 2 = 1) (comp : a + a' = 2^(H-k)) (ahalf : a < 2^(H-k-1))
    (hB : B = U - (a':ℚ)/2^H) (fB : IsFusible B) (hgt : hmax B = H)
    (y2 : 2 ≤ Y) (fY : IsFusible Y) (gY : EnxLimit.Grid Y k)
    (top : Y + bit k ≤ P) (finite : ¬ HasLeftRank n (Y + bit k))
    (tail : (T = 0 ∧ N = H) ∨ (T % 2 = 1 ∧ H < N ∧ T < 2^(N-H)))
    (hA : A = Y + bit k - (a:ℚ)/2^H + (T:ℚ)/2^N) (fA : IsFusible A) (ap : A < P)
    (att : hmax A + 1 = hmax P) (sum : A + B = 2*P - 1) : False := by
  obtain ⟨HN, θ0, θH, Tl⟩ := tail_lt tail
  -- shape of the offsets
  have hk : 1 ≤ H - k - 1 := by
    by_contra h'
    have : H - k - 1 = 0 := by omega
    rw [this, pow_zero] at ahalf; omega
  have pw : 2^(H-k) = 2 * 2^(H-k-1) := by rw [← pow_succ', show H - k - 1 + 1 = H - k by omega]
  have hk2 : 2 ≤ 2^(H-k-1) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(H-k-1) := Nat.pow_le_pow_right (by norm_num) hk
  have a'odd : a' % 2 = 1 := by omega
  have a'3 : 3 ≤ a' := by omega
  have a'log : Nat.log 2 a' = H - k - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [show H-k-1+1 = H-k by omega]; omega)
  have weight := complementary_odd_numerator_weight aodd comp
  have eH : (2:ℚ)^H = 2^k * 2^(H-k) := by rw [← pow_add, show k + (H - k) = H by omega]
  have sumq : (a:ℚ)/2^H + (a':ℚ)/2^H = bit k := by
    rw [← add_div, eH]
    have : (a:ℚ) + a' = 2^(H-k) := by exact_mod_cast comp
    rw [this]; simp only [bit]; field_simp <;> ring
  have a'big : bit (k+1) < (a':ℚ)/2^H := by
    have c : (2:ℚ)^(H-k-1) < a' := by exact_mod_cast (show 2^(H-k-1) < a' by omega)
    have e : (2:ℚ)^H = 2^(k+1) * 2^(H-k-1) := by
      rw [← pow_add, show k + 1 + (H - k - 1) = H by omega]
    rw [e, lt_div_iff₀ (by positivity), bit_mul_pow]; exact c
  have apos : 0 < (a:ℚ)/2^H := by
    have : (0:ℚ) < a := by exact_mod_cast (show 0 < a by omega)
    positivity
  -- the deficit numerator of A
  have tail' : (T = 0 ∧ N - H = 0) ∨ (T % 2 = 1 ∧ 0 < N - H ∧ T < 2^(N - H)) := by
    rcases tail with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  obtain ⟨le, nodd, npc, -⟩ := deficit_numerator aodd tail'
  have hdef : ((2^(N-H) * a - T : ℕ):ℚ)/2^N = (a:ℚ)/2^H - (T:ℚ)/2^N := by
    have := deficit_rat (H := H) le
    rwa [show H + (N - H) = N by omega] at this
  generalize hNn : 2^(N-H) * a - T = Nn at nodd npc hdef
  have npos : 0 < (Nn:ℚ)/2^N := by
    have : (0:ℚ) < Nn := by exact_mod_cast (show 0 < Nn by omega)
    positivity
  have hA' : A = (Y + bit k) - (Nn:ℚ)/2^N := by rw [hA, hdef]; ring
  have bk1 := bit_pos (k+1)
  have yA : Y < A := by rw [hA']; linarith
  have Ay : A < Y + bit k := by rw [hA']; linarith
  -- J ≥ 1: no occupied point lies strictly inside the successor gap of Y
  have kY : k ≤ hmax Y := by
    by_contra h'
    apply (succ_eq fY).2 A fA
    refine ⟨yA, lt_of_lt_of_le Ay ?_⟩
    have hb : bit k ≤ 1/2^(hmax Y+1) := bit_anti (show hmax Y + 1 ≤ k by omega)
    linarith
  -- finite roof law at V_k (t = h(Y)+s+cθ)
  obtain ⟨m, M, km, Modd, _, eqM, _, hM, _⟩ :=
    finite_roof_cell_operand ih y2 fY gY top (show hmax Y = k + (hmax Y - k) by omega) finite
      fA yA Ay
  have same := odd_dyadic_unique Modd nodd
    (show (M:ℚ)/2^m = (Nn:ℚ)/2^N by rw [← eqM, hA']; ring)
  obtain ⟨hmN, hMN⟩ := same
  rw [hmN, hMN] at hM
  -- exact omega at U (H = h(U)+2(k−ν(U))+pc(a)−2)
  have inside : (a':ℚ)/2^H < bit E := by
    have : (a':ℚ)/2^H < bit k := by linarith
    linarith [bit_anti Ek]
  have priceU := exact_omega_cell_height ih u2 up rank grid (show E < H by omega) a'odd a'3
    inside (hB ▸ fB)
  rw [← hB, hgt, a'log] at priceU
  have deep : N ≤ hmax A :=
    depth_le_height fA (gAdd gY (gPow k k le_rfl)) (show k < N by omega) nodd hA'
  -- choose the prefix of θ: least i with at most i ones through column h(Y)+i+1
  classical
  let F : ℕ → ℕ := fun i => pc (T / 2^(N - (hmax Y + i + 1)))
  have ex : ∃ i, F i ≤ i := ⟨pc T, pc_div_le _ _⟩
  obtain ⟨i0, spec, minimal⟩ : ∃ i0, F i0 ≤ i0 ∧ ∀ i < i0, ¬ F i ≤ i :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have Gc : pc (T / 2^(N - (hmax Y + i0))) = i0 ∧ F i0 = i0 := by
    have mono : pc (T / 2^(N - (hmax Y + i0))) ≤ F i0 := pc_div_anti T (by omega)
    rcases Nat.eq_zero_or_pos i0 with h0 | h0
    · omega
    · have before := minimal (i0-1) (by omega)
      have e : F (i0-1) = pc (T / 2^(N - (hmax Y + i0))) := by
        show pc (T / 2^(N - (hmax Y + (i0-1) + 1))) = _
        rw [show hmax Y + (i0-1) + 1 = hmax Y + i0 by omega]
      omega
  obtain ⟨G, Fi⟩ := Gc
  have Fi' : pc (T / 2^(N - (hmax Y + i0 + 1))) = i0 := Fi
  clear Fi minimal spec ex F
  -- split T at column c = h(Y)+i0
  generalize hc : hmax Y + i0 = c at G Fi'
  generalize he : N - c = e at G
  have Tsplit : T = 2^e * (T / 2^e) + T % 2^e := (Nat.div_add_mod T (2^e)).symm
  have pcT : pc T = pc (T / 2^e) + pc (T % 2^e) := by
    have := pc_split e (T / 2^e) (T % 2^e) (Nat.mod_lt _ (by positivity))
    rw [← Tsplit] at this; exact this
  generalize hT0 : T / 2^e = T0 at Tsplit pcT G
  generalize hR : T % 2^e = R at Tsplit pcT
  have Rsmall : R = 0 ∨ (1 ≤ e ∧ R < 2^(e-1)) := by
    rcases Nat.eq_zero_or_pos e with e0 | e0
    · left; rw [← hR, e0, pow_zero, Nat.mod_one]
    · right
      refine ⟨e0, ?_⟩
      have ms : T % 2^(e-1+1) = T % 2^(e-1) + 2^(e-1) * ((T / 2^(e-1)) % 2) := Nat.mod_pow_succ
      rw [show e-1+1 = e by omega] at ms
      have half : T / 2^(e-1) / 2 = T0 := by
        rw [← hT0, Nat.div_div_eq_div_mul, ← pow_succ, show e - 1 + 1 = e by omega]
      have pz : pc (T / 2^(e-1)) = pc T0 + (T / 2^(e-1)) % 2 := by
        rw [pc_rec (T / 2^(e-1)), half]
      have Fe : pc (T / 2^(e-1)) = i0 := by
        rw [show e - 1 = N - (c + 1) by omega]; exact Fi'
      have bit0 : (T / 2^(e-1)) % 2 = 0 := by omega
      rw [bit0, mul_zero, add_zero] at ms
      rw [← hR, ms]
      exact Nat.mod_lt _ (by positivity)
  have ccN : N - e ≤ N := by omega
  have kcc : k ≤ N - e := by omega
  have θsplit : (T:ℚ)/2^N = (T0:ℚ)/2^(N-e) + (R:ℚ)/2^N := by
    have en : (2:ℚ)^N = 2^(N-e) * 2^e := by rw [← pow_add, show N - e + e = N by omega]
    have Tq : (T:ℚ) = 2^e * T0 + R := by exact_mod_cast Tsplit
    rw [Tq, en]; field_simp <;> ring
  have R0 : 0 ≤ (R:ℚ)/2^N := by positivity
  have T00 : 0 ≤ (T0:ℚ)/2^(N-e) := by positivity
  have Rρ : (R:ℚ)/2^N < bit (c+1) := by
    rcases Rsmall with h | ⟨e1, h⟩
    · rw [h]; simp [bit_pos]
    · have en : (2:ℚ)^N = 2^(c+1) * 2^(e-1) := by
        rw [← pow_add, show c + 1 + (e - 1) = N by omega]
      have Rq : (R:ℚ) < 2^(e-1) := by exact_mod_cast h
      rw [en, div_lt_iff₀ (by positivity), bit_mul_pow]; exact Rq
  -- first arm: Y + θ0, then round its successor to Y + θ0 + ρ
  have Tk : T < 2^(N-k) := lt_of_lt_of_le Tl (Nat.pow_le_pow_right (by norm_num) (by omega))
  have T0s : T0 < 2^((N-e)-k) := by
    rw [← hT0, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show N - e - k + e = N - k by omega]
    exact Tk
  have expo1 : (T0:ℚ)/2^(N-e) = (T0:ℚ)/2^(k + ((N-e)-k)) := by
    rw [show k + (N - e - k) = N - e by omega]
  have Ylt : Y + (T0:ℚ)/2^(k+((N-e)-k)) < P := by rw [← expo1]; linarith
  obtain ⟨fX1, hX1⟩ := climb ih (by linarith) fY gY ((N-e)-k) T0 T0s
    (by rcases Nat.eq_zero_or_pos T0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (by omega)) Ylt
  rw [← expo1] at fX1 hX1
  generalize hX1def : Y + (T0:ℚ)/2^(N-e) = X1 at fX1 hX1
  have gX1 : EnxLimit.Grid X1 (N-e) := by
    rw [← hX1def]; exact gAdd (gUp gY kcc) ⟨(T0:ℤ), by simp⟩
  have gW1 : EnxLimit.Grid (X1 + bit (c+1)) (c+1) :=
    gAdd (gUp gX1 (by omega)) (gPow (c+1) (c+1) le_rfl)
  have gapX1 : (1:ℚ)/2^(hmax X1+1) ≤ bit (c+1) := bit_anti (by omega)
  have gposX1 : (0:ℚ) < 1/2^(hmax X1+1) := by positivity
  have tk : StrictProof.tick (c+1) = bit (c+1) := rfl
  have X1pos : 0 ≤ X1 := by rw [← hX1def]; linarith
  have fW1 : IsFusible (X1 + bit (c+1)) := by
    refine Shape.rounded (succ_eq fX1).1 gW1 (by linarith [bit_pos (c+1)]) ?_ ?_
    · rw [tk]; linarith
    · rw [tk]; linarith [bit_pos (c+1)]
  -- second arm: U − ρ, then add the rest of θ
  obtain ⟨fx2, tick2⟩ := earlier_exact_omega_one_tick_height ih u2 up rank grid
    (show E < c+1 by omega)
  have gx2 : EnxLimit.Grid (U - bit (c+1)) (c+1) :=
    gSub (gUp grid.1 (by omega)) (gPow (c+1) (c+1) le_rfl)
  have x21 : 1 ≤ U - bit (c+1) := by linarith [bit_le_one (c+1)]
  have Rs : R < 2^(N-(c+1)) := by
    rcases Rsmall with h | ⟨e1, h⟩
    · rw [h]; positivity
    · rw [show N-(c+1) = e-1 by omega]; exact h
  have expo2 : (R:ℚ)/2^N = (R:ℚ)/2^((c+1)+(N-(c+1))) := by
    rcases Rsmall with h | ⟨e1, _⟩
    · rw [h]; simp
    · rw [show (c+1)+(N-(c+1)) = N by omega]
  have W₂lt : U - bit (c+1) + (R:ℚ)/2^((c+1)+(N-(c+1))) < P := by
    rw [← expo2]; linarith
  have key := calc2_arith tick2 priceU hM npc weight pcT G hc kY Ek (by omega) HN
  have climbcond : R = 0 ∨ (c+1) + (N-(c+1)) ≤ hmax (U - bit (c+1)) + pc R := by
    rcases Rsmall with h | ⟨e1, _⟩
    · exact Or.inl h
    · right
      have : (c+1) + (N-(c+1)) = N := by omega
      rw [this]; omega
  obtain ⟨fW2, hW2⟩ := climb ih x21 fx2 gx2 (N-(c+1)) R Rs climbcond W₂lt
  rw [← expo2] at fW2 hW2
  -- the competing split of P
  have W₁lt : X1 + bit (c+1) < P := by
    have : bit (c+1) ≤ bit (k+1) := bit_anti (by omega)
    rw [← hX1def]; linarith
  have total : (X1 + bit (c+1)) + (U - bit (c+1) + (R:ℚ)/2^N) = 2*P - 1 := by
    rw [← hX1def]; linarith
  have legal : |(X1 + bit (c+1)) - (U - bit (c+1) + (R:ℚ)/2^N)| < 1 :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have lb := (Splits.fuse_lb fW1 fW2 legal
    (show P = ((X1 + bit (c+1)) + (U - bit (c+1) + (R:ℚ)/2^N) + 1)/2 by linarith)).2.2
  omega

/-! ## (4): weights at the last infinite g roof -/

/-- First and third identities:
at the last infinite g roof `U = X + w` (`w = b_l`, `U` exact omega of least
depth `E ≤ l`, below `P`) with `g = B = U - a' u` in the lower half
(`2^(H-l-1) < a' < 2^(H-l)`, `a'` odd, `h(B) = H`) and finite midpoint
`X + w/2 ≤ P`, the exact formula for g and the finite-roof law give
`s = h(U) + l - 2E - 1` and `h(X) = l + s - 1`, with `s = pc a'`. -/
theorem last_scale_weights {P U X B : ℚ} {E l H a' n : ℕ} (ih : IH P)
    (u2 : 2 < U) (up : U < P) (rank : ExactOmega U) (grid : LeastGrid U E) (El : E ≤ l)
    (a'odd : a' % 2 = 1) (lower : 2^(H-l-1) < a') (a'lt : a' < 2^(H-l))
    (hB : B = U - (a':ℚ)/2^H) (fB : IsFusible B) (hgt : hmax B = H)
    (hU : U = X + bit l) (x2 : 2 ≤ X) (fX : IsFusible X) (gX : EnxLimit.Grid X l)
    (midP : X + bit (l+1) ≤ P) (mid : ¬ HasLeftRank n (X + bit (l+1))) :
    pc a' + 2*E + 1 = hmax U + l ∧ hmax X + 1 = l + pc a' := by
  have hk : 1 ≤ H - l - 1 := by
    by_contra h'
    have h0 : H - l - 1 = 0 := by omega
    rw [h0, pow_zero] at lower
    have t : 2^(H-l) ≤ 2 :=
      calc 2^(H-l) ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    omega
  have pw : 2^(H-l) = 2 * 2^(H-l-1) := by rw [← pow_succ', show H - l - 1 + 1 = H - l by omega]
  have hk2 : 2 ≤ 2^(H-l-1) := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^(H-l-1) := Nat.pow_le_pow_right (by norm_num) hk
  have a'3 : 3 ≤ a' := by omega
  have a'log : Nat.log 2 a' = H - l - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [show H-l-1+1 = H-l by omega]; omega)
  have eH : (2:ℚ)^H = 2^l * 2^(H-l) := by rw [← pow_add, show l + (H - l) = H by omega]
  have small : (a':ℚ)/2^H < bit l := by
    have c : (a':ℚ) < 2^(H-l) := by exact_mod_cast a'lt
    rw [eH, div_lt_iff₀ (by positivity), bit_mul_pow]; exact c
  have big : bit (l+1) < (a':ℚ)/2^H := by
    have c : (2:ℚ)^(H-l-1) < a' := by exact_mod_cast lower
    have e : (2:ℚ)^H = 2^(l+1) * 2^(H-l-1) := by
      rw [← pow_add, show l + 1 + (H - l - 1) = H by omega]
    rw [e, lt_div_iff₀ (by positivity), bit_mul_pow]; exact c
  have inside : (a':ℚ)/2^H < bit E := lt_of_lt_of_le small (bit_anti El)
  have priceU := exact_omega_cell_height ih u2 up rank grid (show E < H by omega) a'odd a'3
    inside (hB ▸ fB)
  rw [← hB, hgt, a'log] at priceU
  refine ⟨by omega, ?_⟩
  -- the finite midpoint
  have half : bit (l+1) * 2 = bit l := by simp only [bit]; rw [pow_succ]; field_simp
  have xB : X < B := by rw [hB, hU]; linarith
  have Bm : B < X + bit (l+1) := by rw [hB, hU]; linarith
  have lX : l + 1 ≤ hmax X := by
    by_contra h'
    apply (succ_eq fX).2 B fB
    have hb : bit (l+1) ≤ 1/2^(hmax X+1) := bit_anti (show hmax X + 1 ≤ l + 1 by omega)
    exact ⟨xB, by linarith⟩
  obtain ⟨m, M, _, Modd, _, eqM, _, hM, _⟩ :=
    finite_roof_cell_operand ih x2 fX (gUp gX (show l ≤ l+1 by omega)) midP
      (show hmax X = (l+1) + (hmax X - (l+1)) by omega) mid fB xB Bm
  have hd : a' = 2^(H-l-1) * 1 + (a' - 2^(H-l-1)) := by omega
  have dodd : (a' - 2^(H-l-1)) % 2 = 1 := by
    obtain ⟨p2, hp2⟩ : ∃ p2, 2^(H-l-1) = 2*p2 :=
      ⟨2^(H-l-2), by rw [← pow_succ', show H-l-2+1 = H-l-1 by omega]⟩
    rw [hp2] at lower ⊢
    omega
  have dlt : a' - 2^(H-l-1) < 2^(H-l-1) := by
    generalize 2^(H-l-1) = p at pw lower ⊢
    omega
  have pcs := pc_split (H-l-1) 1 (a' - 2^(H-l-1)) dlt
  rw [← hd, pc_one] at pcs
  have defq : X + bit (l+1) - B = ((a' - 2^(H-l-1) : ℕ):ℚ)/2^H := by
    rw [Nat.cast_sub lower.le]
    have e : (2:ℚ)^H = 2^(l+1) * 2^(H-l-1) := by
      rw [← pow_add, show l + 1 + (H - l - 1) = H by omega]
    have hb1 : bit (l+1) = (2:ℚ)^(H-l-1)/2^H := by rw [e]; simp only [bit]; field_simp
    rw [hB, hU, ← half, hb1]; push_cast; ring
  obtain ⟨rfl, rfl⟩ := odd_dyadic_unique Modd dodd
    (show (M:ℚ)/2^m = ((a' - 2^(H-l-1) : ℕ):ℚ)/2^H by rw [← eqM, defq])
  omega

/-! ## the arithmetic of the Big counts -/

/-- The numeric steps only: the first
count `C(M+3,3) ≥ 14M`, the exponential bound `13^(M-1) ≥ (2^15+1)(M-2)`, and
the comparison of the right side of (6) with the third count under the guard
`l ≤ 5M-12`. The counts themselves are not formalized here. -/
theorem big_numerics {M l : ℕ} (hM : 6 ≤ M) (l2 : 2 ≤ l) (guard : l ≤ 5*M - 12) :
    14*M ≤ Nat.choose (M+3) 3 ∧ (2^15+1)*(M-2) ≤ 13^(M-1) ∧
      2^l*(3*l+5) + 2^(3*l) ≤ 2^(3*l+1) ∧ 2^(3*l+1) < 2^(15*(M-2)) ∧
      2^(6*M+1) ≤ 2^(15*(M-2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear guard
    induction M, hM using Nat.le_induction with
    | base => decide
    | succ M hM rec =>
      have step : Nat.choose (M+1+3) 3 = Nat.choose (M+3) 2 + Nat.choose (M+3) 3 :=
        Nat.choose_succ_succ' (M+3) 2
      have two : Nat.choose 9 2 ≤ Nat.choose (M+3) 2 := Nat.choose_le_choose 2 (by omega)
      have nine : Nat.choose 9 2 = 36 := by decide
      omega
  · clear guard
    obtain ⟨K, rfl⟩ : ∃ K, M = K + 6 := ⟨M - 6, by omega⟩
    clear hM
    rw [show K + 6 - 2 = K + 4 by omega, show K + 6 - 1 = K + 5 by omega,
      show (2:ℕ)^15 + 1 = 32769 by norm_num]
    induction K with
    | zero => norm_num
    | succ K rec =>
      rw [show K + 1 + 5 = (K + 5) + 1 by omega, pow_succ]
      omega
  · have core : ∀ l, 2 ≤ l → 3*l + 5 ≤ 2^(2*l) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => decide
      | succ l hl rec =>
        rw [show 2*(l+1) = 2*l + 1 + 1 by omega, pow_succ, pow_succ]
        omega
    have c := Nat.mul_le_mul_left (2^l) (core l l2)
    rw [← pow_add, show l + 2*l = 3*l by omega] at c
    rw [pow_succ]
    omega
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ## coarse mates: the count comparison at the stop -/

/-- One column coarser loses at most one count; one column finer loses none. -/
theorem cnt_shift (E : ℚ) (i : ℤ) : ∀ k : ℕ, cnt E i ≤ cnt E (i + k) + k := by
  intro k
  induction k with
  | zero => simp
  | succ k rec =>
    have h := cnt_succ E (i + k)
    push_cast
    rw [show i + (k + 1 : ℤ) = i + k + 1 by ring]
    have : (⌈E / (2:ℚ) ^ (i + k)⌉ - 1).toNat % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    omega

theorem cnt_finer (E : ℚ) (i : ℤ) : cnt E i ≤ cnt E (i - 1) := by
  have h := cnt_succ E (i - 1)
  rw [show i - 1 + 1 = i by ring] at h
  omega

/-- "Coarse mates": the count comparison at the
stop of the MonP walk. With `d = m/2^n`, `0 < e ≤ d` and `B₀` an odd multiple
of `d` with `B₀ + e > 0`, the scaled source deficit `(B₀+e)/(2^j m)` beats the
target count `c_i(e/m) - j` (after the walk's `j` losses) at column `i - 1`,
whenever the target count is positive. This is `GapA2Words.Pw` for the
deficits at the stop when the target counts are `max(c_i(e/m) - j, 0)`. -/
theorem coarse_stop_count {m e B₀ : ℚ} {n j : ℕ} {q : ℤ} (hm : 0 < m) (he : 0 < e)
    (ed : e ≤ m / 2^n) (hB : B₀ = m / 2^n * (2*q+1)) (pos : 0 < B₀ + e) (i : ℤ)
    (live : j < cnt (e/m) i) : cnt (e/m) i - j + 1 ≤ cnt ((B₀+e)/(2^j*m)) (i-1) := by
  have dpos : 0 < m / 2^n := by positivity
  have mne : m ≠ 0 := hm.ne'
  -- B₀ is a positive odd multiple of d
  have q0 : 0 ≤ q := by
    by_contra h
    have : (2*q+1 : ℚ) ≤ -1 := by
      have : 2*q+1 ≤ -1 := by omega
      exact_mod_cast this
    nlinarith
  -- the target column is left of the d column
  have big : (2:ℚ)^i < e/m := by
    by_contra h
    have := cnt_small (div_pos he hm) (not_lt.mp h)
    omega
  have dm : m / 2^n / m = (2:ℚ)^(-(n:ℤ)) := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have iK : i < -(n:ℤ) := by
    have h1 : e/m ≤ (2:ℚ)^(-(n:ℤ)) := by rw [← dm]; exact div_le_div_of_nonneg_right ed hm.le
    have h2 : (2:ℚ)^i < 2^(-(n:ℤ)) := lt_of_lt_of_le big h1
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp h2
  obtain ⟨K, hK, K1⟩ : ∃ K : ℕ, (K:ℤ) = -(n:ℤ) - i ∧ 1 ≤ K := ⟨(-(n:ℤ) - i).toNat, by omega, by omega⟩
  have pi : (0:ℚ) < 2^i := zpow_pos (by norm_num) i
  have pne : (2:ℚ)^i ≠ 0 := pi.ne'
  have scaleK : m / 2^n / m / 2^i = (2:ℚ)^K := by
    rw [dm, ← zpow_sub₀ (by norm_num), ← zpow_natCast, hK]
  -- prefix of the target and of the source at column i
  set x := e / m / 2^i with hx
  have x1 : 1 < x := by rw [hx, one_lt_div pi]; exact big
  have xK : x ≤ 2^K := by
    rw [hx, ← scaleK]; exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ed hm.le) pi.le
  set P0 := ⌈x⌉ - 1 with hP0
  have P0pos : 0 ≤ P0 := by
    have : 1 ≤ ⌈x⌉ := Int.one_le_ceil_iff.mpr (by linarith)
    omega
  have P0lt : P0 < 2^K := by
    have h1 : (⌈x⌉:ℚ) < x + 1 := Int.ceil_lt_add_one x
    have h2 : (P0:ℚ) < 2^K := by rw [hP0]; push_cast; linarith
    exact_mod_cast h2
  have src : (B₀ + e) / m / 2^i = x + ((2*q+1) * 2^K : ℤ) := by
    rw [hx, hB]; push_cast; rw [← scaleK]; field_simp <;> ring
  have srcP : ⌈(B₀ + e) / m / 2^i⌉ - 1 = P0 + (2*q+1) * 2^K := by
    rw [src, Int.ceil_add_intCast]; ring
  -- the source count gains the odd multiple's ones, disjoint from the prefix
  have gain : cnt (e/m) i + 1 ≤ cnt ((B₀+e)/m) i := by
    unfold cnt
    rw [← hx, ← hP0, srcP]
    have hQ : ((2*q+1).toNat : ℤ) = 2*q+1 := Int.toNat_of_nonneg (by omega)
    have hP : (P0.toNat : ℤ) = P0 := Int.toNat_of_nonneg P0pos
    have toN : (P0 + (2*q+1) * 2^K).toNat = 2^K * (2*q+1).toNat + P0.toNat := by
      have : P0 + (2*q+1) * 2^K = ((2^K * (2*q+1).toNat + P0.toNat : ℕ) : ℤ) := by
        push_cast; rw [hQ, hP]; ring
      rw [this, Int.toNat_natCast]
    have P0n : P0.toNat < 2^K := by
      have : ((P0.toNat : ℕ) : ℤ) < ((2^K : ℕ) : ℤ) := by rw [hP]; push_cast; exact P0lt
      exact_mod_cast this
    rw [toN, pc_split K _ _ P0n]
    have odd : pc (2*q+1).toNat = pc ((2*q+1).toNat / 2) + 1 := by
      rw [pc_rec ((2*q+1).toNat)]; congr 1; omega
    omega
  -- scale by 2^j and move one column
  have sc : cnt ((B₀+e)/(2^j*m)) (i-1) = cnt ((B₀+e)/m) (i-1+j) := by
    rw [show (B₀+e)/(2^j*m) = (B₀+e)/m/2^j by rw [div_div, mul_comm], cnt_scale]
  rw [sc]
  rcases Nat.eq_zero_or_pos j with j0 | j0
  · subst j0
    have := cnt_finer ((B₀+e)/m) i
    simp only [Nat.cast_zero, add_zero]
    omega
  · have sh := cnt_shift ((B₀+e)/m) i (j-1)
    rw [show i + ((j-1 : ℕ) : ℤ) = i - 1 + j by omega] at sh
    omega

end

#print axioms pc_le_log_succ
#print axioms deficit_numerator
#print axioms odd_dyadic_unique
#print axioms depth_le_height
#print axioms climb
#print axioms theta_price
#print axioms calc1_bound
#print axioms calc1_impossible
#print axioms finite_roof_gamma
#print axioms calc1_transition
#print axioms calc2_arith
#print axioms calc2_impossible
#print axioms last_scale_weights
#print axioms big_numerics
#print axioms coarse_stop_count

end FusibleNumber.TheoremC.HeightBridge.EB.CountRows
