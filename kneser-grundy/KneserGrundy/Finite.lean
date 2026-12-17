module

public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace KneserGrundy.Finite

/-- Multiplicity of maximum j in the first k lex r-sets of [n].
The inclusion of 1 precedes its exclusion.
-/
def hist : Nat → Nat → Nat → Nat → Nat
  | _, 0, k, j => if j = 0 then min 1 k else 0
  | 0, _+1, _, _ => 0
  | _+1, _+1, _, 0 => 0
  | n+1, r+1, k, j+1 =>
    if k = 0 then 0
    else hist n r (min k (Nat.choose n r)) j +
         hist n (r+1) (k - Nat.choose n r) j

/-- Sum over indices less than m. -/
def below (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => below f i + f i

/-- Maxima r+i and r+j have i+j < r. The left alphabet has L points. -/
def common (n r L a b : Nat) :=
  below (fun i => hist L r a (r+i) *
    below (fun j => hist (n-1) r b (r+j) *
      Nat.choose (n-1-2*r-i-j) (n-3*r)) (r-i)) r

def B (n r a b : Nat) := common n r (n-1) a b
def V (k : Nat) := common 18 6 12 (k-6) k


theorem hist_mono (n r j : Nat) {a b : Nat} (hab : a ≤ b) :
    hist n r a j ≤ hist n r b j := by
  induction n generalizing r j a b with
  | zero =>
    cases r <;> simp only [hist]
    · split <;> omega
    · omega
  | succ n ih =>
    cases r with
    | zero => simp only [hist]; split <;> omega
    | succ r =>
      cases j with
      | zero => simp [hist]
      | succ j =>
        simp only [hist]
        split
        · omega
        · split
          · omega
          · exact Nat.add_le_add (ih _ _ (by omega)) (ih _ _ (by omega))

theorem below_mono {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) (m : Nat) :
    below f m ≤ below g m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih => exact Nat.add_le_add ih (h m)

theorem common_mono {n r L a b c d : Nat} (ha : a ≤ c) (hb : b ≤ d) :
    common n r L a b ≤ common n r L c d := by
  apply below_mono
  intro i
  apply Nat.mul_le_mul (hist_mono _ _ _ ha)
  apply below_mono
  intro j
  exact Nat.mul_le_mul_right _ (hist_mono _ _ _ hb)

theorem B_mono {n r a b c d : Nat} (ha : a ≤ c) (hb : b ≤ d) :
    B n r a b ≤ B n r c d := common_mono ha hb

theorem V_mono {a b : Nat} (h : a ≤ b) : V a ≤ V b :=
  common_mono (Nat.sub_le_sub_right h 6) h
-- Numerical certificates
theorem balanced14_1 : B 14 4 1 1 = 10 := by decide +kernel
theorem balanced14_6 : B 14 4 6 6 = 35 := by decide +kernel
theorem balanced14_11 : B 14 4 11 11 = 58 := by decide +kernel
theorem balanced14_30 : B 14 4 30 30 = 84 := by decide +kernel

theorem balanced14 {k : Nat} (hl : 1 ≤ k) (hu : k ≤ 35) :
    2*k ≤ B 14 4 k k := by
  by_cases h : 30 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced14_30]
    omega
  by_cases h : 11 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced14_11]
    omega
  by_cases h : 6 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced14_6]
    omega
  by_cases h : 1 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced14_1]
    omega
  omega

theorem balanced16_1 : B 16 5 1 1 = 5 := by decide +kernel
theorem balanced16_3 : B 16 5 3 3 = 27 := by decide +kernel
theorem balanced16_14 : B 16 5 14 14 = 83 := by decide +kernel
theorem balanced16_42 : B 16 5 42 42 = 126 := by decide +kernel
theorem balanced16_67 : B 16 5 67 67 = 169 := by decide +kernel
theorem balanced16_85 : B 16 5 85 85 = 245 := by decide +kernel
theorem balanced16_123 : B 16 5 123 123 = 298 := by decide +kernel

theorem balanced16 {k : Nat} (hl : 1 ≤ k) (hu : k ≤ 131) (hgap : k ≤ 63 ∨ 67 ≤ k) :
    2*k ≤ B 16 5 k k := by
  by_cases h : 123 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_123]
    omega
  by_cases h : 85 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_85]
    omega
  by_cases h : 67 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_67]
    omega
  by_cases h : 42 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_42]
    omega
  by_cases h : 14 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_14]
    omega
  by_cases h : 3 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_3]
    omega
  by_cases h : 1 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced16_1]
    omega
  omega

theorem balanced18_2 : B 18 6 2 2 = 4 := by decide +kernel
theorem balanced18_3 : B 18 6 3 3 = 9 := by decide +kernel
theorem balanced18_5 : B 18 6 5 5 = 19 := by decide +kernel
theorem balanced18_8 : B 18 6 8 8 = 21 := by decide +kernel

theorem balanced18 {k : Nat} (hl : 2 ≤ k) (hu : k ≤ 10) :
    2*k ≤ B 18 6 k k := by
  by_cases h : 8 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced18_8]
    omega
  by_cases h : 5 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced18_5]
    omega
  by_cases h : 3 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced18_3]
    omega
  by_cases h : 2 ≤ k
  · apply Nat.le_trans _ (B_mono h h)
    rw [balanced18_2]
    omega
  omega

theorem projected18_13 : V 13 = 26 := by decide +kernel
theorem projected18_14 : V 14 = 37 := by decide +kernel
theorem projected18_19 : V 19 = 61 := by decide +kernel
theorem projected18_31 : V 31 = 110 := by decide +kernel
theorem projected18_56 : V 56 = 206 := by decide +kernel
theorem projected18_104 : V 104 = 470 := by decide +kernel
theorem projected18_236 : V 236 = 909 := by decide +kernel
theorem projected18_455 : V 455 = 1734 := by decide +kernel

theorem projected18 {k : Nat} (hl : 13 ≤ k) (hu : k ≤ 468) :
    2*k ≤ V k := by
  by_cases h : 455 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_455]
    omega
  by_cases h : 236 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_236]
    omega
  by_cases h : 104 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_104]
    omega
  by_cases h : 56 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_56]
    omega
  by_cases h : 31 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_31]
    omega
  by_cases h : 19 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_19]
    omega
  by_cases h : 14 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_14]
    omega
  by_cases h : 13 ≤ k
  · apply Nat.le_trans _ (V_mono h)
    rw [projected18_13]
    omega
  omega

theorem unequal16_left : B 16 5 60 60 = 126 := by decide +kernel
theorem unequal16_right : B 16 5 60 67 = 146 := by decide +kernel

theorem unequal16 {a b : Nat} (ha : 60 ≤ a) (ha' : a ≤ 66)
    (hb : 64 ≤ b) (hb' : b ≤ 67) (stop : a = 60 ∨ b = 67) :
    a+b ≤ B 16 5 a b := by
  by_cases h : 67 ≤ b
  · apply Nat.le_trans _ (B_mono ha h)
    rw [unequal16_right]
    omega
  · apply Nat.le_trans _ (B_mono ha (show 60 ≤ b by omega))
    rw [unequal16_left]
    omega

theorem unequal18_left : B 18 6 9 11 = 21 := by decide +kernel
theorem unequal18_right : B 18 6 9 13 = 26 := by decide +kernel

theorem unequal18 {a b : Nat} (ha : 9 ≤ a) (ha' : a ≤ 12)
    (hb : 11 ≤ b) (hb' : b ≤ 13) (stop : a = 9 ∨ b = 13) :
    a+b ≤ B 18 6 a b := by
  by_cases h : 13 ≤ b
  · apply Nat.le_trans _ (B_mono ha h)
    rw [unequal18_right]
    omega
  · apply Nat.le_trans _ (B_mono ha (show 11 ≤ b by omega))
    rw [unequal18_left]
    omega

/-- Starting at an ordinary cut t, walk backwards to one of the two
boundaries. Only unit step bounds and the empty prefix are required. -/
theorem ordinary_cut {a b : Nat → Nat} {t lo mid hi n r : Nat}
    (empty : a 0 = 0)
    (step : ∀ i < t, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + 1 ∧
      b (i+1) ≤ b i ∧ b i ≤ b (i+1) + 1)
    (ha : lo ≤ a t) (ha' : a t ≤ hi) (hb : mid ≤ b t) (hb' : b t ≤ hi+1)
    (border : ∀ {x y}, lo ≤ x → x ≤ hi → mid ≤ y → y ≤ hi+1 →
      (x = lo ∨ y = hi+1) → x+y ≤ B n r x y) :
    ∃ i ≤ t, a i + b i ≤ B n r (a i) (b i) := by
  induction t with
  | zero => exact ⟨0, by omega, border ha ha' hb hb' (by omega)⟩
  | succ t ih =>
    by_cases stop : a (t+1) = lo ∨ b (t+1) = hi+1
    · exact ⟨_, Nat.le_refl _, border ha ha' hb hb' stop⟩
    have hs := step t (by omega)
    obtain ⟨i, hi', h⟩ := ih (fun j hj => step j (by omega))
      (by omega) (by omega) (by omega) (by omega)
    exact ⟨i, by omega, h⟩

theorem gap16 {a b : Nat → Nat} {t : Nat}
    (empty : a 0 = 0)
    (step : ∀ i < t, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + 1 ∧
      b (i+1) ≤ b i ∧ b i ≤ b (i+1) + 1)
    (ha : b t ≤ a t + 1) (ha' : a t ≤ b t) (hl : 64 ≤ b t) (hu : b t ≤ 66) :
    ∃ i ≤ t, a i + b i ≤ B 16 5 (a i) (b i) :=
  ordinary_cut empty step (lo := 60) (hi := 66) (by omega) (by omega) hl (by omega) unequal16

theorem gap18 {a b : Nat → Nat} {t : Nat}
    (empty : a 0 = 0)
    (step : ∀ i < t, a i ≤ a (i+1) ∧ a (i+1) ≤ a i + 1 ∧
      b (i+1) ≤ b i ∧ b i ≤ b (i+1) + 1)
    (ha : b t ≤ a t + 1) (ha' : a t ≤ b t) (hl : 11 ≤ b t) (hu : b t ≤ 12) :
    ∃ i ≤ t, a i + b i ≤ B 18 6 (a i) (b i) :=
  ordinary_cut empty step (lo := 9) (hi := 12) (by omega) (by omega) hl (by omega) unequal18

/-- Numerical inputs for the two diversity estimates. -/
theorem inputs16 :
    Nat.choose 15 4 = 1365 ∧ Nat.choose 10 5 = 252 ∧ Nat.choose 11 1 = 11 ∧
    Nat.choose 10 5 ≤ Nat.choose 11 4 - Nat.choose 11 1 := by decide +kernel

theorem inputs18 :
    Nat.choose 17 5 = 6188 ∧ Nat.choose 12 6 = 924 ∧ Nat.choose 13 2 = 78 ∧
    Nat.choose 12 6 ≤ Nat.choose 13 5 - Nat.choose 13 2 := by decide +kernel

/-- One-sided count by the maximum of the first six elements. -/
def shadow18 (a : Nat) :=
  below (fun i => hist 17 6 a (6+i) * Nat.choose (11-i) 6) 6

theorem shadow18_13 : shadow18 13 = 1002 := by decide +kernel

theorem bounds18 {d m k : Nat}
    (hd : d < Nat.choose 13 2) (hm : m ≤ Nat.choose 12 6)
    (hs : 13 ≤ d → shadow18 13 < m+d) (hk : 2*k ≤ m+d+1) :
    d ≤ 12 ∧ k ≤ 468 := by
  have hdnum := inputs18.2.2.1
  have hmnum := inputs18.2.1
  have hsnum := shadow18_13
  omega

theorem bounds16 {d m k : Nat}
    (hd : d < Nat.choose 11 1) (hm : m ≤ Nat.choose 10 5)
    (hk : 2*k ≤ m+d+1) : d ≤ 10 ∧ k ≤ 131 := by
  have hdnum := inputs16.2.2.1
  have hmnum := inputs16.2.1
  omega

end KneserGrundy.Finite
