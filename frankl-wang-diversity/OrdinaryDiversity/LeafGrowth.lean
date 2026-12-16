module

public import OrdinaryDiversity.Leaf

@[expose] public section

namespace FranklWang.Replay

variable {x y : ℝ} {A B : Box}

theorem Encl.root (h : Encl A x) : Encl (radical A) (Real.sqrt x) := by
  intro ok
  have ha : A.ok = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (show (A.ok && (Replay.root A.l).ok && (Replay.root A.h).ok) = true from ok)).1).1
  have hx := (normTick_nonneg _).trans (h.lower ha)
  exact Holds.radical h (mul_nonneg (Real.sqrt_nonneg x) unit_pos.le)
    (by rw [mul_pow,Real.sq_sqrt hx,pow_two,mul_assoc]) ok

theorem Encl.maxBox (h : Encl A x) (g : Encl B y) :
    Encl ⟨max A.l B.l,max A.h B.h,A.ok && B.ok⟩ (max x y) := by
  intro ok
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (show (A.ok && B.ok) = true from ok)
  change ((max A.l B.l : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((max A.h B.h : ℕ) : ℝ)
  rw [Nat.cast_max,Nat.cast_max,max_mul_of_nonneg _ _ unit_pos.le]
  exact ⟨max_le_max (h ha).1 (g hb).1,max_le_max (h ha).2 (g hb).2⟩

private theorem Encl.pos_den (h : Encl B y) (ok : (A/B).ok = true) : 0 < y := by
  change (A.ok && B.ok && 0 < B.l) = true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact (div_pos (Nat.cast_pos.mpr ok.2) unit_pos).trans_le (h.lower ok.1.2)

noncomputable section
def ratio2 (n t : ℕ) := (f2 (n-t) : ℝ)/f2 t
def spectralSq (n s t : ℕ) :=
  let a := (f3 s : ℝ)/f3 (n-s)
  let b := (f4 s : ℝ)/f4 (n-s)
  let μ := ratio2 n s
  let A := a*((f3 (n-t) : ℝ)/f3 t)/(1+a*μ)
  let B := b*((f4 (n-t) : ℝ)/f4 t)/(1-b*μ)
  max A B * (((n-4 : ℕ) : ℝ)/(n-t-2 : ℕ))^2

def rateDen (n s t : ℕ) :=
  let factor := (((n-2 : ℕ) : ℝ)/(s-1 : ℕ)) * (((t*(n-s) : ℕ) : ℝ)/(s*(n-t) : ℕ))
  ((2*(n-t) : ℕ) : ℝ)/n * (((n-2 : ℕ) : ℝ)/(t-1 : ℕ) - Real.sqrt (factor * spectralSq n s t))

def realRate (n s t : ℕ) (low : ℝ) :=
  let μ := ratio2 n s
  let τ := ratio2 n t
  (τ+1-Real.sqrt ((τ-1)^2+(μ-1+1/low)*spectralSq n s t))/rateDen n s t
end

theorem rate_real (n s t l : ℕ) :
    Encl (rate n s t l) (realRate n s t (normTick l)) ∧
    ((rate n s t l).ok = true → 0 < rateDen n s t) := by
  have mu := Encl.ofFrac (f2 (n-s)) (f2 s)
  have tau := Encl.ofFrac (f2 (n-t)) (f2 t)
  have a := Encl.ofFrac (f3 s) (f3 (n-s))
  have b := Encl.ofFrac (f4 s) (f4 (n-s))
  have A := (a.mul (Encl.ofFrac (f3 (n-t)) (f3 t))).div (Encl.one_eq.add (a.mul mu))
  have B := (b.mul (Encl.ofFrac (f4 (n-t)) (f4 t))).div (Encl.one_eq.sub (b.mul mu))
  have e := (A.maxBox B).mul (Encl.ofFrac (n-4) (n-t-2)).square
  have factor := (Encl.ofFrac (n-2) (s-1)).mul (Encl.ofFrac (t*(n-s)) (s*(n-t)))
  have den := (Encl.ofFrac (2*(n-t)) n).mul
    ((Encl.ofFrac (n-2) (t-1)).sub (factor.mul e).root)
  have inv : Encl (frac S l) (1/normTick l) := by
    rw [normTick,one_div,inv_div]
    exact Encl.ofFrac S l
  have rad := (tau.sub Encl.one_eq).square.add (((mu.sub Encl.one_eq).add inv).mul e)
  have num := (tau.add Encl.one_eq).sub rad.root
  refine ⟨num.div den,?_⟩
  unfold rate
  dsimp only
  intro ok
  exact den.pos_den ok

variable {n s t l h : ℕ} {L : Box}

theorem growth_real (hs : 4 ≤ s) (ht : s ≤ t) (hn : 2*(t+1) ≤ n) (g : Encl L x) :
    Encl (growth n s t l h L)
      ((t * realRate n s t (normTick l) + ((n:ℝ)-t-1) * realRate n s (t+1) (normTick l)) /
        ((n:ℝ)*(n-1)*(1-x/normTick h))) := by
  have a := (Encl.ofFrac t (n*(n-1))).mul (rate_real n s t l).1
  have b := (Encl.ofFrac (n-t-1) (n*(n-1))).mul (rate_real n s (t+1) l).1
  convert (a.add b).div (Encl.one_eq.sub (g.div (Encl.ofDot h))) using 1
  · rfl
  push_cast [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : t ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n-t)]
  rw [div_mul_eq_div_div]
  ring

theorem growth_den (ok : (growth n s t l h L).ok = true) (g : Encl L x) :
    0 < rateDen n s t ∧ 0 < rateDen n s (t+1) ∧ 0 < 1-x/normTick h := by
  unfold growth at ok
  have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have hw := Bool.and_eq_true_iff.mp hv
  exact ⟨(rate_real n s t l).2 (Bool.and_eq_true_iff.mp hw.1).2,
    (rate_real n s (t+1) l).2 (Bool.and_eq_true_iff.mp hw.2).2,
    (Encl.one_eq.sub (g.div (Encl.ofDot h))).pos_den ok⟩

end FranklWang.Replay
