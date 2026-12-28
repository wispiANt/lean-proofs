module

public import Joined.WindowHomogeneous.FixedMono
public import Joined.WindowHomogeneous.LeafMean
public import Joined.WindowHomogeneous.NodeBad

@[expose] public section

/-! **The induction over the sizes** of 18.7 below the size where the constants of 15.3 take over.
Each merge may bring its own gain, see `NodeGain`. -/

open MeasureTheory WindowMerge WindowRepairs Window Window.Location Set Filter Topology
open scoped BigOperators
namespace WindowHomogeneous
noncomputable section

/-- The exponents of the moments: `3` at the leaves, decreasing to `33/16`. -/
def expo (n : ℕ) : ℝ := 33/16+15/16/n

theorem expo_one : expo 1 = 3 := by norm_num [expo]

theorem expo_bounds {n : ℕ} (hn : 0 < n) : 33/16 < expo n ∧ expo n ≤ 3 := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold expo
  refine ⟨by have : (0:ℝ) < 15/16/n := by positivity
             linarith,?_⟩
  have : (15:ℝ)/16/n ≤ 15/16 := div_le_self (by norm_num) h
  linarith

theorem expo_anti {m n : ℕ} (hm : 0 < m) (h : m < n) : expo n < expo m := by
  have h₁ : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ : (m:ℝ) < n := by exact_mod_cast h
  unfold expo
  have := div_lt_div_of_pos_left (show (0:ℝ) < 15/16 by norm_num) h₁ h₂
  linarith

theorem pair_scoreJ (s : HomogeneousSequence) (i : ℕ) :
    scoreJ (s.r i) (s.coeff i) = s.pairCubic i := by
  unfold scoreJ HomogeneousSequence.pairCubic
  rw [Fintype.card_fin]
  have h (x y : Fin (s.N i)) : |s.coeff i x-s.coeff i y|^3 =
      (if x < y then |s.coeff i x-s.coeff i y|^3 else 0)+
        (if y < x then |s.coeff i y-s.coeff i x|^3 else 0) := by
    rcases lt_trichotomy x y with k | k | k
    · rw [if_pos k,if_neg k.not_gt,add_zero]
    · subst k; simp
    · rw [if_neg k.not_gt,if_pos k,zero_add,abs_sub_comm]
  have e : (∑ x, ∑ y, |s.coeff i x-s.coeff i y|^3) =
      2*∑ x, ∑ y with x < y, |s.coeff i x-s.coeff i y|^3 := by
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => if y < x then |s.coeff i y-s.coeff i x|^3 else 0),
      two_mul]
    simp only [Finset.sum_filter]
  rw [e,mul_assoc 2,mul_div_mul_left _ _ two_ne_zero]

variable {s : HomogeneousSequence} {ε R η δ C₀ : ℝ} {B q : ℕ}

/-- The parameters of one tree. -/
structure Tree (s : HomogeneousSequence) (ε R η δ C₀ : ℝ) (B q : ℕ) : Prop where
  valid : s.Valid ε
  tame : Tame s R B
  R_large : 96 ≤ R
  q_large : 8 ≤ q
  B_large : 2 ≤ B
  C_large : 9 ≤ C₀
  η_pos : 0 < η
  η_le : η ≤ δ
  δ_le : δ ≤ 1
  first : ((q:ℝ)+1)*η ≤ δ/2
  loss : ∀ n, 0 < n → n ≤ B → ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop,
    badLoss s R δ C₀ ε q n i ≤ (lossOf ε δ C₀ q n+κ)*s.xi i

/-- A sequence of coin tests at the nodes with `n` rows. -/
abbrev Coins (s : HomogeneousSequence) (η δ C₀ ε : ℝ) (q n : ℕ) : Type 1 :=
  ∀ i, CoinTest (s.N i) (s.coeff i) (cert s η δ C₀ ε q i n)

/-- What the induction carries: the state, the failure bound, the realisation of the parent on an
actual space, the values of the leaf, and the lower bound `W` for the mean up to `o(ξ)`. -/
structure State (s : HomogeneousSequence) (ε R η δ C₀ : ℝ) (q n : ℕ) (W : ℕ → ℝ)
    (c : Coins s η δ C₀ ε q n) : Prop where
  fixed : FixedState s.N s.d s.coeff (clip s R) n (expo n) (fun i => cert s η δ C₀ ε q i n) c
  fail : FailSmall s.d s.tau (clip s R) n c
  real : 2 ≤ n → ∀ᶠ i in atTop, Loose (c i) ∧ Realised (s.N i) (s.d i) (s.coeff i) (clip s R i) n
    (expo n) (cert s η δ C₀ ε q i n) (c i)
  leaf : n = 1 → ∀ i z,
    (c i).pass (s.d i) n z = rowE (s.N i) (s.d i) (s.coeff i) z (leafRow s η δ i) ∧
    (c i).miss (s.d i) n z = rowE (s.N i) (s.d i) (s.coeff i) z
      fun U => |leafRow s η δ i U-thresholdTest (s.coeff i) U|
  mean : ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, W i-κ*s.xi i ≤ (c i).mean (s.d i) n (n*clip s R i)

/-- The merge to `n` rows adds at least `f` to the sum of the means, up to `o(ξ)`. -/
def NodeGain (s : HomogeneousSequence) (ε R η δ C₀ : ℝ) (q n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ (W₁ W₂ : ℕ → ℝ) (c₁ : Coins s η δ C₀ ε q (upHalf n)) (c₂ : Coins s η δ C₀ ε q (loHalf n)),
    State s ε R η δ C₀ q (upHalf n) W₁ c₁ → State s ε R η δ C₀ q (loHalf n) W₂ c₂ →
      ∃ c, State s ε R η δ C₀ q n (fun i => W₁ i+W₂ i+f i) c

/-- The drift of one merge. -/
def halfDrift (s : HomogeneousSequence) (i : ℕ) : ℝ := (s.cubic i-s.pairCubic i)/2

theorem halves_lt {n : ℕ} (hn : 2 ≤ n) : 0 < loHalf n ∧ 0 < upHalf n ∧ loHalf n < n ∧
    upHalf n < n := by unfold loHalf upHalf; omega

/-- **The merge without gain.** -/
theorem plain_node (T : Tree s ε R η δ C₀ B q) {n : ℕ} (hn : 2 ≤ n) (hnB : n ≤ B)
    (ha : Admissible q n) :
    NodeGain s ε R η δ C₀ q n fun i => halfDrift s i-lossOf ε δ C₀ q n*s.xi i := by
  intro W₁ W₂ c₁ c₂ S₁ S₂
  obtain ⟨h₁,h₂,h₃,h₄⟩ := halves_lt hn
  have hnear := halves_near n
  have hab := halves_add n
  have t := T.tame
  have hs := T.valid
  have hR := T.R_large
  have hloss := T.loss n (by omega) hnB
  have hc := bad_consequences (δ := δ) (C₀ := C₀) (q := q) hs t (by omega : 0 < n) (hloss 1 one_pos)
  -- both exponents are at least the smaller one, which is `expo (upHalf n)`
  have hexp : expo (upHalf n) ≤ expo (loHalf n) := by
    rcases hnear.1.eq_or_lt with h | h
    · rw [h]
    · exact (expo_anti h₁ h).le
  have S₂' : FixedState s.N s.d s.coeff (clip s R) (loHalf n) (expo (upHalf n))
      (fun i => cert s η δ C₀ ε q i (loHalf n)) c₂ :=
    S₂.fixed.mono t.win h₁ (t.size (by omega)) (by linarith [(expo_bounds h₂).1]) hexp
  have main := plain_merge (P := fun i => cert s η δ C₀ ε q i n)
    (Bad := fun i => nodeBad s δ C₀ ε q i n)
    (t.seq hs (by linarith) h₂ h₁ hnear.2 (hnear.1.trans (Nat.le_succ _)) (by omega))
    (clip_ok hs hR) (p := expo n) (by linarith [(expo_bounds (n := n) (by omega)).1])
    (expo_bounds (by omega)).2 (expo_anti h₂ h₄) S₁.fixed S₂' S₁.fail S₂.fail
    (fun i => cert_shift (t.good i))
    (fun i S hS => by rw [hab]; exact cert_bottom (T.η_le.trans T.δ_le) hS)
    (fun i S S' hSS hS hS' => cert_merge T.η_pos.le (T.η_le.trans T.δ_le) T.first T.C_large
      (by have := T.q_large; omega) hn ha hSS hS hS')
    (by rw [hab]; exact hc.1 _ (by linarith [(expo_bounds (n := n) (by omega)).1])
          (expo_bounds (by omega)).2)
    (by rw [hab]; exact bad_bottom hs hR t (by omega) hnB)
    (fun i => by
      rw [hab]
      have : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [t.four i])
  rw [hab] at main
  obtain ⟨c,k₁,k₂,k₃,k₄⟩ := main
  refine ⟨c,k₁,k₂,fun _ => k₃,fun h => by omega,fun κ hκ => ?_⟩
  filter_upwards [k₄ (κ/4) (by positivity),S₁.mean (κ/4) (by positivity),
    S₂.mean (κ/4) (by positivity),hloss (κ/4) (by positivity)] with i e₁ e₂ e₃ e₄
  have e₅ := hc.2 i
  have e₆ : s.tau i ≤ s.xi i := tau_le_xi
  have e₇ : scoreM (s.r i) (s.coeff i) = s.cubic i := rfl
  rw [e₇,pair_scoreJ] at e₁
  have e₈ : κ/4*s.tau i ≤ κ/4*s.xi i := by gcongr
  unfold halfDrift
  linarith

/-- The sum of the gains `f` over the tree with `n` rows and value `x` at the leaves. -/
def total (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  if h : 2 ≤ n then total f x (upHalf n)+total f x (loHalf n)+f n else x
termination_by n
decreasing_by all_goals (have := halves_lt h; omega)

theorem total_one (f : ℕ → ℝ) (x : ℝ) : total f x 1 = x := by rw [total]; simp

theorem total_step (f : ℕ → ℝ) (x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    total f x n = total f x (upHalf n)+total f x (loHalf n)+f n := by
  rw [total]; simp only [hn,dif_pos]

/-- The leaf of the tree. -/
theorem tree_leaf (T : Tree s ε R η δ C₀ B q) :
    ∃ c, State s ε R η δ C₀ q 1 (leafCutoff s η δ) c := by
  have hs := T.valid
  have hR := T.R_large
  choose c hc using exists_leaf T.tame T.B_large T.η_pos T.η_le T.δ_le
  have hq : (1:ℕ) < q := by have := T.q_large; omega
  have e (i : ℕ) : cert s η δ C₀ ε q i 1 = rowsPass s η δ i 1 := cert_low hq
  suffices H : ∀ P : ∀ i, Finset (Fin (s.N i)) → Prop, P = (fun i => rowsPass s η δ i 1) →
      ∃ c' : ∀ i, CoinTest (s.N i) (s.coeff i) (P i),
        FixedState s.N s.d s.coeff (clip s R) 1 3 P c' ∧ FailSmall s.d s.tau (clip s R) 1 c' ∧
        (∀ i z, (c' i).pass (s.d i) 1 z = rowE (s.N i) (s.d i) (s.coeff i) z (leafRow s η δ i) ∧
          (c' i).miss (s.d i) 1 z = rowE (s.N i) (s.d i) (s.coeff i) z
            fun U => |leafRow s η δ i U-thresholdTest (s.coeff i) U|) ∧
        ∀ κ : ℝ, 0 < κ → ∀ᶠ i in atTop, |(c' i).mean (s.d i) 1 (((1:ℕ):ℝ)*clip s R i)-
          leafCutoff s η δ i| ≤ κ*s.tau i by
    obtain ⟨c',k₁,k₂,k₃,k₄⟩ := H (fun i => cert s η δ C₀ ε q i 1) (funext e)
    refine ⟨c',by rw [expo_one]; exact k₁,k₂,fun h => by omega,fun _ => k₃,fun κ hκ => ?_⟩
    filter_upwards [k₄ κ hκ] with i hi
    have e₆ : s.tau i ≤ s.xi i := tau_le_xi
    have e₈ : κ*s.tau i ≤ κ*s.xi i := by gcongr
    linarith [(abs_le.mp hi).1]
  rintro P rfl
  exact ⟨c,leaf_state hs (by linarith) T.tame T.B_large T.η_pos T.η_le T.δ_le hc,
    leaf_fail hs hR T.tame T.B_large T.η_pos T.η_le T.δ_le hc,
    fun i z => ⟨(hc i).1 z,(hc i).2 z⟩,
    fun κ hκ => leaf_clip_mean hs (by linarith) T.tame T.B_large T.η_pos T.η_le T.δ_le hc hκ⟩

/-- **The states at all sizes of the tree.** -/
theorem tree_states (T : Tree s ε R η δ C₀ B q) {f : ℕ → ℕ → ℝ}
    (hf : ∀ n, 2 ≤ n → n ≤ B → Admissible q n → NodeGain s ε R η δ C₀ q n (f n)) (n : ℕ)
    (hn : Admissible q n) (hnB : n ≤ B) :
    ∃ c, State s ε R η δ C₀ q n
      (fun i => total (fun m => f m i) (leafCutoff s η δ i) n) c := by
  revert hnB
  refine halving_induction (q := q) (by have := T.q_large; omega)
    (P := fun n => n ≤ B → ∃ c, State s ε R η δ C₀ q n
      (fun i => total (fun m => f m i) (leafCutoff s η δ i) n) c) ?_ ?_ n hn
  · intro _
    simp only [total_one]
    exact tree_leaf T
  · intro m hm ha _ _ k₁ k₂ hmB
    obtain ⟨-,-,h₃,h₄⟩ := halves_lt hm
    obtain ⟨c₁,S₁⟩ := k₁ (by omega)
    obtain ⟨c₂,S₂⟩ := k₂ (by omega)
    simp only [total_step _ _ hm]
    exact hf m hm hmB ha _ _ c₁ c₂ S₁ S₂

end
end WindowHomogeneous
