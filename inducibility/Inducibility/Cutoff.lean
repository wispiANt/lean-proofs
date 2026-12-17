module

public import Inducibility.Tuples
public import Inducibility.Recurrence
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Inducibility.Cutoff
open Finset Filter Topology
open scoped Classical
variable {α : Type} [Fintype α] (M : Model α)

def score (t : ℕ) (u : α → ℝ) :=
  ∑ x : Fin t → α, (∏ i, u (x i)) * (Z (M.pairs x).card).2

def cost (u w : α → ℝ) := ∑ i, |u i - w i|

def maximize (t : ℕ) (a : ℝ) (u : α → ℝ) :=
  score M t u - a * cost u M.w

lemma score_eq (t : ℕ) : score M t M.w = M.S t := by
  simp [score, Model.S, Model.H, Prod.snd_sum, Model.mass, smul_eq_mul]

lemma score_eq_of_rel (N : Model α) (h : N.rel = M.rel) (t : ℕ) :
    score M t N.w = N.S t := by
  rw [← score_eq]
  simp only [score, Model.pairs, h]

def simplex (β : Type) [Fintype β] : Set (β → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}

lemma compact_simplex (β : Type) [Fintype β] : IsCompact (simplex β) := by
  have hc : IsClosed (simplex β) := by
    unfold simplex
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : β → ℝ)) (b := 1)).of_isClosed_subset hc
  intro u hu
  exact ⟨hu.1, fun i => (single_le_sum (f := u) (fun j _ => hu.1 j) (mem_univ i)).trans_eq hu.2⟩

lemma exists_max (t : ℕ) (a : ℝ) :
    ∃ N : Model α, N.rel = M.rel ∧
      IsMaxOn (maximize M t a) (simplex α) N.w := by
  have hc : Continuous (maximize M t a) := by
    unfold maximize score cost
    fun_prop
  obtain ⟨u, hu, hm⟩ := (compact_simplex α).exists_isMaxOn
    ⟨M.w, M.pos, M.total⟩ hc.continuousOn
  exact ⟨{M with w := u, pos := hu.1, total := hu.2}, rfl, hm⟩

lemma gain (N : Model α) (h : N.rel = M.rel) (t : ℕ) (a : ℝ)
    (hm : IsMaxOn (maximize M t a) (simplex α) N.w) :
    a * cost N.w M.w ≤ N.S t - M.S t := by
  have e : maximize M t a M.w ≤ maximize M t a N.w := hm (show M.w ∈ simplex α from ⟨M.pos, M.total⟩)
  rw [maximize, maximize, score_eq, score_eq_of_rel M N h, show cost M.w M.w = 0 by simp [cost]] at e
  linarith

lemma transfer (N : Model α) (h : N.rel = M.rel) :
    |N.p - M.p| ≤ 2 * cost N.w M.w := by
  have hr (i j : α) : N.A i j = M.A i j := by simp [Model.A, h]
  have ha (i j : α) : |M.A i j| ≤ 1 := by unfold Model.A; split <;> simp
  have hd (i : α) : |N.d i| ≤ 1 := by
    unfold Model.d
    refine (abs_sum_le_sum_abs ..).trans ?_
    conv_rhs => rw [← N.total]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (N.pos j), hr]
    exact mul_le_of_le_one_right (N.pos j) (ha i j)
  have he (i : α) : |N.d i - M.d i| ≤ cost N.w M.w := by
    unfold Model.d cost
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [hr, ← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (ha i j)
  unfold Model.p
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i, (|N.w i - M.w i| + M.w i * cost N.w M.w) := by
      refine sum_le_sum fun i _ => ?_
      rw [show N.w i * N.d i - M.w i * M.d i =
        (N.w i - M.w i)*N.d i + M.w i*(N.d i-M.d i) by ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (M.pos i)]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hd i))
        (mul_le_mul_of_nonneg_left (he i) (M.pos i))
    _ = _ := by rw [sum_add_distrib, ← sum_mul, M.total, one_mul, two_mul]; rfl

def atom (v i : α) : ℝ := if i = v then 1 else 0

def vary (v : α) (s : ℝ) (i : α) := M.w i + s * (M.w i - atom v i)

lemma feasible (v : α) {s : ℝ} (hs : 0 ≤ s) (hv : s ≤ M.w v) :
    vary M v s ∈ simplex α := by
  constructor
  · intro i
    unfold vary atom
    split
    · subst i; nlinarith [M.pos v]
    · nlinarith [M.pos i]
  · simp [vary, sum_add_distrib, ← mul_sum, sum_sub_distrib, M.total, atom]

lemma cost_vary (v : α) (u : α → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    cost (vary M v s) u ≤ cost M.w u + 2*s := by
  calc
    _ ≤ ∑ i, (|M.w i - u i| + s*(M.w i + atom v i)) := by
      refine sum_le_sum fun i _ => ?_
      rw [vary, add_sub_right_comm]
      refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hs]
      apply mul_le_mul_of_nonneg_left _ hs
      have hi : 0 ≤ atom v i := by unfold atom; split <;> simp
      simpa [abs_of_nonneg hi, abs_of_nonneg (M.pos i)] using abs_sub (M.w i) (atom v i)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_add_distrib, M.total]; simp [atom, cost]; ring

variable {n : ℕ}

def slice (v : α) (i : Fin (n+1)) :=
  ∑ x : Fin (n+1) → α, ((∏ j ∈ univ.erase i, M.w (x j)) * atom v (x i)) *
    (Z (M.pairs x).card).2

lemma differentiate (v : α) (n : ℕ) :
    HasDerivAt (fun s => score M (n+1) (vary M v s))
      (∑ i : Fin (n+1), (M.S (n+1) - slice M v i)) 0 := by
  have h (i : α) : HasDerivAt (fun s => vary M v s i) (M.w i - atom v i) 0 := by
    simpa [vary] using (((hasDerivAt_id' (0 : ℝ)).mul_const (M.w i - atom v i)).const_add (M.w i))
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin (n+1) → α))) fun x _ =>
    (HasDerivAt.fun_finsetProd (u := univ) fun j _ => h (x j)).mul_const (Z (M.pairs x).card).2
  convert hd using 1
  · rfl
  simp only [smul_eq_mul, vary, zero_mul, add_zero, sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin (n+1) → α)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← score_eq, score, slice, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sub, prod_erase_mul _ _ (mem_univ i), sub_mul]

lemma slice_eq (v : α) (i : Fin (n+1)) :
    slice M v i = (M.h (n+1) v).2 := by
  trans slice M v (0 : Fin (n+1))
  · let e := Equiv.swap i 0
    apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl α))
    intro x
    change _ = ((∏ j ∈ univ.erase 0, M.w (x (e.symm j))) * atom v (x (e.symm 0))) *
      (Z (M.pairs (x ∘ e.symm)).card).2
    rw [M.pairs_perm, show e.symm 0 = i by simp [e]]
    congr 2
    apply prod_equiv e
    · intro j
      simp only [mem_erase, mem_univ, and_true]
      rw [Ne, Ne, ← e.eq_symm_apply, show e.symm 0 = i by simp [e]]
    · intro j _
      simp
  · rw [slice, ← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, M.pairs_cons, Fin.univ_succ n,
      erase_cons, prod_map, Function.Embedding.coeFn_mk, Fin.cons_succ]
    rw [sum_comm]
    simp [atom, Model.h, Prod.snd_sum, smul_eq_mul, Model.mass, ite_mul]

lemma optimal_derivative (N : Model α) (h : N.rel = M.rel) (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hm : IsMaxOn (maximize M (n+1) a) (simplex α) N.w) (v : α) (hv : 0 < N.w v) :
    ((n+1:ℕ) : ℝ) * (N.S (n+1) - (N.h (n+1) v).2) ≤ 2*a := by
  have hd := (differentiate N v n).tendsto_slope_zero_right
  simp only [slice_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hd
  apply le_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)] with s hs hs'
  change 0 < s at hs
  have he : maximize M (n+1) a (vary N v s) ≤ maximize M (n+1) a N.w :=
    hm (feasible N v hs.le (le_of_lt hs'))
  have hc := mul_le_mul_of_nonneg_left (cost_vary N v M.w hs.le) ha
  have hr (u : α → ℝ) : score M (n+1) u = score N (n+1) u := by
    simp only [score, Model.pairs, h]
  rw [maximize, maximize, hr, hr] at he
  rw [smul_eq_mul, inv_mul_le_iff₀ hs, zero_add, show vary N v 0 = N.w by ext; simp [vary]]
  linarith

/-- Penalized optimization gives the transfer estimates and the support-wise first variation. -/
theorem improve (t : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ N : Model α, N.rel = M.rel ∧
      a * cost N.w M.w ≤ N.S t - M.S t ∧
      |N.p - M.p| ≤ 2 * cost N.w M.w ∧
      ∀ v, 0 < N.w v → (t:ℝ) * (N.S t - (N.h t v).2) ≤ 2*a := by
  obtain ⟨N,h,hm⟩ := exists_max M t a
  refine ⟨N,h,gain M N h t a hm,transfer M N h,?_⟩
  cases t with
  | zero => simp; intros; positivity
  | succ n => exact optimal_derivative M N h n a ha hm

def avg (m : ℕ) (f : (Fin m → α) → ℝ) := ∑ x, M.mass x * f x

lemma avg_cons (f : (Fin (n+1) → α) → ℝ) :
    avg M (n+1) f = ∑ u, M.w u * avg M n (fun x => f (Fin.cons u x)) := by
  rw [avg, ← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type]
  simp only [avg, Fin.consEquiv_apply, mul_sum, mul_assoc, Model.mass, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]

lemma avg_swap (f : (Fin (n+1) → α) → ℝ) (i : Fin (n+1)) :
    avg M (n+1) f = avg M (n+1) (fun x => f (x ∘ Equiv.swap i 0)) := by
  symm
  apply Fintype.sum_equiv ((Equiv.swap i 0).arrowCongr (Equiv.refl α))
  intro x
  change M.mass x * f _ = M.mass (x ∘ Equiv.swap i 0) * f _
  congr 1
  exact (Equiv.prod_comp (Equiv.swap i 0) (fun j => M.w (x j))).symm

lemma avg_const (m : ℕ) (c : ℝ) : avg M m (fun _ => c) = c := by
  induction m with
  | zero => simp [avg, Model.mass]
  | succ m ih => rw [avg_cons]; simp only [ih, ← sum_mul, M.total, one_mul]

lemma avg_add (m : ℕ) (f g : (Fin m → α) → ℝ) :
    avg M m (fun x => f x + g x) = avg M m f + avg M m g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_hits (v : α) (m : ℕ) :
    avg M m (fun x => ((M.hits v x).card : ℝ)) = (m : ℝ)*M.d v := by
  cases m with
  | zero => simp [avg, Model.hits]
  | succ m =>
    have e (x : Fin (m+1) → α) : ((M.hits v x).card : ℝ) = ∑ i, M.A v (x i) := by
      simp [Model.hits, Model.A, sum_boole]
    simp only [e, avg, mul_sum]
    rw [sum_comm]
    have e' (i : Fin (m+1)) : avg M (m+1) (fun x => M.A v (x i)) = M.d v := by
      rw [avg_swap _ _ i, avg_cons]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero, avg_const, Model.d]
    unfold avg at e'
    simp only [e', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

def joint (v : α) := ∑ u, M.w u * (M.A v u * M.d u)

lemma nonneg_mass {m : ℕ} (x : Fin m → α) : 0 ≤ M.mass x :=
  prod_nonneg fun _ _ => M.pos _

lemma deg (v : α) : 0 ≤ M.d v ∧ M.d v ≤ 1 := by
  constructor
  · refine sum_nonneg fun u _ => mul_nonneg (M.pos _) ?_
    unfold Model.A; split <;> simp
  · calc
      _ ≤ ∑ u, M.w u := by
        refine sum_le_sum fun u _ => mul_le_of_le_one_right (M.pos _) ?_
        unfold Model.A; split <;> simp
      _ = 1 := M.total

def test (k r : ℕ) : ℝ := if k = r then 1 else 0

/-- Center the hit flag at one coordinate. Removing this coordinate makes the pair
test independent of the flag. The test can change only when the removed coordinate
has a neighbor in the rest of the tuple. For the no-pair test and nonnegative G
the change has a fixed sign, so we can set a = 0 and omit the joint-mass term. -/
lemma centered (v : α) (i : Fin (n+1)) (k : ℕ) (a : ℝ)
    (G : (Fin (n+1) → α) → ℝ)
    (hg : ∀ (x y : Fin (n+1) → α), (∀ j, j ≠ i → x j = y j) → G x = G y)
    (hg' : ∀ x, |G x| ≤ 1)
    (ha : a = 1 ∨ (a = 0 ∧ k = 0 ∧ ∀ x, 0 ≤ G x)) :
    avg M (n+1) (fun x => test k (M.pairs x).card * G x * (M.A v (x i) - M.d v)) ≤
      n * (M.d v * M.p + a * joint M v) := by
  rw [avg_swap _ _ i, avg_cons]
  let y (u : α) (x : Fin n → α) := (Fin.cons u x : Fin (n+1) → α) ∘ Equiv.swap i 0
  have hy (u : α) (x : Fin n → α) : G (y u x) = G (y v x) := by
    apply hg
    intro j hj
    have e : Equiv.swap i 0 j ≠ 0 := by
      rw [Ne, ← Equiv.eq_symm_apply]; simp [hj]
    simp only [y, Function.comp_apply]
    generalize Equiv.swap i 0 j = r at *
    cases r using Fin.cases with
    | zero => contradiction
    | succ j => simp
  let b := avg M n (fun x => test k (M.pairs x).card * G (y v x))
  calc
    _ ≤ ∑ u, M.w u * (b * (M.A v u - M.d v) +
          (M.d v + a * M.A v u) * (n * M.d u)) := by
      refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (M.pos u)
      rw [← avg_hits]
      unfold b avg
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [mul_assoc, mul_left_comm (M.d v + _), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (nonneg_mass M x)
      change test k (M.pairs (y u x)).card * G (y u x) * (M.A v (y u x i) - M.d v) ≤ _
      rw [hy, show y u x i = u by simp [y], show (M.pairs (y u x)).card =
          (M.pairs x).card + (M.hits u x).card by unfold y; rw [M.pairs_perm, M.pairs_cons]]
      dsimp only
      by_cases hx : (M.hits u x).card = 0
      · simp [hx]
      have ht : (1:ℝ) ≤ (M.hits u x).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
      have h₁ := abs_le.mp (hg' (y v x))
      have h₂ := deg M v
      have h₃ : M.A v u = 0 ∨ M.A v u = 1 := by unfold Model.A; split <;> simp
      have h₄ : -M.d v ≤ G (y v x) * M.d v ∧ G (y v x) * M.d v ≤ M.d v := by
        constructor <;> nlinarith
      have h₅ : -(1-M.d v) ≤ G (y v x) * (1-M.d v) ∧ G (y v x) * (1-M.d v) ≤ 1-M.d v := by
        constructor <;> nlinarith
      have h₆ := mul_le_mul_of_nonneg_left ht h₂.1
      rcases ha with rfl | ⟨rfl,rfl,hg0⟩
      · rcases h₃ with h | h <;> rw [h] <;> unfold test <;> split_ifs <;> linarith
      · have e : 0 ≠ (M.pairs x).card + (M.hits u x).card := by omega
        have := mul_nonneg (hg0 (y v x)) (sub_nonneg.mpr h₂.2)
        rw [test, ite_eq_right e]
        rcases h₃ with h | h <;> rw [h] <;> unfold test <;> split_ifs <;> linarith
    _ = _ := by
      trans b * (M.d v - M.d v * ∑ u, M.w u) + n * (M.d v * M.p + a * joint M v)
      · conv_rhs => lhs; rhs; lhs; rw [Model.d]
        rw [Model.p, joint, mul_sum, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum,
          ← sum_add_distrib, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      · rw [M.total]; ring

def count (v : α) (s : Finset (Fin n)) (x : Fin n → α) :=
  (s.filter fun i => M.rel v (x i)).card

def event (v : α) (k : ℕ) (s : Finset (Fin n)) (g : ℕ → ℝ) :=
  avg M n fun x => test k (M.pairs x).card * g (count M v s x)

/-- Expose one additional coordinate of the hit count. Replacing its hit flag
by an independent Bernoulli variable costs at most the error in `centered`. -/
lemma event_step (v : α) (i : Fin (n+1)) (s : Finset (Fin (n+1))) (hi : i ∉ s)
    (k : ℕ) (a : ℝ) (g : ℕ → ℝ) (hg : ∀ r, |g (r+1) - g r| ≤ 1)
    (ha : a = 1 ∨ (a = 0 ∧ k = 0 ∧ ∀ r, g r ≤ g (r+1))) :
    event M v k (insert i s) g ≤
      (1-M.d v) * event M v k s g + M.d v * event M v k s (fun r => g (r+1)) +
      n * (M.d v * M.p + a * joint M v) := by
  let G := fun x => g (count M v s x + 1) - g (count M v s x)
  have h : ∀ x y, (∀ j, j ≠ i → x j = y j) → G x = G y := by
    intro x y hxy
    have hc : count M v s x = count M v s y := by
      unfold count
      congr 1
      apply filter_congr
      intro j hj
      rw [hxy j (by rintro rfl; contradiction)]
    simp [G, hc]
  have ht := centered M v i k a G h (fun x => hg _) (ha.imp_right fun ⟨h₁,h₂,h₃⟩ =>
    ⟨h₁,h₂,fun _ => sub_nonneg.mpr (h₃ _)⟩)
  refine le_trans ?_ (add_le_add le_rfl ht)
  unfold event avg
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => le_of_eq ?_
  dsimp only [G]
  by_cases hx : M.rel v (x i)
  · have he : count M v (insert i s) x = count M v s x + 1 := by
      simp [count, filter_insert, hx, hi]
    rw [he, Model.A, ite_eq_left hx]; ring
  · have he : count M v (insert i s) x = count M v s x := by
      simp [count, filter_insert, hx]
    rw [he, Model.A, ite_eq_right hx]; ring

def prob (m k : ℕ) := avg M m fun x => test k (M.pairs x).card

lemma prob_B (m : ℕ) : prob M m 0 = M.B m := by
  simp only [prob, avg, Model.B, Model.H, Prod.fst_sum, Prod.smul_fst, smul_eq_mul]
  refine sum_congr rfl fun x _ => ?_
  generalize (M.pairs x).card = r
  match r with
  | 0 | 1 | r+2 => simp [Z, test]

lemma prob_S (m : ℕ) : prob M m 1 = M.S m := by
  simp only [prob, avg, Model.S, Model.H, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
  refine sum_congr rfl fun x _ => ?_
  generalize (M.pairs x).card = r
  match r with
  | 0 | 1 | r+2 => simp [Z, test]

lemma event_neg (v : α) (k : ℕ) (s : Finset (Fin n)) (g : ℕ → ℝ) :
    event M v k s (fun r => -g r) = -event M v k s g := by
  simp [event, avg, sum_neg_distrib]

lemma event_empty (v : α) (k : ℕ) (g : ℕ → ℝ) :
    event M v k (∅ : Finset (Fin n)) g = prob M n k * g 0 := by
  simp [event, avg, prob, count, sum_mul, mul_assoc]

lemma event_zero (v : α) (k : ℕ) (s : Finset (Fin n)) :
    event M v k s (fun _ => 0) = 0 := by simp [event, avg]

lemma p_pos : 0 ≤ M.p := sum_nonneg fun i _ => mul_nonneg (M.pos i) (deg M i).1
lemma joint_pos (v : α) : 0 ≤ joint M v := by
  refine sum_nonneg fun u _ => mul_nonneg (M.pos u) (mul_nonneg ?_ (deg M u).1)
  unfold Model.A; split <;> simp

lemma avoid_lower (v : α) (s : Finset (Fin (n+1))) :
    (1-M.d v)^s.card * M.B (n+1) - s.card * (n * (M.d v * M.p)) ≤
      event M v 0 s (test 0) := by
  induction s using Finset.induction_on with
  | empty => simp [event_empty, test, prob_B]
  | @insert i s hi ih =>
    have h := event_step M v i s hi 0 0 (fun r => -test 0 r)
      (by intro r; simp [test]; split <;> simp)
      (Or.inr ⟨rfl,rfl,by intro r; simp [test]; split <;> simp⟩)
    rw [show (fun r => -test 0 (r+1)) = (fun _ : ℕ => (0:ℝ)) by ext; simp [test],
      event_zero, event_neg, event_neg] at h
    rw [card_insert_of_notMem hi, pow_succ, Nat.cast_add, Nat.cast_one]
    have hd := (deg M v).1
    have hp := p_pos M
    have he : 0 ≤ M.d v * (s.card * (n * (M.d v * M.p))) := by positivity
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (deg M v).2)]

def binom (d : ℝ) (m j : ℕ) := match j with
  | 0 => (1-d)^m
  | 1 => (m:ℝ) * d * (1-d)^(m-1)
  | _+2 => 0

lemma hit_upper (v : α) (k : ℕ) (s : Finset (Fin (n+1))) (j : ℕ) (hj : j ≤ 1) :
    event M v k s (test j) ≤
      binom (M.d v) s.card j * prob M (n+1) k + s.card * (n * (M.d v * M.p + joint M v)) := by
  induction s using Finset.induction_on generalizing j with
  | empty => interval_cases j <;> simp [binom, event_empty, test]
  | @insert i s hi ih =>
    have h := event_step M v i s hi k 1 (test j)
      (by intro r; unfold test; split_ifs <;> norm_num) (Or.inl rfl)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have h₀ := mul_le_mul_of_nonneg_left (ih j hj) (sub_nonneg.mpr (deg M v).2)
    refine h.trans ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
    · rw [show (fun r => test 0 (r+1)) = (fun _ : ℕ => (0:ℝ)) by ext; simp [test], event_zero]
      have hd := (deg M v).1
      have hp := p_pos M
      have hj' := joint_pos M v
      have he : 0 ≤ M.d v * (s.card * (n * (M.d v * M.p + joint M v))) := by positivity
      simp only [binom, pow_succ] at *
      linarith
    · rw [show (fun r => test 1 (r+1)) = test 0 by ext; simp [test, eq_comm]]
      have h₁ := mul_le_mul_of_nonneg_left (ih 0 (by decide)) (deg M v).1
      have e : binom (M.d v) (s.card+1) 1 =
          (1-M.d v)*binom (M.d v) s.card 1 + M.d v*binom (M.d v) s.card 0 := by
        cases s.card <;> simp [binom, pow_succ]; ring
      rw [e]
      linarith

/-- The fixed vertex must see zero hits in a sample with one pair, or one hit
in a sample with no pairs. Both contributions are bounded by the independent
binomial formula plus the accumulated error from exposing the hits. -/
lemma conditional_upper (v : α) (m : ℕ) :
    (M.h (m+1) v).2 ≤
      (1-M.d v)^m * M.S m + ((m:ℝ) * M.d v * (1-M.d v)^(m-1)) * M.B m +
      2*m*((m-1:ℕ)*(M.d v * M.p + joint M v)) := by
  have he : (M.h (m+1) v).2 =
      event M v 1 (univ : Finset (Fin m)) (test 0) +
      event M v 0 (univ : Finset (Fin m)) (test 1) := by
    change (∑ x : Fin m → α, M.mass x • Z ((M.pairs x).card + (M.hits v x).card)).2 = _
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, event, avg, ← sum_add_distrib, count, Model.hits]
    refine sum_congr rfl fun x _ => ?_
    generalize (M.pairs x).card = r
    generalize (univ.filter fun i => M.rel v (x i)).card = j
    have e (l : ℕ) : (Z l).2 = test 1 l := by
      match l with
      | 0 | 1 | l+2 => simp [Z, test]
    rw [e]
    unfold test
    split_ifs <;> first | omega | ring
  rw [he]
  cases m with
  | zero => simp [event_empty, test, prob_S]
  | succ n =>
    have h := add_le_add (hit_upper M v 1 (univ : Finset (Fin (n+1))) 0 (by decide))
      (hit_upper M v 0 (univ : Finset (Fin (n+1))) 1 (by decide))
    simp only [binom, card_univ, Fintype.card_fin, prob_B, prob_S, Nat.add_sub_cancel] at h ⊢
    linarith

def survival (m : ℕ) := ∑ v, M.w v * (1 - M.d v)^m

lemma survival_step (m : ℕ) :
    survival M m * M.B m - m*((m-1:ℕ)*(M.p^2)) ≤ M.B (m+1) := by
  have he : M.B (m+1) =
      ∑ v, M.w v * event M v 0 (univ : Finset (Fin m)) (test 0) := by
    rw [← prob_B, prob, avg_cons]
    unfold event avg
    refine sum_congr rfl fun v _ => ?_
    apply congrArg (M.w v * ·)
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    rw [M.pairs_cons]
    have e (a b : ℕ) : test 0 (a+b) = test 0 a * test 0 b := by
      unfold test
      split_ifs <;> first | omega | ring
    rw [e]; rfl
  rw [he]
  have h (v : α) : (1-M.d v)^m * M.B m - m * ((m-1:ℕ) * (M.d v * M.p)) ≤
      event M v 0 (univ : Finset (Fin m)) (test 0) := by
    cases m with
    | zero => simp [event_empty, test, prob_B]
    | succ n => simpa using avoid_lower M v (univ : Finset (Fin (n+1)))
  refine le_trans (le_of_eq ?_) (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (h v) (M.pos v)))
  rw [survival, sum_mul, sq]
  conv_lhs => rhs; rhs; rhs; lhs; rw [Model.p]
  rw [sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma hits_cons (v u : α) (x : Fin n → α) :
    (M.hits v (Fin.cons u x : Fin (n+1) → α)).card =
      if M.rel v u then (M.hits v x).card + 1 else (M.hits v x).card := by
  rw [Model.hits, Fin.univ_succ, cons_eq_insert, filter_insert, filter_map]
  simp [Model.hits, apply_ite Finset.card, Function.comp]

lemma hits_law (v : α) (m j : ℕ) (hj : j ≤ 1) :
    avg M m (fun x => test j (M.hits v x).card) = binom (M.d v) m j := by
  induction m generalizing j with
  | zero => interval_cases j <;> simp [avg, test, binom, Model.mass, Model.hits]
  | succ m ih =>
    rw [avg_cons]
    let z := if j = 0 then (0:ℝ) else binom (M.d v) m 0
    trans ∑ u, M.w u * ((1-M.A v u) * binom (M.d v) m j + M.A v u * z)
    · refine sum_congr rfl fun u _ => ?_
      apply congrArg (M.w u * ·)
      by_cases h : M.rel v u
      · simp only [hits_cons, Model.A, h, ↓reduceIte, sub_self, zero_mul, one_mul, zero_add]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
        · simp [test, z, avg]
        · simpa [test, eq_comm, z] using ih 0 (by decide)
      · simp [hits_cons, Model.A, h, ih j hj]
    · trans (1-M.d v)*binom (M.d v) m j + M.d v*z
      · simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, mul_sub, mul_one,
          sum_sub_distrib, M.total, Model.d]
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
        · simp [binom, z, pow_succ, mul_comm]
        · cases m <;> simp [binom, z, pow_succ]; ring

lemma conditional_coarse (v : α) (m : ℕ) :
    (M.h (m+1) v).2 ≤ (1-M.d v)^m + ((m:ℝ) * M.d v * (1-M.d v)^(m-1)) := by
  change (∑ x : Fin m → α, M.mass x • Z ((M.pairs x).card + (M.hits v x).card)).2 ≤
    binom (M.d v) m 0 + binom (M.d v) m 1
  rw [← hits_law M v m 0 (by decide), ← hits_law M v m 1 (by decide), ← avg_add]
  simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, avg]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (nonneg_mass M x)
  have e (l : ℕ) : (Z l).2 = test 1 l := by
    match l with
    | 0 | 1 | l+2 => simp [Z, test]
  rw [e]
  unfold test
  split_ifs <;> first | omega | norm_num

def excess (m : ℕ) := survival M m - (1 - m*M.p)

lemma excess_eq (m : ℕ) :
    excess M m = ∑ u, M.w u * ((1-M.d u)^m - (1-m*M.d u)) := by
  simp only [excess, survival, Model.p, mul_sub, mul_one, sum_sub_distrib, M.total,
    mul_left_comm (M.w _) (m:ℝ), ← mul_sum]

lemma bern (m : ℕ) {d : ℝ} (h : 0 ≤ d) (h' : d ≤ 1) :
    1 - m*d ≤ (1-d)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h'),
      show 0 ≤ (m:ℝ)*d*d by positivity]

lemma excess_nn (m : ℕ) : 0 ≤ excess M m := by
  rw [excess_eq]
  exact sum_nonneg fun u _ => mul_nonneg (M.pos u)
    (sub_nonneg.mpr (bern m (deg M u).1 (deg M u).2))

lemma surv_bounds (m : ℕ) : 0 ≤ survival M m ∧ survival M m ≤ 1 := by
  constructor
  · exact sum_nonneg fun u _ => mul_nonneg (M.pos u) (pow_nonneg (sub_nonneg.mpr (deg M u).2) _)
  · calc
      _ ≤ ∑ u, M.w u := by
        refine sum_le_sum fun u _ => mul_le_of_le_one_right (M.pos _) ?_
        exact pow_le_one₀ (sub_nonneg.mpr (deg M u).2) (sub_le_self _ (deg M u).1)
      _ = 1 := M.total

lemma baseline_pos (t : ℕ) (hp : t*M.p ≤ 1/2) : 0 < G t M.p := by
  apply prod_pos
  intro i hi
  have h : (i:ℝ) ≤ t := by exact_mod_cast (mem_range.mp hi).le
  linarith [mul_le_mul_of_nonneg_right h (p_pos M)]

/-- Propagate the lower estimate on no-pair probability, retaining the linear
contribution of every nonnegative excess over the union bound. -/
lemma baseline_bound (t : ℕ) (hp : t*M.p ≤ 1/2) :
    G t M.p * (1 + ∑ m ∈ range t, excess M m) ≤ M.B t + (t:ℝ)^3*M.p^2 := by
  induction t with
  | zero =>
    have h0 (x : Fin 0 → α) : (M.pairs x).card = 0 := by simp [Model.pairs]
    simp [G, ← prob_B, prob, avg, h0, test, Model.mass]
  | succ t ih =>
    have h₁ : t*M.p ≤ 1/2 := by push_cast at hp; linarith [p_pos M]
    specialize ih h₁
    let S := ∑ m ∈ range t, excess M m
    have hS : 0 ≤ S := sum_nonneg fun _ _ => excess_nn M _
    have h₀ := baseline_pos M t h₁
    have he := excess_nn M t
    have hv := surv_bounds M t
    have heq : G (t+1) M.p = G t M.p * (1-t*M.p) := prod_range_succ _ _
    have hh : survival M t = 1-t*M.p + excess M t := by unfold excess; ring
    rw [heq, sum_range_succ]
    calc
      _ ≤ survival M t * (G t M.p * (1+S)) := by
        rw [hh]
        have h₂ := p_pos M
        change _ * (1 + (S + _)) ≤ _
        linarith [show 0 ≤ G t M.p * excess M t * S by positivity,
          show 0 ≤ G t M.p * excess M t * (t*M.p) by positivity]
      _ ≤ survival M t * (M.B t + (t:ℝ)^3*M.p^2) := mul_le_mul_of_nonneg_left ih hv.1
      _ ≤ _ := by
        have ha : (((t-1:ℕ):ℝ)) ≤ t := by exact_mod_cast Nat.sub_le _ _
        have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ t * M.p^2 by positivity)
        have hc := mul_le_mul_of_nonneg_right hv.2 (show 0 ≤ (t:ℝ)^3*M.p^2 by positivity)
        rw [Nat.cast_succ]
        linarith [survival_step M t, sq_nonneg M.p, show 0 ≤ (t:ℝ)*M.p^2 by positivity,
          show 0 ≤ (t:ℝ)^2*M.p^2 by positivity]

lemma avoid_decay (k : ℕ) {d : ℝ} (_hd : 0 ≤ d) (hd' : d ≤ 1) :
    (1 + k*d)*(1-d)^k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (1+((k:ℝ)+1)*d)*(1-d) ≤ 1+k*d := by
      linarith [show 0 ≤ (k:ℝ)*d^2 by positivity, sq_nonneg d]
    linarith [mul_le_mul_of_nonneg_right h (pow_nonneg (sub_nonneg.mpr hd') k)]

lemma scalar_excess (t k m : ℕ) {ε d a : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 8 ≤ t) (hk : t ≤ 5*k) (hm : 2*k ≤ m)
    (he : 0 < ε) (he' : ε ≤ 1) :
    (t:ℝ)*ε/32 * (a*d - ε/t*a) ≤ (1-d)^m - (1-m*d) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  by_cases h : d ≤ ε/t
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by rw [mul_comm a]; exact mul_le_mul_of_nonneg_right h ha))).trans
      (sub_nonneg.mpr (bern m hd hd'))
  have h₁ : ε ≤ 5 * k * d := by
    have h₂ : (t:ℝ) ≤ 5*k := by exact_mod_cast hk
    linarith [(div_lt_iff₀ ht').mp (not_le.mp h), mul_le_mul_of_nonneg_right h₂ hd]
  have h₂ : ε/6 ≤ 1 - (1-d)^k := by
    have hx := pow_nonneg (sub_nonneg.mpr hd') k
    have hy := mul_le_mul_of_nonneg_right h₁ hx
    have hz := avoid_decay k hd hd'
    by_contra! hh
    have hw := mul_lt_mul_of_pos_left hh he
    nlinarith [mul_le_mul_of_nonneg_left he' he.le]
  have h₃ : (t:ℝ) ≤ 5*((m-k:ℕ):ℝ) := by exact_mod_cast (show t ≤ 5*(m-k) by omega)
  have h₄ : (t:ℝ)*ε/32 ≤ ((m-k:ℕ):ℝ)*(1-(1-d)^k) := by
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (m-k)),
      mul_le_mul_of_nonneg_right h₃ he.le, show (0:ℝ) ≤ t*ε by positivity]
  have h₅ : a*d - ε/t*a ≤ d := by
    linarith [mul_le_of_le_one_left hd ha', show 0 ≤ ε/t*a by positivity]
  calc
    _ ≤ (t:ℝ)*ε/32 * d := mul_le_mul_of_nonneg_left h₅ (by positivity)
    _ ≤ ((m-k:ℕ):ℝ)*(1-(1-d)^k) * d := mul_le_mul_of_nonneg_right h₄ hd
    _ ≤ _ := by
      have e : (1-d)^m = (1-d)^k * (1-d)^(m-k) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hb := mul_le_mul_of_nonneg_left (bern (m-k) hd hd') (pow_nonneg (sub_nonneg.mpr hd') k)
      rw [e, Nat.cast_sub (by omega : k ≤ m)] at *
      linarith [bern k hd hd']

/-- Uniform estimate for the degree mass of a neighborhood. Degrees below ε/t
cost at most ε times the scaled neighborhood mass. Larger degrees contribute to
`excess` at every sample size from 2⌊t/3⌋ to t−1. -/
lemma joint_tail (v : α) (t : ℕ) (ε : ℝ) (ht : 8 ≤ t) (hp : t*M.p ≤ 1/2)
    (he : 0 < ε) (he' : ε ≤ 1) :
    (t:ℝ)^2 * joint M v ≤ t*M.d v*ε +
      (M.B t + (t:ℝ)^3*M.p^2 - G t M.p)/G t M.p * 256/ε := by
  let k := t/3
  have hk : t ≤ 5*k := by unfold k; omega
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let c := (t:ℝ)*ε/32 * (joint M v - ε/t*M.d v)
  have h (m : ℕ) (hm : 2*k ≤ m) : c ≤ excess M m := by
    unfold c joint
    conv_lhs => rhs; rhs; rhs; rw [Model.d]
    rw [mul_sum, ← sum_sub_distrib, mul_sum, excess_eq]
    refine sum_le_sum fun u _ => ?_
    have ha : 0 ≤ M.A v u ∧ M.A v u ≤ 1 := by unfold Model.A; split <;> simp
    have h' := scalar_excess t k m (deg M u).1 (deg M u).2 ha.1 ha.2 ht hk hm he he'
    linarith [mul_le_mul_of_nonneg_left h' (M.pos u)]
  have h₁ : ((t-2*k:ℕ):ℝ)*c ≤ ∑ m ∈ range t, excess M m := by
    calc
      _ = ∑ _m ∈ Ico (2*k) t, c := by simp
      _ ≤ ∑ m ∈ Ico (2*k) t, excess M m := sum_le_sum fun m hm => h m (mem_Ico.mp hm).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun m hm => mem_range.mpr (mem_Ico.mp hm).2) (fun m _ _ => excess_nn M m)
  have h₂ : ∑ m ∈ range t, excess M m ≤
      (M.B t + (t:ℝ)^3*M.p^2 - G t M.p)/G t M.p := by
    rw [le_div_iff₀ (baseline_pos M t hp)]
    linarith [baseline_bound M t hp]
  have h₃ : (t:ℝ)*c ≤ 8 * ∑ m ∈ range t, excess M m := by
    by_cases hc : 0 ≤ c
    · have hk' : (t:ℝ) ≤ 8*((t-2*k:ℕ):ℝ) := by
        exact_mod_cast (show t ≤ 8*(t-2*k) by unfold k; omega)
      linarith [mul_le_mul_of_nonneg_right hk' hc]
    · exact (mul_nonpos_of_nonneg_of_nonpos ht'.le (not_le.mp hc).le).trans
        (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => excess_nn M _))
  have heq : (t:ℝ)*c = ((t:ℝ)^2*joint M v - t*M.d v*ε)*ε/32 := by
    unfold c
    field_simp
  rw [heq] at h₃
  rw [← sub_le_iff_le_add', le_div_iff₀ he]
  linarith

end Inducibility.Cutoff
