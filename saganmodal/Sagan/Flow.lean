module
public import Sagan.Counts
public import Sagan.Product
@[expose] public section
namespace Sagan
open Finset

def Compatible (f g : Test) :=
  ∀ x y : List ℕ, x.length = y.length → Below x y → y.sum = x.sum + 1 → f x ≤ g y

theorem alc (c : List ℕ) : LC (a c) := by
  induction c using List.reverseRecOn with
  | nil =>
    intro i j e
    simp only [a, P, point, one]
    split_ifs <;> first | omega | simp
  | append_singleton c h ih =>
    rw [asnoc]
    exact winLC h _ (an c) ih

theorem snocBelow {x y : List ℕ} (e : Below x y) (l : x.length = y.length)
    {i j : ℕ} (h : i ≤ j) : Below (x ++ [i]) (y ++ [j]) := by
  intro k
  by_cases hk : k < x.length
  · rw [List.getElem?_append_left hk, List.getElem?_append_left (by omega)]
    exact e k
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), l]
  cases k - y.length <;> simp [h]

def slice (g : Test) (i : ℕ) : Test := fun x => g (x ++ [i+1])

theorem residual (c : List ℕ) (h : ℕ) (n : ℤ) (g : Test) (r : ℚ) :
    (∑ i ∈ range (h+1), wt (1-r) i * P c (n-i) (slice g i)) =
    P (c ++ [h+1]) (n+1) g - r * P c n (slice g 0) := by
  rw [psnoc, sum_range_succ', sum_range_succ']
  simp only [wt, Nat.succ_ne_zero, ite_false, ite_true, one_mul, Nat.cast_zero, sub_zero,
    add_sub_cancel_right]
  simp_rw [show ∀ i : ℕ, n+1 - (i : ℤ) - 1 = n-i from fun i => by omega]
  unfold slice
  ring

theorem internal (c : List ℕ) (h : ℕ) (n : ℤ) (f g : Test) (hf : UnitTest f)
    (hg : UnitTest g) (e : Compatible f g) (r : ℚ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ih : ∀ (m : ℤ) (u v : Test), UnitTest u → UnitTest v → Compatible u v →
      P c m u * a c (m+1) ≤ P c (m+1) v * a c m) :
    P (c ++ [h+1]) n f * (a (c ++ [h+1]) (n+1) - r * a c n) ≤
    (P (c ++ [h+1]) (n+1) g - r * P c n (slice g 0)) * a (c ++ [h+1]) n := by
  have z := transport (h+1) (a c) n (1-r)
    (fun i => P c (n-i-1) (slice f i)) (fun i => P c (n-i) (slice g i))
    (an c) (alc c) (by linarith) (by linarith)
    (fun i _ => pb _ _ (f := slice f i) fun x => hf _)
    (fun i _ => pb _ _ (f := slice g i) fun x => hg _)
  have d : ∀ i : ℕ, i < h+1 → P c (n-i-1) (slice f i) * a c (n-i) ≤
      P c (n-i) (slice g i) * a c (n-i-1) := by
    intro i _
    have q := ih (n-i-1) (slice f i) (slice g i) (fun x => hf _) (fun x => hg _)
    rw [sub_add_cancel] at q
    -- The prefix test needs only equal lengths.
    apply q
    intro x y hl hxy hs
    unfold slice
    apply e
    · simp [hl]
    · exact snocBelow hxy hl le_rfl
    · simp [hs]; omega
  have q := z d fun i _ => by
    rw [show n - ((i+1 : ℕ) : ℤ) = n-i-1 by omega]
    apply pmono
    intro x _ _
    exact e (x ++ [i+1]) (x ++ [i+1+1]) (by simp) (snocBelow (fun _ => le_rfl) rfl (Nat.le_succ _)) (by simp; omega)
  rw [residual c h n g r, ← asnoc] at q
  change (∑ i ∈ range (h+1), P c (n-i-1) (slice f i)) *
    (∑ i ∈ range (h+1), wt (1-r) i * P c (n-i) (slice one i)) ≤ _ at q
  rw [residual] at q
  rw [psnoc]
  exact q

theorem uniform (c : List ℕ) (n : ℤ) (f g : Test) (hf : UnitTest f)
    (hg : UnitTest g) (e : Compatible f g) :
    P c n f * a c (n+1) ≤ P c (n+1) g * a c n := by
  induction c using List.reverseRecOn generalizing n f g with
  | nil =>
    simp only [a, P, point, one]
    split_ifs <;> first | omega | simp
  | append_singleton c h ih =>
    cases h with
    | zero => simp [a, psnoc]
    | succ h => simpa using internal c h n f g hf hg e 0 le_rfl zero_le_one ih

theorem scaleFlow {A R X Y : ℚ} (ha : 0 ≤ A) (hr : 0 ≤ R) (hx : 0 ≤ X)
    (hxa : X ≤ A) (hy : 0 ≤ Y) (e : X*R ≤ Y*A) :
    ∃ s : ℚ, 0 ≤ s ∧ s ≤ 1 ∧ s*A = max 0 (A-R) ∧ X-Y ≤ s*X := by
  rcases le_or_gt A R with h|h
  · refine ⟨0, le_rfl, zero_le_one, by rw [zero_mul, max_eq_left (by linarith)], ?_⟩
    by_cases z : A = 0
    · -- At zero source capacity the source test vanishes.
      linarith
    have q := mul_le_mul_of_nonneg_left h hx
    have := le_of_mul_le_mul_right (q.trans e) (lt_of_le_of_ne ha (Ne.symm z))
    linarith
  · have p : 0 < A := hr.trans_lt h
    refine ⟨(A-R)/A, div_nonneg (by linarith) ha, (div_le_iff₀ p).mpr (by linarith),
      by rw [div_mul_cancel₀ _ p.ne', max_eq_right (by linarith)], ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ p]
    linarith

theorem resNonneg (c : List ℕ) (h : ℕ) (n : ℤ) (g : Test) (hg : UnitTest g)
    (r : ℚ) (hr : r ≤ 1) :
    0 ≤ P (c ++ [h+1]) (n+1) g - r * P c n (slice g 0) := by
  rw [← residual]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (pb _ _ (f := slice g i) (fun _ => hg _)).1
  unfold wt
  split <;> linarith
end Sagan
