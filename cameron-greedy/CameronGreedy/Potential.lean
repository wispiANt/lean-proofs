module
public import CameronGreedy.Cells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace CameronGreedy
open Finset Real
variable {n r : ℕ} (B : Finset (Point n r)) (x : Point n r)

theorem size_bound {s : ℝ} (h : Cut B x.val s) (S : Finset (Fin n)) (hS : S ⊆ x.val) :
    (size B S : ℝ) * s^S.card ≤ size B ∅ := by
  have hs : 0 < s := by linarith [h.1]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have he := ratio B T i hi
    have hz := count_pos B (insert i T) i (mem_insert_self _ _)
    have v : s * countIn B (insert i T) i ≤ (countIn B Tᶜ i : ℝ) := by
      have b := count_mono B i hS
      have e := count_add B (insert i T) i
      have f := count_add B x.val i
      have g := count_add B T i
      rw [count_insert _ _ _ hi] at e
      have k : countIn B x.valᶜ i + 1 ≤ countIn B Tᶜ i := by
        rw [count_insert _ _ _ hi] at b
        omega
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast b) hs.le).trans
        ((h.2 i).1.trans (by exact_mod_cast k))
    have step : (size B (insert i T) : ℝ) * s ≤ size B T := by
      apply le_of_mul_le_mul_right _ (by exact_mod_cast hz : (0:ℝ) < countIn B (insert i T) i)
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left v (by positivity)).trans_eq ?_
      exact_mod_cast he.symm
    rw [card_insert_of_notMem hi,pow_succ',← mul_assoc]
    exact (mul_le_mul_of_nonneg_right step (by positivity)).trans
      (ih ((subset_insert _ _).trans hS))

noncomputable def potential (M : ℝ) :=
  log (order (sym n) B) + n * log M

theorem potential_pos {M : ℝ} (hm : 1 ≤ M) : 0 ≤ potential B M := by
  have hp : 1 ≤ order (sym n) B := Nat.card_pos
  exact add_nonneg (log_nonneg (by exact_mod_cast hp))
    (mul_nonneg (by positivity) (log_nonneg hm))

theorem size_log {s : ℝ} (h : Cut B x.val s) :
    log (order (sym n) (insert x B)) + r * log s ≤ log (order (sym n) B) := by
  have hs : 0 < s := by linarith [h.1]
  have e := size_bound B x h x.val (Subset.refl _)
  rw [size_empty, size_child, x.property] at e
  have hp : (0:ℝ) < order (sym n) (insert x B) := by
    exact_mod_cast (Nat.card_pos : 0 < order (sym n) (insert x B))
  have k := log_le_log (by positivity) e
  rwa [log_mul hp.ne' (by positivity), log_pow] at k

theorem shrink {a b s M : ℝ} (hs : 1 ≤ s) (hm : 2*s+1 ≤ M)
    (h : a+b ≤ M) (ha : s*a ≤ b+1) (hb : b ≤ s*(a+1)) :
    a ≤ M / (1+1/(2*s)) ∧ b ≤ M / (1+1/(2*s)) := by
  have hp : 0 < s := by linarith
  have hs' : 0 ≤ s - 1 := by linarith
  have hm' : 0 ≤ M + 1 := by linarith
  have k : s*(a+b) ≤ s*M := mul_le_mul_of_nonneg_left h hp.le
  have aux (u : ℝ) (hu : (s+1)*u ≤ s*(M+1)) : u ≤ M / (1+1/(2*s)) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp
    apply le_of_mul_le_mul_left _ (show 0 < s+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*s+1 by positivity),
      mul_le_mul_of_nonneg_left hm hp.le]
  exact ⟨aux a (by linarith [mul_nonneg hs' hm']),aux b (by linarith)⟩

theorem large_step {s M : ℝ} (h : Cut B x.val s) (hm : Bounded B M)
    (hs : 2*s+1 ≤ M) (hr : 0 < r) (ht : 2 < (n:ℝ) / r) :
    ∃ M', 1 ≤ M' ∧ Bounded (insert x B) M' ∧
      potential (insert x B) M' + r * (entropy ((n:ℝ)/r) / 2) < potential B M := by
  let u := 1+1/(2*s)
  have hs0 : 0 < s := by linarith [h.1]
  have hu : 0 < u := by unfold u; positivity
  have hm0 : 0 < M := by linarith
  refine ⟨M/u,?_,?_,?_⟩
  · rw [le_div_iff₀ hu,one_mul]
    have e : 1/(2*s) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [h.1])
    unfold u
    linarith [h.1]
  · intro i
    have e := hm i
    rw [← count_add B x.val i,Nat.cast_add] at e
    have k := shrink h.1 hs e (h.2 i).1 (h.2 i).2
    rw [refine_count]
    split
    · exact k.1
    · exact k.2
  · unfold potential
    rw [log_div hm0.ne' hu.ne']
    have hr0 : (0:ℝ) < r := by positivity
    have k := mul_lt_mul_of_pos_left (case_two_drop ht hs0) hr0
    change _ < _ * (log s + _ * log u) at k
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr0.ne'] at k
    linarith only [k,size_log B x h]

end CameronGreedy
