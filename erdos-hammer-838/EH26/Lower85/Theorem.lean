module

public import EH26.Lower85.Step
public import EH26.Lower85.Walls

/-! The counting theorem. -/

@[expose] public section
namespace Count
open Erdos838.Core EH25.Opt EH25.Opt.Log
open scoped Classical

theorem cancel_norm {f : Seq} {c : Rat} (h : Below (fun n => f n * norm n) (fun n => c * norm n)) :
    Below f (fun _ => c) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨if 0 ≤ C then 2*C else 0, fun n hn => ?_⟩
  have a := hC n hn
  have b := norm_twice n hn
  have nn := Rat.natCast_nonneg (a:=n)
  rcases Rat.le_total (a:=f n - c) (b:=0) with s | s
  · have := Rat.mul_le_mul_of_nonneg_left s nn
    split <;> grind
  · have := Rat.mul_le_mul_of_nonneg_left b (Rat.mul_nonneg nn s)
    have p := Rat.mul_nonneg (Rat.mul_nonneg nn s) (Rat.le_of_lt (norm_pos n hn))
    split <;> grind

set_option linter.unusedSectionVars false

section
variable {ι β : Type} [DecidableEq β] {A B K : Nat} {is : List ι} {bs : List β}
  {block : Nat → ι → β} {w : ι → Rat} {y : ι → Nat → Nat}

theorem Column.walk (c : Column A B K is bs block w y) : ∀ z ∈ is, 0 < w z → Walk A B (y z) :=
  fun z hz p => ⟨c.start z hz p, c.stop z hz p, c.step z hz p⟩

/-- phase product of the mask of the block with label b of level j -/
noncomputable def pat (A B : Nat) (is : List ι) (block : Nat → ι → β) (w : ι → Rat)
    (y : ι → Nat → Nat) (r j : Nat) (b : β) : Nat :=
  P (lower A B is w (block j) y b) (upper A B is w (block j) y b) A B r

theorem pat_pos (c : Column A B K is bs block w y) (r j : Nat) :
    ∀ x ∈ is, 0 < w x → 0 < pat A B is block w y r j (block j x) :=
  fun x hx p => P_pos (hull_mask c.walk ⟨x, hx, p, rfl⟩) r

/-- weighted log of the phase products of level j -/
noncomputable def pot (A B : Nat) (is : List ι) (block : Nat → ι → β) (w : ι → Rat)
    (y : ι → Nat → Nat) (r j : Nat) : Seq :=
  W is w (fun x => pat A B is block w y r j (block j x))

/-- One phase, one stage. -/
theorem phase (c : Column A B K is bs block w y) {j r s u : Nat} (hj : j < K) (hr : r ≤ j+1)
    (hs : s < r) (hu : u < r) :
    Below (fun n => ent is bs w (block j) n * norm n +
        W is w (fun x => N (lower A B is w (block j) y (block j x))
          (upper A B is w (block j) y (block j x)) (cols A r s) (rows B r u)) n)
      (fun n => ent is bs w (block (j+1)) n * norm n +
        W is w (fun x => N (lower A B is w (block (j+1)) y (block (j+1) x))
          (upper A B is w (block (j+1)) y (block (j+1) x)) (cols A r s) (rows B r u)) n) := by
  refine step c.nonneg c.nodup c.mass (block j) (block (j+1)) (c.labels j (by omega))
    (c.labels (j+1) hj)
    (fun b => N (lower A B is w (block j) y b) (upper A B is w (block j) y b) (cols A r s) (rows B r u))
    (fun b => N (lower A B is w (block (j+1)) y b) (upper A B is w (block (j+1)) y b) (cols A r s) (rows B r u))
    (fun x hx p => N_pos (hull_mask c.walk ⟨x, hx, p, rfl⟩).sub _ _)
    (fun x hx p => N_pos (hull_mask c.walk ⟨x, hx, p, rfl⟩).sub _ _) ?_
  intro e _
  apply sep_sum _ _ _ _ (cols_sorted A r s) (rows_sorted B r u)
  · intro d hd
    obtain ⟨x, hx, p, ex, _⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
    exact hull_mask c.walk ⟨x, hx, p, ex⟩
  · intro d hd i k t z hz pz ez
    obtain ⟨x, hx, p, ex, ey⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
    exact t z hz pz ((c.coarse j hj z hz x hx pz p (ez.trans ex.symm)).trans ey)
  · rintro d hd i k ⟨z, hz, pz, ez, t⟩
    obtain ⟨x, hx, p, ex, ey⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
    exact ⟨z, hz, pz, (c.coarse j hj z hz x hx pz p (ez.trans ex.symm)).trans ey, t⟩
  · refine (List.Pairwise.filter _ c.nodup).imp_of_mem ?_
    intro d d' hd hd' ne
    obtain ⟨x, hx, p, ex, ey⟩ := of_decide_eq_true (List.mem_filter.mp hd).2
    obtain ⟨x', hx', p', ex', ey'⟩ := of_decide_eq_true (List.mem_filter.mp hd').2
    subst ex; subst ex'
    obtain ⟨t, ht, X, o⟩ := c.test j hj x hx x' hx' p p' (ey.trans ey'.symm) ne
    rcases o with ⟨l, h⟩ | ⟨l, h⟩
    · obtain ⟨i, hi, k, hk, z⟩ := seen (j := j+1) c.walk ⟨x, hx, p, rfl⟩ ⟨x', hx', p', rfl⟩ ht l h hr hs hu
      exact ⟨i, hi, k, hk, .inl z⟩
    · obtain ⟨i, hi, k, hk, z⟩ := seen (j := j+1) c.walk ⟨x', hx', p', rfl⟩ ⟨x, hx, p, rfl⟩ ht l h hr hs hu
      exact ⟨i, hi, k, hk, .inr z⟩

/-- One stage, all phases. -/
theorem stage (c : Column A B K is bs block w y) {j r : Nat} (hj : j < K) (hr : r ≤ j+1) :
    Below (fun n => (r:Rat)^2 * (ent is bs w (block j) n - ent is bs w (block (j+1)) n) * norm n +
        pot A B is block w y r j n)
      (pot A B is block w y r (j+1)) := by
  have pp : ∀ i, ∀ s u, ∀ x ∈ is, 0 < w x → 0 < N (lower A B is w (block i) y (block i x))
      (upper A B is w (block i) y (block i x)) (cols A r s) (rows B r u) :=
    fun i s u x hx p => N_pos (hull_mask c.walk ⟨x, hx, p, rfl⟩).sub _ _
  have a := W_pr c.nonneg r (fun s _ x hx p => pr_pos r fun u _ => pp j s u x hx p)
    (fun s _ x hx p => pr_pos r fun u _ => pp (j+1) s u x hx p)
    (fun s hs => W_pr c.nonneg r (fun u _ => pp j s u) (fun u _ => pp (j+1) s u)
      (fun u hu => phase c hj hr hs hu))
  have b := a.add (Same.refl (fun n => -((r:Rat) * (r * (ent is bs w (block (j+1)) n * norm n))))).1
  refine (below ?_).trans (b.trans (below ?_))
  · intro n _
    have : pot A B is block w y r j n = W is w (fun x => pr r fun s => pr r fun u =>
      N (lower A B is w (block j) y (block j x)) (upper A B is w (block j) y (block j x))
        (cols A r s) (rows B r u)) n := rfl
    rw [this, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero]
    grind
  · intro n _
    have : pot A B is block w y r (j+1) n = W is w (fun x => pr r fun s => pr r fun u =>
      N (lower A B is w (block (j+1)) y (block (j+1) x)) (upper A B is w (block (j+1)) y (block (j+1) x))
        (cols A r s) (rows B r u)) n := rfl
    rw [this]
    grind

theorem pot_nonneg (c : Column A B K is bs block w y) (r j n : Nat) : 0 ≤ pot A B is block w y r j n := by
  apply total_nn
  intro x hx
  by_cases h : 0 < w x
  · exact Rat.mul_nonneg (c.nonneg x hx) (lg_nonneg (pat_pos c r j x hx h) n)
  · have : w x = 0 := by have := c.nonneg x hx; grind
    rw [this, Rat.zero_mul]; exact Rat.le_refl

theorem pot_mono (c : Column A B K is bs block w y) {r r' : Nat} (hr : 1 ≤ r) (h : r ≤ r') (j : Nat) :
    Below (pot A B is block w y r j) (pot A B is block w y r' j) :=
  W_mono c.nonneg (pat_pos c r j) fun x hx p =>
    P_le (hull_mask c.walk ⟨x, hx, p, rfl⟩) (hull_framed _) hr h

theorem pot_top (c : Column A B K is bs block w y) (r j : Nat) :
    Below (pot A B is block w y r j) (fun n => ((r:Rat) * ((A+B : Nat):Rat)) * norm n) := by
  have a := W_mono c.nonneg (pat_pos c r j) (b := fun _ => 2^(r*(A+B)))
    fun x _ _ => P_top (hull_framed _) r
  have b : Below (W is w (fun _ => 2^(r*(A+B)))) (fun n => total is fun x =>
      w x * (((r*(A+B) : Nat):Rat) * norm n)) :=
    below_total is _ _ fun x hx => ((lg_two (r*(A+B))).1).scale (c.nonneg x hx)
  refine a.trans (b.trans (below ?_))
  intro n _
  have e : total is (fun x => w x * (((r*(A+B) : Nat):Rat) * norm n)) =
      total is (fun x => (((r*(A+B) : Nat):Rat) * norm n) * w x) :=
    total_same _ _ _ fun x _ => Rat.mul_comm _ _
  rw [e, total_mul, c.mass, Rat.mul_one, Rat.natCast_mul]
  exact Rat.le_refl

theorem total_snoc {α : Type} (l : List α) (x : α) (f : α → Rat) : total (l ++ [x]) f = total l f + f x := by
  induction l with
  | nil => simp [total]; grind
  | cons z l ih => simp only [List.cons_append, total, ih]; grind

theorem full_column (c : Column A B K is bs block w y) (R : Nat) (h1 : 1 ≤ R) (hK : R ≤ K) :
    Below (fun n => total (List.range K) fun j =>
        ((min (j+1) R : Nat) : Rat)^2 * (level is bs block w j n - level is bs block w (j+1) n))
      (fun _ => (R:Rat) * ((A+B : Nat) : Rat)) := by
  let S : Nat → Seq := fun i n => total (List.range i) fun j =>
    ((min (j+1) R : Nat) : Rat)^2 * (level is bs block w j n - level is bs block w (j+1) n)
  have chain : ∀ i ≤ K, Below (fun n => S i n * norm n) (pot A B is block w y (min (i+1) R) i) := by
    intro i
    induction i with
    | zero =>
      intro _
      apply below; intro n _
      show 0 * norm n ≤ _
      rw [Rat.zero_mul]; exact pot_nonneg c _ _ n
    | succ i ih =>
      intro hi
      have a := (ih (by omega)).add (Same.refl (fun n => ((min (i+1) R : Nat) : Rat)^2 *
        (level is bs block w i n - level is bs block w (i+1) n) * norm n)).1
      have b := stage c (j := i) (r := min (i+1) R) (by omega) (by omega)
      have d := pot_mono c (r := min (i+1) R) (r' := min (i+1+1) R) (by omega) (by omega) (i+1)
      refine (below ?_).trans (a.trans ((below ?_).trans (b.trans d)))
      · intro n _
        simp only [S, List.range_succ, total_snoc]
        grind
      · intro n _
        show _ ≤ ((min (i+1) R : Nat) : Rat)^2 * (level is bs block w i n - level is bs block w (i+1) n) * norm n + _
        grind
  have e : min (K+1) R = R := by omega
  have f := chain K (Nat.le_refl _)
  rw [e] at f
  exact cancel_norm (f.trans (pot_top c R K))

end

theorem full : Full := fun c R h1 hK => full_column c R h1 hK

end Count
