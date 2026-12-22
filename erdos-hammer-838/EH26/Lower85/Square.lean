module

public import EH26.Lower85.Mono

/-! The phase product over the square grid of spacing r. -/

@[expose] public section
namespace Count
open scoped Classical

variable {lo hi : Rel} {A B : Nat}

def Framed (A B : Nat) (lo hi : Rel) : Prop :=
  ∀ i k, ¬ inside A i ∨ ¬ inside B k → hi i k → lo i k

/-- Rows of spacing r and phase u, decreasing, covering [1,B]. -/
def rows (B r u : Nat) : List Int := (cols B r u).map (flip B)

/-- Product over the r² phases of the number of ideal patterns. -/
noncomputable def P (lo hi : Rel) (A B r : Nat) : Nat :=
  pr r fun s => pr r fun u => N lo hi (cols A r s) (rows B r u)

theorem cols_sorted (A r s : Nat) : (cols A r s).Pairwise (· ≤ ·) := prog_sorted (by omega) _ _

theorem rows_sorted (B r u : Nat) : (rows B r u).Pairwise (fun a b => b ≤ a) :=
  (cols_sorted B r u).map _ (fun a b h => by unfold flip; omega)

theorem inside_flip {n : Nat} {i : Int} : inside n (flip n i) ↔ inside n i := by
  unfold inside flip; omega

theorem Framed.dual {lo hi : Rel} (f : Framed A B lo hi) : Framed B A (dual A B hi) (dual A B lo) := by
  intro k i h t s
  exact t (f _ _ (by rw [inside_flip, inside_flip]; exact h.symm) s)

theorem P_pos (m : Mask lo hi) (r : Nat) : 0 < P lo hi A B r :=
  pr_pos _ fun _ _ => pr_pos _ fun _ _ => N_pos m.sub _ _

theorem P_mono (m : Mask lo hi) (f : Framed A B lo hi) (r : Nat) (hr : 1 ≤ r) :
    P lo hi A B r ≤ P lo hi A B (r+1) := by
  have a : P lo hi A B r ≤ pr (r+1) fun s => pr r fun u => N lo hi (cols A (r+1) s) (rows B r u) := by
    unfold P
    rw [pr_comm (fun s u => N lo hi (cols A r s) (rows B r u)) r r,
      pr_comm (fun s u => N lo hi (cols A (r+1) s) (rows B r u)) r (r+1)]
    exact pr_le _ fun u _ => cols_mono m (fun i k h => f i k (.inl h)) (rows_sorted B r u) r hr
  refine Nat.le_trans a (pr_le _ fun s _ => ?_)
  have d : ∀ r' u, N lo hi (cols A (r+1) s) (rows B r' u) =
      N (dual A B hi) (dual A B lo) (cols B r' u) (rows A (r+1) s) := by
    intro r' u
    rw [N_dual A B]
    congr 1
    unfold rows
    rw [List.map_map]
    have : flip B ∘ flip B = id := by funext i; exact flip_flip B i
    rw [this, List.map_id]
  simp only [d]
  exact cols_mono (m.dual A B) (fun i k h => f.dual i k (.inl h)) (rows_sorted A (r+1) s) r hr

theorem P_le (m : Mask lo hi) (f : Framed A B lo hi) {r r' : Nat} (hr : 1 ≤ r) (h : r ≤ r') :
    P lo hi A B r ≤ P lo hi A B r' := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step c hc ih => exact Nat.le_trans ih (P_mono m f c (by have : r ≤ c := hc; omega))

/-! ### The full rectangle -/

theorem num_prog (A : Nat) (r : Int) : ∀ b e, num A (prog e r b) =
    su b (fun l => if inside A (e + l*r) then 1 else 0) := by
  intro b
  induction b with
  | zero => intro e; rfl
  | succ b ih =>
    intro e
    rw [prog_snoc, su, ← ih]
    unfold num
    generalize prog e r b = X
    induction X with
    | nil => simp [sm]
    | cons x X jh => simp only [List.cons_append, sm, jh]; omega

theorem window (A c : Nat) : ∀ n, su n (fun τ => if inside A ((τ:Int) - c) then 1 else 0) ≤ min A (n - (c+1)) := by
  intro n
  induction n with
  | zero => simp [su]
  | succ n ih =>
    rw [su]
    by_cases h : inside A ((n:Int) - c)
    · rw [if_pos h]; unfold inside at h; omega
    · rw [if_neg h]; omega

theorem num_cols (A r : Nat) : su r (fun s => num A (cols A r s)) ≤ A := by
  have e : su r (fun s => num A (cols A r s)) =
      su ((A+2)*r) (fun τ => if inside A ((τ:Int) - r) then 1 else 0) := by
    rw [su_blocks, su_comm]
    apply su_congr
    intro s _
    unfold cols
    rw [num_prog]
    apply su_congr
    intro l _
    have : ((l*r + s : Nat):Int) - r = (s:Int) - r + l*r := by
      rw [Int.natCast_add, Int.natCast_mul]; omega
    rw [this]
  rw [e]
  exact Nat.le_trans (window A r _) (Nat.min_le_left _ _)

theorem num_rows (B r u : Nat) : num B (rows B r u) = num B (cols B r u) := by
  unfold rows num
  generalize cols B r u = X
  induction X with
  | nil => rfl
  | cons x X ih => simp only [List.map_cons, sm, ih, inside_flip]

theorem P_top (f : Framed A B lo hi) (r : Nat) : P lo hi A B r ≤ 2^(r*(A+B)) := by
  have a : P lo hi A B r ≤ 2^(su r fun s => su r fun u => num A (cols A r s) + num B (rows B r u)) := by
    rw [← pr_two]
    apply pr_le
    intro s _
    rw [← pr_two]
    exact pr_le _ fun u _ => N_top f _ _
  refine Nat.le_trans a (Nat.pow_le_pow_right (by decide) ?_)
  simp only [su_add, su_const, su_mul, num_rows]
  have x := Nat.mul_le_mul_left r (num_cols A r)
  have y := Nat.mul_le_mul_left r (num_cols B r)
  rw [Nat.mul_add]; omega

/-! ### Every square of side at least r is hit -/

theorem prog_get (r : Int) : ∀ b e (l : Nat), l < b → e + l*r ∈ prog e r b := by
  intro b
  induction b with
  | zero => intro e l h; omega
  | succ b ih =>
    intro e l h
    rw [prog_snoc]
    by_cases c : l = b
    · subst c; simp
    · exact List.mem_append_left _ (ih e l (by omega))

theorem cols_hit {A r s j X : Nat} (hs : s < r) (hj : r ≤ j) (hX : X + j ≤ A) :
    ∃ i ∈ cols A r s, (X:Int) < i ∧ i ≤ X + j := by
  -- the first point of the progression beyond X
  have q := Nat.div_add_mod (X + (r - s)) r
  have ml := Nat.mod_lt (X + (r - s)) (show 0 < r by omega)
  let l := (X + (r - s)) / r + 1
  have hl : l * r = r * ((X + (r - s)) / r) + r := by simp only [l]; rw [Nat.succ_mul, Nat.mul_comm]
  refine ⟨(s:Int) - r + l*r, prog_get _ _ _ _ ?_, ?_, ?_⟩
  · have : (X + (r-s)) / r ≤ A := by
      apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_left r (show 1 ≤ A by omega)
      have v : A ≤ r * A := Nat.le_mul_of_pos_left _ (by omega)
      -- X ≤ A - r and r - s ≤ r
      omega
    simp only [l]; omega
  · have t : ((l*r : Nat):Int) = (l:Int)*r := Int.natCast_mul _ _
    omega
  · have t : ((l*r : Nat):Int) = (l:Int)*r := Int.natCast_mul _ _
    omega

theorem rows_hit {B r u j Z : Nat} (hu : u < r) (hj : r ≤ j) (hZ : Z + j ≤ B) :
    ∃ k ∈ rows B r u, (Z:Int) < k ∧ k ≤ Z + j := by
  obtain ⟨i, hi, a, b⟩ := cols_hit (A := B) (X := B - Z - j) hu hj (by omega)
  exact ⟨flip B i, List.mem_map_of_mem hi, by unfold flip; omega, by unfold flip; omega⟩

end Count
