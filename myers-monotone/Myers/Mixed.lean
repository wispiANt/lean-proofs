module

public import Mathlib

@[expose] public section

/-! The four mixed sums, for general `s`, with all binomial weights replaced by iterated
prefix sums. Every use of Vandermonde's identity becomes `Function.iterate_add_apply`. -/
open Finset
namespace Myers
set_option linter.all false

/-! ### Iterated prefix sums -/
/-- prefix sum -/
def P (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range (m + 1), f i

theorem P_zero (f) : P f 0 = f 0 := by simp [P]
theorem P_succ (f m) : P f (m + 1) = P f m + f (m + 1) := by simp [P, sum_range_succ]
theorem P_mono {f g : ℕ → ℕ} (h : ∀ m, f m ≤ g m) (m) : P f m ≤ P g m := sum_le_sum fun i _ => h i
theorem P_mono' {f g : ℕ → ℕ} {m} (h : ∀ i ≤ m, f i ≤ g i) : P f m ≤ P g m :=
  sum_le_sum fun i hi => h i (by simpa [Nat.lt_succ_iff] using hi)
theorem P_add (f g : ℕ → ℕ) : P (fun m => f m + g m) = fun m => P f m + P g m := by
  funext m; simp [P, sum_add_distrib]
theorem P_smul (c : ℕ) (f : ℕ → ℕ) : P (fun m => c * f m) = fun m => c * P f m := by
  funext m; simp [P, mul_sum]
theorem P_sum {ι} (s : Finset ι) (f : ι → ℕ → ℕ) : P (fun m => ∑ v ∈ s, f v m) = fun m => ∑ v ∈ s, P (f v) m := by
  funext m; simp only [P]; exact sum_comm
theorem Pit_mono {f g : ℕ → ℕ} (h : ∀ m, f m ≤ g m) (c m) : P^[c] f m ≤ P^[c] g m := by
  induction c generalizing m with
  | zero => exact h m
  | succ c ih => simp only [Function.iterate_succ_apply']; exact P_mono ih m
theorem Pit_mono' {f g : ℕ → ℕ} {m} (h : ∀ i ≤ m, f i ≤ g i) (c) : P^[c] f m ≤ P^[c] g m := by
  induction c generalizing m with
  | zero => exact h m le_rfl
  | succ c ih => simp only [Function.iterate_succ_apply']; exact P_mono' fun i hi => ih fun j hj => h j (hj.trans hi)
theorem Pit_add (f g : ℕ → ℕ) (c) : P^[c] (fun m => f m + g m) = fun m => P^[c] f m + P^[c] g m := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [Function.iterate_succ_apply', ih, P_add]
theorem Pit_smul (a : ℕ) (f : ℕ → ℕ) (c) : P^[c] (fun m => a * f m) = fun m => a * P^[c] f m := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [Function.iterate_succ_apply', ih, P_smul]
theorem Pit_sum {ι} (s : Finset ι) (f : ι → ℕ → ℕ) (c) :
    P^[c] (fun m => ∑ v ∈ s, f v m) = fun m => ∑ v ∈ s, P^[c] (f v) m := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [Function.iterate_succ_apply', ih, P_sum]

/-- `w n m = C(m+n-1, n-1)`, the number of sequences of length `n` with sum `m`. -/
def w (n : ℕ) : ℕ → ℕ := P^[n] fun m => if m = 0 then 1 else 0
theorem w_succ (n) : w (n + 1) = P (w n) := Function.iterate_succ_apply' _ _ _
theorem Pit_w (a b) : P^[a] (w b) = w (a + b) := (Function.iterate_add_apply P a b _).symm
theorem w_choose (n m : ℕ) : w (n + 1) m = (m + n).choose n := by
  induction n generalizing m with
  | zero =>
    rw [w_succ, P, sum_eq_single 0] <;> simp [w]

  | succ n ih =>
    rw [w_succ]
    induction m with
    | zero => simp [P, ih]
    | succ m ihm => rw [P_succ, ihm, ih, show m + 1 + (n + 1) = (m + n + 1) + 1 by ring, Nat.choose_succ_succ',
        show m + 1 + n = m + n + 1 by ring, show m + (n+1) = m + n + 1 by ring, add_comm]

/-- delaying the argument by `a` -/
def D (a : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ := if a ≤ m then f (m - a) else 0
theorem D_le {f : ℕ → ℕ} (hf : Monotone f) (a m) : D a f m ≤ f m := by
  unfold D; split_ifs; exacts [hf (Nat.sub_le _ _), Nat.zero_le _]
theorem D_anti {f : ℕ → ℕ} (hf : Monotone f) {a b} (h : a ≤ b) (m) : D b f m ≤ D a f m := by
  unfold D; split_ifs <;> first | exact hf (by omega) | omega | simp
/-- a tail sum is a delayed prefix sum -/
theorem tail_sum (a m : ℕ) (f : ℕ → ℕ) : ∑ i ∈ (range (m + 1)).filter (a ≤ ·), f (m - i) = D a (P f) m := by
  unfold D P
  split_ifs with h
  · refine sum_bij' (fun i _ => m - i) (fun j _ => m - j) ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega
  · rw [filter_false_of_mem (by simp; omega)]; simp
theorem P_flip (f : ℕ → ℕ) (m) : ∑ i ∈ range (m + 1), f (m - i) = P f m := by
  simpa [P] using sum_range_reflect f (m + 1)
theorem P_D (a : ℕ) (f : ℕ → ℕ) : P (D a f) = D a (P f) := by
  funext m
  induction m with
  | zero => rcases a with _ | a <;> simp [P, D]
  | succ m ih =>
    rw [P_succ, ih]; unfold D
    split_ifs with h1 h2 h2
    · rw [show m + 1 - a = (m - a) + 1 by omega, P_succ]
    · omega
    · rw [show m + 1 - a = 0 by omega]; simp [P]
    · rfl
theorem Pit_D (a : ℕ) (f : ℕ → ℕ) (c) : P^[c] (D a f) = D a (P^[c] f) := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [Function.iterate_succ_apply', ih, P_D]

theorem w_mono (n) : Monotone (w (n + 1)) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rw [w_succ, P_succ]; exact Nat.le_add_right _ _

/-! ### Chains below a point -/
section chains
variable {α : Type*} [LinearOrder α]
/-- `deg r V v` counts the `r`-predecessors of `v` in `V` -/
def deg (r : α → α → Prop) [DecidableRel r] (V : Finset α) (v : α) : ℕ := #{x ∈ V | r x v}
/-- `ch r n V v` counts the `r`-chains of `n` predecessors of `v` in `V` -/
def ch (r : α → α → Prop) [DecidableRel r] : ℕ → Finset α → α → ℕ
  | 0, _, _ => 1
  | n + 1, V, v => ∑ x ∈ V with r x v, ch r n V x
/-- points of `V` with more than `i` `r`-predecessors in `V` -/
def up (r : α → α → Prop) [DecidableRel r] (V : Finset α) (i : ℕ) : Finset α := {v ∈ V | i < deg r V v}

variable (r : α → α → Prop) [DecidableRel r]
theorem ch_one (V v) : ch r 1 V v = deg r V v := by simp [ch, deg]
theorem ch_mono {V W : Finset α} (h : V ⊆ W) (n v) : ch r n V v ≤ ch r n W v := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    exact (sum_le_sum fun x _ => ih x).trans (sum_le_sum_of_subset (filter_subset_filter _ h))
theorem deg_lt [IsTrans α r] [Std.Irrefl r] {V : Finset α} {x v : α} (hx : x ∈ V) (h : r x v) : deg r V x < deg r V v := by
  refine card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩
  · rw [mem_filter] at hy ⊢; exact ⟨hy.1, _root_.trans hy.2 h⟩
  · exact irrefl_of r x (mem_filter.1 (hs (mem_filter.2 ⟨hx, h⟩))).2
theorem deg_le (V v) : deg r V v ≤ #V := card_filter_le _ _

/-- A chain has its first point in `up r V i` for exactly as many `i` as that point has predecessors.
This is used for both colours. -/
theorem ch_succ [IsTrans α r] [Std.Irrefl r] {V : Finset α} {N : ℕ} (hN : #V ≤ N) (n : ℕ) {v : α} (hv : v ∈ V) :
    ch r (n + 1) V v = ∑ i ∈ range N, if v ∈ up r V i then ch r n (up r V i) v else 0 := by
  induction n generalizing v with
  | zero =>
    have : ∀ i, (v ∈ up r V i) ↔ i < deg r V v := fun i => by simp [up, hv]
    simp only [this]
    rw [← sum_filter]
    have : {i ∈ range N | i < deg r V v} = range (deg r V v) := by
      ext i; have := deg_le r V v; simp; omega
    rw [this]; simp [ch, deg]
  | succ n ih =>
    rw [ch, sum_congr rfl fun x hx => ih (mem_filter.1 hx).1, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have h1 : ∑ x ∈ V with r x v, (if x ∈ up r V i then ch r n (up r V i) x else 0) = ch r (n+1) (up r V i) v := by
      rw [ch, ← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext x; simp only [mem_filter, up]; tauto
    rw [h1]
    split_ifs with h
    · rfl
    · rw [ch]; refine sum_eq_zero fun x hx => absurd ?_ h
      rw [mem_filter] at hx
      have h2 := mem_filter.1 hx.1
      exact mem_filter.2 ⟨hv, h2.2.trans (deg_lt r h2.1 hx.2)⟩

/-- the indices of the points of a finite set in a linear order are different -/
theorem sum_index_le (V : Finset α) (g : ℕ → ℕ) (N) (hN : #V ≤ N) :
    ∑ v ∈ V, g #{x ∈ V | x < v} ≤ ∑ i ∈ range N, g i := by
  have inj : Set.InjOn (fun v => #{x ∈ V | x < v}) V := by
    have key : ∀ a ∈ V, ∀ b ∈ V, a < b → #{x ∈ V | x < a} < #{x ∈ V | x < b} := fun a ha b _ hab =>
      card_lt_card ⟨fun x hx => by rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans hab⟩,
        fun hs => lt_irrefl a (mem_filter.1 (hs (mem_filter.2 ⟨ha, hab⟩))).2⟩
    intro a ha b hb h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd h (key a ha b hb h').ne
    · exact absurd h (key b hb a ha h').ne'
  rw [← sum_image (f := g) inj]
  refine sum_le_sum_of_subset fun i hi => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
  have : #{x ∈ V | x < v} < #V := card_lt_card ⟨filter_subset _ _, fun hs => lt_irrefl v (mem_filter.1 (hs hv)).2⟩
  simp; omega
end chains

theorem D_D (a b f) : D a (D b f) = D (a + b) f := by
  funext m; unfold D; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem D_mono {f g : ℕ → ℕ} {m} (h : ∀ i ≤ m, f i ≤ g i) (a) : D a f m ≤ D a g m := by
  unfold D; split_ifs; exacts [h _ (Nat.sub_le _ _), le_rfl]
theorem D_sum {ι} (s : Finset ι) (f : ι → ℕ → ℕ) (a) : D a (fun m => ∑ v ∈ s, f v m) = fun m => ∑ v ∈ s, D a (f v) m := by
  funext m; unfold D; split_ifs <;> simp
theorem D_add (f g : ℕ → ℕ) (a) : D a (fun m => f m + g m) = fun m => D a f m + D a g m := by
  funext m; unfold D; split_ifs <;> simp
theorem D_ite (p : Prop) [Decidable p] (f : ℕ → ℕ) (a) : D a (fun m => if p then f m else 0) = fun m => if p then D a f m else 0 := by
  funext m; unfold D; split_ifs <;> rfl
theorem Pit_ite (p : Prop) [Decidable p] (f : ℕ → ℕ) (c) : P^[c] (fun m => if p then f m else 0) = fun m => if p then P^[c] f m else 0 := by
  by_cases h : p
  · simp [h]
  · simp only [h, if_false]
    induction c with
    | zero => rfl
    | succ c ih => rw [Function.iterate_succ_apply', ih]; funext m; simp [P]
/-- diagonal sum: `∑ i ≤ m, f i (m - i)` -/
theorem sum_D (f : ℕ → ℕ → ℕ) {m n} (h : m ≤ n) : ∑ i ∈ range (n + 1), D i (f i) m = ∑ i ∈ range (m + 1), f i (m - i) := by
  rw [← sum_subset (range_mono (Nat.succ_le_succ h))]
  · refine sum_congr rfl fun i hi => ?_
    unfold D; rw [if_pos (by simpa [Nat.lt_succ_iff] using hi)]
  · intro i _ hi; unfold D; rw [if_neg (by simpa [Nat.lt_succ_iff] using hi)]

/-- `C(s+i,s)` -/
abbrev R (s i : ℕ) : ℕ := w (s + 1) i
/-- `H(x,y)` in the odd case, evaluated at `h`; truncated subtraction is the positive part -/
def Hodd (s x y : ℕ) : ℕ → ℕ := P^[s] fun t => P (fun i => R s i - x) t - y
/-- The term at index `i` is `G s z (h - i)` -/
def G (s z : ℕ) : ℕ → ℕ := P^[s] fun r => R s r - z

theorem G_anti (s) {x y} (h : x ≤ y) (m) : G s y m ≤ G s x m := Pit_mono (fun r => by omega) s m

/-- Split the threshold among the summands. -/
theorem split (s x y h : ℕ) (z : ℕ → ℕ) (hz : ∑ i ∈ range (h + 1), z i ≤ y) :
    Hodd s x y h ≤ ∑ i ∈ range (h + 1), G s (x + z i) (h - i) := by
  rw [← sum_D (fun i => G s (x + z i)) le_rfl]
  simp only [G, ← Pit_D]
  rw [← congrFun (Pit_sum (range (h+1)) (fun i => D i fun r => R s r - (x + z i)) s) h]
  refine Pit_mono' (fun t ht => ?_) s
  rw [sum_D (fun i r => R s r - (x + z i)) ht, ← P_flip]
  have h1 : ∑ i ∈ range (t + 1), z i ≤ y := (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ ht))).trans hz
  have h2 : ∑ i ∈ range (t + 1), (R s (t - i) - x) ≤ ∑ i ∈ range (t + 1), (R s (t - i) - (x + z i)) + ∑ i ∈ range (t + 1), z i := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i _ => by omega
  omega

section mixed
variable {α : Type*} [LinearOrder α] (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
  [IsTrans α red] [Std.Irrefl red] [IsTrans α blue] [Std.Irrefl blue]

/-- number of `(u₁,…,u_s)` with sum at most `r` for which `v` leaves the nested sets `V₀ ⊇ V₁ ⊇ …` -/
def bd : ℕ → Finset α → α → ℕ → ℕ
  | 0, _, _, _ => 0
  | s + 1, V, v, r => ∑ u ∈ range (r + 1), if u < deg red V v then bd s (up red V u) v (r - u) else w (s + 1) (r - u)

theorem bd_ge (s) (V : Finset α) {v} (hv : v ∈ V) (r) : R s r ≤ bd red s V v r + ch red s V v := by
  induction s generalizing V r with
  | zero => simp [R, w_choose, ch]
  | succ s ih =>
    have e : R (s+1) r = ∑ u ∈ range (r + 1), R s (r - u) := by rw [P_flip]; exact congrFun (w_succ _) r
    rw [e, bd, ch_succ red (le_max_left (#V) (r+1)) s hv]
    have h1 : ∑ u ∈ range (r + 1), (if v ∈ up red V u then ch red s (up red V u) v else 0) ≤
        ∑ u ∈ range (max (#V) (r+1)), (if v ∈ up red V u then ch red s (up red V u) v else 0) :=
      sum_le_sum_of_subset (range_mono (le_max_right _ _))
    refine le_trans ?_ (Nat.add_le_add_left h1 _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    by_cases h : u < deg red V v
    · have h2 : v ∈ up red V u := mem_filter.2 ⟨hv, h⟩
      rw [if_pos h, if_pos h2]; exact ih _ h2 _
    · rw [if_neg h]; exact Nat.le_add_right _ _

theorem index_up (p : α → ℕ) (V : Finset α) (hp : ∀ W ⊆ V, ∀ v ∈ W, #{x ∈ W | x < v} ≤ p v + deg red W v) (s c m : ℕ) :
    ∑ v ∈ V, D (p v) (P^[c+1] (bd red s V v)) m ≤ s * w (s + c + 3) m := by
  induction s generalizing V m with
  | zero =>
    have : P^[c+1] (fun _ => 0) = fun _ => 0 := by simpa using Pit_smul 0 (fun _ => 0) (c+1)
    simp only [zero_mul, nonpos_iff_eq_zero, sum_eq_zero_iff]
    intro v _
    have h2 : bd red 0 V v = fun _ => 0 := rfl
    rw [h2, this]; unfold D; split_ifs <;> rfl
  | succ s ih =>
    -- split the first coordinate `u` at the red degree
    have h1 : ∀ v ∈ V, D (p v) (P^[c+1] (bd red (s+1) V v)) m ≤ D #{x ∈ V | x < v} (w (s+c+3)) m +
        ∑ u ∈ range (m+1), if v ∈ up red V u then D u (D (p v) (P^[c+1] (bd red s (up red V u) v))) m else 0 := by
      intro v hv
      have h2 : ∀ r ≤ m, bd red (s+1) V v r ≤ D (deg red V v) (w (s+2)) r +
          ∑ u ∈ range (m+1), if v ∈ up red V u then D u (bd red s (up red V u) v) r else 0 := by
        intro r hr
        rw [bd, show w (s+2) = P (w (s+1)) from w_succ _, ← tail_sum, sum_filter]
        have h3 : ∑ u ∈ range (r+1), (if v ∈ up red V u then bd red s (up red V u) v (r-u) else 0) ≤
            ∑ u ∈ range (m+1), if v ∈ up red V u then D u (bd red s (up red V u) v) r else 0 := by
          refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_)) (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hr)))
          have : u ≤ r := by simpa [Nat.lt_succ_iff] using hu
          simp [D, this]
        refine le_trans ?_ (Nat.add_le_add_left h3 _)
        rw [← sum_add_distrib]
        refine sum_le_sum fun u _ => ?_
        by_cases h : u < deg red V v
        · have h4 : v ∈ up red V u := mem_filter.2 ⟨hv, h⟩
          rw [if_pos h, if_pos h4]; exact Nat.le_add_left _ _
        · rw [if_neg h, if_pos (not_lt.1 h)]; exact Nat.le_add_right _ _
      refine (D_mono (fun i hi => Pit_mono' (fun r hr => h2 r (hr.trans hi)) (c+1)) (p v)).trans ?_
      rw [Pit_add, Pit_sum, D_add, D_sum]
      refine Nat.add_le_add ?_ (sum_le_sum fun u _ => ?_)
      · rw [Pit_D, Pit_w, D_D, show c + 1 + (s + 2) = s + c + 3 by ring]
        exact D_anti (w_mono _) (hp V subset_rfl v hv) m
      · rw [Pit_ite, D_ite, Pit_D, D_D, D_D, add_comm]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_comm]
    have h5 : ∑ v ∈ V, D #{x ∈ V | x < v} (w (s+c+3)) m ≤ w (s+c+4) m := by
      refine (sum_index_le V (fun i => D i (w (s+c+3)) m) (max (#V) m + 1) (by omega)).trans ?_
      rw [sum_D (fun _ => w (s+c+3)) (le_max_right _ _), P_flip, ← w_succ]
    have h6 : ∑ u ∈ range (m+1), ∑ v ∈ V, (if v ∈ up red V u then D u (D (p v) (P^[c+1] (bd red s (up red V u) v))) m else 0)
        ≤ s * w (s+c+4) m := by
      have : ∀ u ∈ range (m+1), ∑ v ∈ V, (if v ∈ up red V u then D u (D (p v) (P^[c+1] (bd red s (up red V u) v))) m else 0)
          ≤ s * w (s+c+3) (m-u) := by
        intro u hu
        have hu' : u ≤ m := by simpa [Nat.lt_succ_iff] using hu
        rw [← sum_filter, show {v ∈ V | v ∈ up red V u} = up red V u by ext; simp [up]]
        refine le_trans (le_of_eq ?_) (ih (up red V u) (fun W hW => hp W (hW.trans (filter_subset _ _))) (m-u))
        exact sum_congr rfl fun v _ => by simp [D, hu']
      refine (sum_le_sum this).trans ?_
      rw [← mul_sum, P_flip, ← w_succ]
    rw [show s + 1 + c + 3 = s + c + 4 by ring]; linarith

/-- Mixed bound for every `s`. The hypothesis `hs` is what the induction hypothesis (the theorem for `s`)
gives for one threshold. Red and blue predecessors are strict orders with
linear union; nothing else about the plane is used. -/
theorem mixed (s h : ℕ) (V : Finset α)
    (hlt : ∀ x v : α, x < v → red x v ∨ blue x v)
    (hs : ∀ W ⊆ V, ∀ r, ∑ v ∈ W, (R s r - (ch red s W v + ch blue s W v)) ≤ s ^ 2 * w (s + 2) r) :
    ∑ v ∈ V, Hodd s (ch red s V v) (ch blue (s + 1) V v) h ≤ s * (s + 1) * w (2 * s + 3) h := by
  let E := up blue V
  let y : ℕ → α → ℕ := fun i v => if v ∈ E i then ch blue s (E i) v else 0
  have hsplit : ∀ v ∈ V, Hodd s (ch red s V v) (ch blue (s+1) V v) h ≤
      ∑ i ∈ range (h+1), G s (ch red s V v + y i v) (h - i) := fun v hv => by
    refine split s _ _ h (fun i => y i v) ?_
    rw [ch_succ blue (le_max_left (#V) (h+1)) s hv]
    exact sum_le_sum_of_subset (range_mono (le_max_right _ _))
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_comm]
  -- active and inactive terms
  have h1 : ∀ i ∈ range (h+1), ∑ v ∈ V, G s (ch red s V v + y i v) (h - i) ≤
      s ^ 2 * w (2*s+2) (h - i) + ∑ v ∈ V, if deg blue V v ≤ i then G s (ch red s V v) (h - i) else 0 := by
    intro i _
    rw [← sum_filter_add_sum_filter_not V (fun v => v ∈ E i)]
    refine Nat.add_le_add ?_ (le_of_eq ?_)
    · have hE : {v ∈ V | v ∈ E i} = E i := by ext; simp [E, up]
      rw [hE]
      calc ∑ v ∈ E i, G s (ch red s V v + y i v) (h - i)
          ≤ ∑ v ∈ E i, G s (ch red s (E i) v + ch blue s (E i) v) (h - i) := sum_le_sum fun v hv => by
            refine G_anti s ?_ _
            simp only [y, if_pos hv]
            exact Nat.add_le_add_right (ch_mono red (filter_subset _ _) s v) _
        _ = P^[s] (fun r => ∑ v ∈ E i, (R s r - (ch red s (E i) v + ch blue s (E i) v))) (h - i) := by
            rw [Pit_sum]; rfl
        _ ≤ P^[s] (fun r => s ^ 2 * w (s+2) r) (h - i) := Pit_mono (hs _ (filter_subset _ _)) s _
        _ = _ := by rw [Pit_smul, Pit_w, show s + (s+2) = 2*s+2 by ring]
    · rw [← sum_filter]
      have hf : {v ∈ V | v ∉ E i} = {v ∈ V | deg blue V v ≤ i} := by
        ext v; simp only [mem_filter, E, up]; constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;> simp_all
      rw [hf]
      refine sum_congr rfl fun v hv => ?_
      have : v ∉ E i := by rw [← hf] at hv; exact (mem_filter.1 hv).2
      simp [y, this]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, P_flip, ← w_succ, sum_comm]
  have h2 : ∑ v ∈ V, ∑ i ∈ range (h+1), (if deg blue V v ≤ i then G s (ch red s V v) (h - i) else 0) ≤ s * w (2*s+3) h := by
    rw [show 2*s+3 = s+s+3 by ring]
    refine le_trans (sum_le_sum fun v hv => ?_) (index_up red (deg blue V) V ?_ s s h)
    · rw [← sum_filter, tail_sum, Function.iterate_succ_apply']
      refine D_mono (fun i _ => P_mono (fun r => ?_) i) _
      exact Pit_mono (fun j => by have := bd_ge red s V hv j; omega) s r
    · intro W hW v _
      calc #{x ∈ W | x < v} ≤ #({x ∈ W | blue x v} ∪ {x ∈ W | red x v}) := card_le_card fun x hx => by
            rw [mem_filter] at hx; rw [mem_union, mem_filter, mem_filter]
            exact (hlt x v hx.2).elim (fun h => Or.inr ⟨hx.1, h⟩) (fun h => Or.inl ⟨hx.1, h⟩)
        _ ≤ _ := card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (card_le_card (filter_subset_filter _ hW)) _
  calc _ ≤ s^2 * w (2*s+3) h + s * w (2*s+3) h := Nat.add_le_add_left h2 _
    _ = _ := by ring
end mixed
end Myers
