module
public import CameronGreedy.Potential
public import CameronGreedy.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
namespace CameronGreedy
open Finset Real
variable {n r : ℕ}

theorem factorial_bound (h : 5 ≤ n) : 16 * n.factorial < n^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [Nat.factorial_succ, mul_left_comm, pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le ih
      (Nat.pow_le_pow_left (Nat.le_succ _) _)) (Nat.succ_pos _)

theorem initial (h : 5 ≤ n) :
    potential (∅ : Finset (Point n r)) n < 2 * ((n:ℝ) * log n - 2 * log 2) := by
  have e : stabilizer (sym n) (∅ : Finset (Point n r)) = ⊤ := by
    ext g
    simp [stabilizer]
  rw [potential, order, e, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have k : (2:ℝ)^4 * n.factorial < (n:ℝ)^n := by exact_mod_cast factorial_bound h
  have u := log_lt_log (by positivity) k
  rw [log_mul (by positivity) hp.ne',log_pow,log_pow] at u
  norm_num at u
  linarith

def Prefix (l : List (Point n r)) : Prop :=
  ∀ p x q, l = p ++ x :: q →
    Best p.toFinset x ∧ ¬ IsBase (sym n) (insert x p.toFinset)

theorem append_point (p : List (Point n r)) (x : Point n r) :
    (p ++ [x]).toFinset = insert x p.toFinset := by
  ext i
  simp

theorem costs (hr : 2 ≤ r) (hn : 2*r < n) (l : List (Point n r)) (hp : Prefix l) :
    ∃ (c d : ℕ) (M : ℝ), l.length = c+d ∧
      1+c*r ≤ cells l.toFinset ∧ 1 ≤ M ∧ Bounded l.toFinset M ∧
      potential l.toFinset M + d * ((r:ℝ) * (entropy ((n:ℝ)/r) / 2)) ≤
        potential (∅ : Finset (Point n r)) n := by
  induction l using List.reverseRecOn with
  | nil =>
    have hn' : 1 ≤ n := by omega
    have hne : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    refine ⟨0,0,n,rfl,?_,by exact_mod_cast hn',?_,by simp⟩
    · simp [cells]
    · intro i
      have h : countIn (∅ : Finset (Point n r)) univ i ≤ n :=
        (card_filter_le _ _).trans (by simp)
      simpa using (show (countIn (∅ : Finset (Point n r)) univ i : ℝ) ≤ n by exact_mod_cast h)
  | append_singleton l x ih =>
    have hpre : Prefix l := by
      intro p y q he
      exact hp p y (q ++ [x]) (by simp [he])
    obtain ⟨c,d,M,he,hc,hm,hb,hu⟩ := ih hpre
    obtain ⟨hx,ha⟩ := hp l x [] rfl
    obtain ⟨s,hs⟩ := find_cut l.toFinset x (by omega) hn hx
    rw [append_point, List.length_append, List.length_singleton]
    by_cases h : M < 2*s+1
    · refine ⟨c+1,d,M,by omega,?_,hm,?_,?_⟩
      · rw [Nat.add_mul,one_mul]
        have := small_step l.toFinset x hs hb h ha
        omega
      · intro i
        have a := hb i
        rw [← count_add l.toFinset x.val i,Nat.cast_add] at a
        rw [refine_count]
        split <;> linarith [Nat.cast_nonneg (α := ℝ) (countIn l.toFinset x.val i),
          Nat.cast_nonneg (α := ℝ) (countIn l.toFinset x.valᶜ i)]
      · have k := size_log l.toFinset x hs
        unfold potential at *
        linarith only [k,hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (log_nonneg hs.1)]
    · have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have ht : 2 < (n:ℝ)/r := (lt_div_iff₀ hr').mpr (by exact_mod_cast hn)
      obtain ⟨M',hm',hb',hd⟩ := large_step l.toFinset x hs hb (le_of_not_gt h) (by omega) ht
      refine ⟨c,d+1,M',by omega,hc.trans (refine_card _ _ _),hm',hb',?_⟩
      rw [Nat.cast_add,Nat.cast_one]
      linarith only [hu,hd]

theorem finish (hr : 2 ≤ r) (hn : 2*r < n) (D : Finset (Point n r))
    (hD : IsBase (alt n) D) (l : List (Point n r)) (hp : Prefix l)
    (ha : ¬ IsBase (sym n) l.toFinset) :
    l.length + 1 < 5 * D.card := by
  obtain ⟨c,d,M,he,hc,hm,_,hu⟩ := costs hr hn l hp
  have hcov := coverage D hr hn hD
  have hb : 0 < D.card := by
    by_contra! h
    rw [show D.card = 0 by omega,zero_mul] at hcov
    omega
  have hc' : c < D.card := by
    have := active_cells l.toFinset ha
    exact Nat.lt_of_mul_lt_mul_right (by omega : c*r < D.card*r)
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ht : 2 < (n:ℝ)/r := (lt_div_iff₀ hr').mpr (by exact_mod_cast hn)
  have hi := information D ht (by omega) hD
  have ini := initial (r := r) (n := n) (by omega)
  rw [he, Nat.add_right_comm]
  apply budget (P := 2 * D.card * (r:ℝ) * entropy ((n:ℝ)/r)) ht hb (by omega) hc'
    (le_refl _)
  intro _
  linarith only [hi,ini,hu,potential_pos l.toFinset hm]

end CameronGreedy
