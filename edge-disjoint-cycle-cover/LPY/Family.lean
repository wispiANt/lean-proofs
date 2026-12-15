module

public import LPY.Cut

@[expose] public section

/-!
# Counterexamples for every `k ≥ 3` and every `n ≥ 11`

Let `a = (n - 1) / 2`. Vertices below `a` form a complete digraph `A`, vertex `a` is a middle
vertex `x`, and vertices above `a` form a complete digraph `B`. Arcs go from a vertex at level
`ℓ` to every other vertex at level `≥ ℓ` (levels `0, 1, 2` for `A, x, B`). No arc leaves `B`,
and every arc out of `x` enters `B`, so `x` lies on no cycle. Minimum semi-degree is
`min(a, n - a - 1) - 1 ≥ n / 3`.
-/

namespace LPY.Family

variable {n : ℕ}

def lvl (a : ℕ) (v : Fin n) : ℕ := if v.val < a then 0 else if v.val = a then 1 else 2

def adj (a : ℕ) (u v : Fin n) : Bool := u != v && decide (lvl a u ≤ lvl a v)

def graph (a : ℕ) : Digraph n := ⟨adj a, fun v => by simp [adj]⟩

def B (a : ℕ) (v : Fin n) : Bool := decide (a < v.val)

theorem adj_iff {a : ℕ} {u v : Fin n} : adj a u v = true ↔ u ≠ v ∧ lvl a u ≤ lvl a v := by
  simp [adj]

theorem no_exit (a : ℕ) {u v : Fin n} (h : adj a u v = true) : exits (B a) (u, v) = false := by
  obtain ⟨-, hl⟩ := adj_iff.mp h
  have : a < u.val → a < v.val := by
    intro hu
    unfold lvl at hl
    split_ifs at hl <;> omega
  simp only [exits, B, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq]
  by_cases hu : a < u.val
  · exact Or.inr (this hu)
  · exact Or.inl hu

theorem enters_from_mid (a : ℕ) {u v : Fin n} (hu : u.val = a) (h : adj a u v = true) :
    enters (B a) (u, v) = true := by
  obtain ⟨hne, hl⟩ := adj_iff.mp h
  have hv : v.val ≠ a := fun e => hne (Fin.ext (hu.trans e.symm))
  have : a < v.val := by
    unfold lvl at hl
    split_ifs at hl <;> omega
  simp only [enters, B, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

theorem no_cover (a : ℕ) (ha : a < n) (cs : List (Cycle (graph (n := n) a))) : ¬ Covers cs := by
  rintro ⟨-, cover⟩
  obtain ⟨y, hy⟩ := cover ⟨a, ha⟩
  have h1 : 0 < (arcs cs).countP (enters (B a)) :=
    List.countP_pos_iff.mpr ⟨_, hy, enters_from_mid a rfl (valid_arc cs hy)⟩
  have h0 : (arcs cs).countP (exits (B a)) = 0 :=
    List.countP_eq_zero.mpr fun e he => by simp [no_exit a (valid_arc cs he)]
  rw [cut_balance (B a) cs, h0] at h1
  exact absurd h1 (lt_irrefl 0)

theorem countP_finRange (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter (fun u => p u = true)).card := by
  rw [List.countP_eq_length_filter, Finset.card_def, Finset.filter_val, Finset.val_univ_fin,
    Multiset.filter_coe, Multiset.coe_card]
  congr 1

theorem le_countP {p : Fin n → Bool} (S : Finset (Fin n)) (h : ∀ u ∈ S, p u = true) :
    S.card ≤ (List.finRange n).countP p := by
  rw [countP_finRange]
  exact Finset.card_le_card fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u hu⟩

/-- The vertices of `A` and of `B`. -/
def SA (a : ℕ) : Finset (Fin n) := Finset.univ.filter (fun u => u.val < a)
def SB (a : ℕ) : Finset (Fin n) := Finset.univ.filter (fun u => a < u.val)

theorem card_SA (a : ℕ) : (SA (n := n) a).card = min n a := Fin.card_filter_val_lt

theorem card_SB (a : ℕ) : n - (a + 1) ≤ (SB (n := n) a).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun u => u.val < a + 1)
  have e : Finset.univ.filter (fun u : Fin n => ¬ u.val < a + 1) = SB a := by
    unfold SB
    exact Finset.filter_congr fun u _ => by omega
  rw [e, Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h
  omega

theorem lvl_A {a : ℕ} {u : Fin n} (h : u ∈ SA a) : lvl a u = 0 := by
  simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at h
  simp [lvl, h]

theorem lvl_B {a : ℕ} {u : Fin n} (h : u ∈ SB a) : lvl a u = 2 := by
  simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at h
  unfold lvl
  split_ifs <;> omega

theorem lvl_le_two (a : ℕ) (v : Fin n) : lvl a v ≤ 2 := by
  unfold lvl
  split_ifs <;> omega

/-- In-degree bound from a set of in-neighbours, out-degree bound from a set of
out-neighbours. -/
theorem in_ge {a : ℕ} (v : Fin n) (S : Finset (Fin n)) (h : ∀ u ∈ S, lvl a u ≤ lvl a v) :
    S.card - 1 ≤ inDegree (graph a) v :=
  (Finset.pred_card_le_card_erase (a := v)).trans <| le_countP _ fun u hu => by
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hu
    exact adj_iff.mpr ⟨hne, h u hS⟩

theorem out_ge {a : ℕ} (v : Fin n) (S : Finset (Fin n)) (h : ∀ u ∈ S, lvl a v ≤ lvl a u) :
    S.card - 1 ≤ outDegree (graph a) v :=
  (Finset.pred_card_le_card_erase (a := v)).trans <| le_countP _ fun u hu => by
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hu
    exact adj_iff.mpr ⟨Ne.symm hne, h u hS⟩

theorem semi_ge (a : ℕ) (v : Fin n) :
    min (min n a) (n - (a + 1)) - 1 ≤ semiDegree (graph a) v := by
  have hA := card_SA (n := n) a
  have hB := card_SB (n := n) a
  unfold semiDegree
  rcases lt_trichotomy v.val a with h | h | h
  · have hv : lvl a v = 0 := by simp [lvl, h]
    have i := in_ge v (SA a) fun u hu => by rw [lvl_A hu, hv]
    have o := out_ge v (SA a) fun u hu => by rw [lvl_A hu, hv]
    omega
  · have hv : lvl a v = 1 := by simp [lvl, h]
    have i := in_ge v (SA a) fun u hu => by rw [lvl_A hu, hv]; omega
    have o := out_ge v (SB a) fun u hu => by rw [lvl_B hu, hv]; omega
    omega
  · have hv : lvl a v = 2 := lvl_B (by simp [SB, h])
    have i := in_ge v (SB a) fun u hu => by rw [lvl_B hu, hv]
    have o := out_ge v (SB a) fun u hu => by rw [lvl_B hu, hv]
    omega

end LPY.Family

namespace LPY

theorem counterexample_family_proof (k n : ℕ) (hk : 3 ≤ k) (hn : 11 ≤ n) :
    ∃ G : Digraph n, (∀ v, n ≤ k * semiDegree G v) ∧
      ∀ cs : List (Cycle G), ¬ Covers cs := by
  refine ⟨Family.graph ((n - 1) / 2), fun v => ?_, Family.no_cover _ (by omega)⟩
  have h := Family.semi_ge (n := n) ((n - 1) / 2) v
  have h3 : n ≤ 3 * semiDegree (Family.graph ((n - 1) / 2)) v := by omega
  exact h3.trans (Nat.mul_le_mul_right _ hk)

end LPY
