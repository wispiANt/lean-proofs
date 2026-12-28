module

public import TransferBox

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

structure Tops where
  early : Fr
  late : Fr
  terminal : Fr

namespace Right
def scan (l h i prec : ℕ) : List Right → Tops
  | [] => ⟨nat 0,nat 0,nat 0⟩
  | c::cs =>
    let y := scan l h i prec cs
    let z := (c.terminal i).hi y.terminal
    let early := (c.cost.ord l h i prec).add ((c.x l h i prec).mul z)
    ⟨early.hi y.early,(c.cost.lateCost l h i prec).hi y.late,z⟩

variable {r l h i : ℕ} {a b d w v p : ℝ} {P : Data r a b d w} {R : ℝ → ℝ}
    {cs : List Right} {c : Right}

def Pair (P : Data r a b d w) (R : ℝ → ℝ) (v p : ℝ) (cs : List Right) : Prop :=
  ∃ xs c ys, cs = xs ++ c :: ys ∧ c.Covers P R v ∧
    ∃ z ∈ c :: ys, z.Covers P R p

lemma terminal_le (hc : c ∈ cs) (l h i prec : ℕ) :
    (c.terminal i).val ≤ (scan l h i prec cs).terminal.val := by
  induction cs with
  | nil => simp at hc
  | cons z zs ih =>
    rw [scan]
    simp only [vhi]
    rcases List.mem_cons.mp hc with e|e
    · exact le_max_of_le_left (le_of_eq (by rw [e]))
    · exact le_max_of_le_right (ih e)

lemma early_le (pair : Pair P R v p cs) (hv : v ∈ Ioo (0:ℝ) 1) (ha : a ≤ v)
    (hi : i < l) (hl : l ≤ r-1) (hu : r-1 ≤ h) (prec : ℕ) :
    P.ordinary i v + P.X i v * (P.V i p * P.fee R i p v) ≤ (scan l h i prec cs).early.val := by
  obtain ⟨xs,c,ys,rfl,hc,z,hz,hz'⟩ := pair
  induction xs with
  | nil =>
    have h1 := (terminal_box hz' ha hv.2.le i).trans (terminal_le hz l h i prec)
    have h2 := x_box hc hv hl hu i prec
    have h3 := Costs.ordinary hc.cost hv hi hl hu prec
    rw [List.nil_append,scan]
    simp only [vhi,vadd,vmul]
    rw [scan] at h1
    simp only [vhi] at h1
    apply le_max_of_le_left
    exact add_le_add h3 ((mul_le_mul_of_nonneg_left h1 h2.1).trans
      (mul_le_mul_of_nonneg_right h2.2 (le_max_of_le_left (Fr.nn _))))
  | cons x xs ih =>
    rw [List.cons_append,scan]
    simp only [vhi]
    exact le_max_of_le_right ih

lemma late_le (hc : c ∈ cs) (e : c.Covers P R v) (hv : v ∈ Ioo (0:ℝ) 1)
    (hi : 0 < i) (hl : l ≤ r-1) (hu : r-1 ≤ h) (prec : ℕ) :
    P.late R 1 i v ≤ (scan l h i prec cs).late.val := by
  induction cs with
  | nil => simp at hc
  | cons z zs ih =>
    rw [scan]
    simp only [vhi]
    rcases List.mem_cons.mp hc with e'|e'
    · subst z; exact le_max_of_le_left (Costs.late_bound e.cost hv hi hl hu prec)
    · exact le_max_of_le_right (ih e')

end Right
end AllColours.Bounded
