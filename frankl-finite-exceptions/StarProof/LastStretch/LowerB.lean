module

public import StarProof.LastStretch.Lower

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {ι : Type*} [DecidableEq ι] {V : Finset ℕ} {d : ι → ℕ} {g : ι → Finset ℕ → ℝ} {l : List ι}

/-- the value depends only on the part above `z` -/
def Dep (z m : ℕ) (g : Finset ℕ → ℝ) : Prop :=
  ∀ A B : Finset ℕ, A ⊆ range m → B ⊆ range m → A.card = B.card → A \ range z = B \ range z → g A = g B

theorem pr_const {c : ι → ℝ} : ∀ (l : List ι) (V : Finset ℕ), sz d l ≤ V.card →
    (∀ i ∈ l, ∀ P ⊆ V, P.card = d i → g i P = c i) → pr (fun _ => 1) d g l V = (l.map c).prod := by
  intro l
  induction l with
  | nil => intros; simp [pr]
  | cons i l ih =>
    intro V hs h
    rw [sz_cons] at hs
    rw [pr, List.map_cons, List.prod_cons, ← avg_const (V := V) (a := d i) (by omega) (c i * _)]
    refine avg_congr fun P hP hc => ?_
    rw [h i (by simp) P hP hc, ih (V \ P) (by rw [card_rest hP hc]; omega)
      fun j hj Q hQ => h j (by simp [hj]) Q (hQ.trans sdiff_subset)]

theorem range_erase (m : ℕ) : (range (m+1)).erase m = range m := by
  rw [range_add_one, erase_insert notMem_range_self]

end StarProofLastStretch
