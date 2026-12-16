module

public import Dow.Restricted
public import Dow.Lower
public import Dow.ColorBounds

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow

lemma compare_log {r m : ℕ} (hr : 0 < r) (hrm : r ≤ m) :
    ((64*r*(Nat.log 2 (2*m/r) + 1) + 6*r : ℕ) : ℝ) ≤
      134 * r * Real.logb 2 (2*m/(r : ℝ)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h : (2 : ℝ) ≤ 2*m/(r : ℝ) := by
    rw [le_div_iff₀ hr']
    gcongr
  have h' : 1 ≤ Real.logb 2 (2*m/(r : ℝ)) := by
    simpa using Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h
  have hc : 2 ≤ 2*m/r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hle : ((2*m/r : ℕ) : ℝ) ≤ 2*m/(r : ℝ) := by
    rw [le_div_iff₀ hr']
    exact_mod_cast Nat.div_mul_le_self (2*m) r
  have hl : (Nat.log 2 (2*m/r) : ℝ) ≤ Real.logb 2 (2*m/(r : ℝ)) := by
    have ht := Real.natLog_le_logb (2*m/r) 2
    push_cast at ht
    exact ht.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) hle)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hl hr'.le, mul_le_mul_of_nonneg_left h' hr'.le]

theorem finite_abelian_log {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {A B : Finset G} {R : Finset (G × G)} {r : ℕ}
    (h : Admissible A B R r) (hg : Fintype.card G ≤ #A + #B)
    (hr : 0 < r) (hm : r ≤ min #A #B) :
    (#((A+B) \ restricted A B R) : ℝ) ≤
      134 * r * Real.logb 2 (2*(min #A #B : ℕ)/(r : ℝ)) :=
  (Nat.cast_le.mpr ((finite_abelian_upper h hg).2.2 hr)).trans (compare_log hr hm)

variable {p : ℕ} [Fact p.Prime] {r h : ℕ} {X Y D : Finset (ZMod p)}

theorem prime_upper (hd : Degree X Y D r) (hx : X.Nonempty) (hy : Y.Nonempty)
    (hg : p ≤ #X + #Y) (hr : 0 < r) :
    #D ≤ 64*r*(Nat.log 2 (2*p/r) + 1) + 6*r + 1 := by
  let F := D.filter fun i => (fiber X Y i).Nonempty
  have ha := absent_labels (F := D \ F) (h := 0) hx hy (by omega) (by
    rintro ⟨i,hi,hf⟩
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hf⟩))
  have hb := represented_degree_bound (hd.mono (show F ⊆ D from filter_subset ..))
    (by simpa [ZMod.card]) hr (fun _ hi => (mem_filter.mp hi).2)
  have hm : min #X #Y ≤ p := (min_le_left ..).trans (by simpa [ZMod.card] using card_le_univ X)
  have hc : #F ≤ 64*r*(Nat.log 2 (2*p/r) + 1) + 6*r := by
    refine hb.trans ?_
    gcongr
  rw [card_sdiff_of_subset (show F ⊆ D from filter_subset ..)] at ha
  omega

/-- Question 4.1, with absolute constants for every degree through p.
The lower example can have total size exactly p. -/
theorem question41 (hr : 0 < r) (hrp : r ≤ p) :
    (∀ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)), A.Nonempty → B.Nonempty → p ≤ #A + #B →
      Admissible A B R r →
      (#(restricted A B R)ᶜ : ℝ) ≤ 134 * r * Real.logb 2 (2*p/(r : ℝ)) + 1) ∧
    (∃ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)), A.Nonempty ∧ B.Nonempty ∧ #A + #B = p ∧
      Admissible A B R r ∧
      (r : ℝ) / Real.log 18 * Real.log (2*p/(r : ℝ)) < (#(restricted A B R)ᶜ : ℝ)) := by
  constructor
  · intro A B R ha hb hg hd
    have hu := prime_upper hd.missing ha (by simpa) (by simpa) hr
    exact (Nat.cast_le.mpr hu).trans (by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (compare_log hr hrp) _)
  · obtain ⟨X,Y,D,hx,hy,hn,hd,he⟩ := Ternary.shrink hr (Ternary.levels hr hrp).1
      (Fact.out : p.Prime).two_le le_rfl
    obtain ⟨R,hR,hc⟩ := hd.attain
    refine ⟨X,-Y,R,hx,by simpa,by simpa,hR,?_⟩
    rw [he] at hc
    exact (Ternary.log_counts hr hrp).2.trans_le (Nat.cast_le.mpr hc)

end Dow
