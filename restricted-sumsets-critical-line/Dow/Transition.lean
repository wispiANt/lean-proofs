module

public import Dow.Restricted
public import Dow.Lower
public import Dow.Exact
public import Dow.ColorBounds
public import Dow.Growth
public import Dow.Small

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Uniform upper bound and the lower logarithmic range of Question 4.2.
No assertion about monotonicity in the gap is needed. -/

open Finset
open scoped Pointwise
namespace Dow
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {h r : ℕ}

private theorem uniform_ordered (hx : X.Nonempty) (hy : Y.Nonempty)
    (hd : Degree X Y D r) (hr : 0 < r) (hs : #X + #Y + h = p) (hxy : #X ≤ #Y)
    (hg : 10^1550*(r+1)^2 ≤ Nat.log 2 p) (hp : 5^(10^1550*r) < p) :
    #D ≤ h + 1 + 10^11 * (r+1) * Nat.log 2 p := by
  let g := Nat.log 2 p
  have hg1 : 1 ≤ g := by
    have : 0 < (r+1)^2 := by positivity
    unfold g
    omega
  have hr' := Nat.mul_le_mul_left r hg1
  have he := exceptional_card (hd.mono (filter_subset
      (fun i => h < 10000 * #(fiber X Y i)) D)) (h := h)
      (by rw [ZMod.card, hs]) hr (fun _ hi => (mem_filter.mp hi).2)
  rw [ZMod.card] at he
  by_cases hh : 10^10*(r+1)*g ≤ h
  · have hb : g ≤ h := by
      have := Nat.mul_le_mul_right g (by omega : 1 ≤ 10^10*(r+1))
      omega
    have ha : 10^1550*r ≤ h ∧ 25*r^2 ≤ h := by
      have h1 : r ≤ (r+1)^2 := by nlinarith
      have h2 : r^2 ≤ (r+1)^2 := by gcongr; omega
      unfold g at hb
      omega
    have ht := exact_upper hx hy hd hr hs hxy ha.1 (Or.inr hp) (Or.inl ha.2) (by
      unfold g at hh hr'
      simp only [mul_assoc,add_mul,one_mul] at hh he
      omega)
    unfold g at hr'
    simp only [mul_assoc,add_mul,one_mul]
    omega
  · have hl := prime_small_labels (hd.mono (filter_subset
        (fun i => ¬h < 10000 * #(fiber X Y i)) D)) hr hx hy hs.ge (u := h)
        (fun i hi => by have := (mem_filter.mp hi).2; omega)
    have hc := D.card_filter_add_card_filter_not (fun i => h < 10000 * #(fiber X Y i))
    unfold g at hh hr'
    simp only [mul_assoc,add_mul,one_mul] at hh he ⊢
    omega

theorem uniform_labels (hx : X.Nonempty) (hy : Y.Nonempty)
    (hd : Degree X Y D r) (hr : 0 < r) (hs : #X + #Y + h = p)
    (hg : 10^1550*(r+1)^2 ≤ Nat.log 2 p) (hp : 5^(10^1550*r) < p) :
    #D ≤ h + 1 + 10^11 * (r+1) * Nat.log 2 p := by
  rcases le_total #X #Y with hxy | hyx
  · exact uniform_ordered hx hy hd hr hs hxy hg hp
  · simpa only [card_neg] using uniform_ordered hy hx hd.swap hr
      (h := h) (by omega) hyx hg hp

/-- A single bound works simultaneously for every total size from 2 to p. -/
theorem uniform_upper (hr : 0 < r) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], ∀ (A B : Finset (ZMod p)) R,
      A.Nonempty → B.Nonempty → #A + #B ≤ p → Admissible A B R r →
      (#A : ℝ) + #B - 1 - #(restricted A B R) ≤
        (10^11 * (r+1 : ℝ) / Real.log 2) * Real.log p := by
  obtain ⟨P,hP⟩ := threshold_growth r 1 1
  refine ⟨P,?_⟩
  intro p hp _ A B R ha hb hs hd
  obtain ⟨hg,_,_,hf⟩ := hP p hp
  have hn : (-B).Nonempty := by simpa
  have hu := uniform_labels ha hn hd.missing hr
    (h := p - (#A + #B)) (by rw [card_neg]; omega) hg hf
  rw [card_compl,ZMod.card] at hu
  have ht : #A + #B ≤ 1 + #(restricted A B R) + 10^11 * (r+1) * Nat.log 2 p := by omega
  have ht' : (#A : ℝ) + #B ≤ 1 + #(restricted A B R) + 10^11 * (r+1 : ℝ) * Nat.log 2 p := by
    exact_mod_cast ht
  have hlog := mul_le_mul_of_nonneg_left (binary_log_bounds p).1
    (by positivity : 0 ≤ 10^11 * (r+1 : ℝ))
  rw [Real.logb,← mul_div_assoc,← div_mul_eq_mul_div] at hlog
  linarith

/-- The maximum loss has logarithmic order throughout any fixed lower window
of coefficient strictly below r / ln 9. The constants and prime threshold can
depend on the coefficient. -/
theorem small_gap_two_sided (hr : 0 < r) {c : ℝ} (_hc : 0 < c) (hc' : c < r / Real.log 9) :
    ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], ∀ h : ℕ, h + 2 ≤ p → (h : ℝ) ≤ c * Real.log p →
      (∀ (A B : Finset (ZMod p)) R, A.Nonempty → B.Nonempty → #A + #B = p-h →
        Admissible A B R r → (#A : ℝ) + #B - 1 - #(restricted A B R) ≤
          (10^11 * (r+1 : ℝ) / Real.log 2) * Real.log p) ∧
      (∃ (A B : Finset (ZMod p)) (R : Finset (ZMod p × ZMod p)), A.Nonempty ∧ B.Nonempty ∧ #A + #B = p-h ∧
        Admissible A B R r ∧ ((r / Real.log 9 - c) / 2) * Real.log p ≤
          (#A : ℝ) + #B - 1 - #(restricted A B R)) := by
  obtain ⟨P,hP⟩ := uniform_upper hr
  obtain ⟨Q,hQ⟩ := Ternary.small_gap hr hc'
  refine ⟨max P Q,?_⟩
  intro p hp _ h hh hl
  obtain ⟨hp,hq⟩ := max_le_iff.mp hp
  refine ⟨fun A B R ha hb hs hd => hP p hp A B R ha hb (by omega) hd,?_⟩
  obtain ⟨X,Y,D,hx,hy,hs,hd,hlo⟩ := hQ p hq h hh hl
  obtain ⟨R,hR,hmiss⟩ := hd.attain
  refine ⟨X,-Y,R,hx,by simpa,by simpa,hR,hlo.trans ?_⟩
  rw [card_compl,ZMod.card] at hmiss
  rw [card_neg]
  have hnat : #D + #(restricted X (-Y) R) ≤ #X + #Y + h := by
    have hle := card_le_univ (restricted X (-Y) R)
    rw [ZMod.card] at hle
    omega
  have hreal : (#D : ℝ) + #(restricted X (-Y) R) ≤ (#X : ℝ) + #Y + h := by
    exact_mod_cast hnat
  linarith

end Dow
