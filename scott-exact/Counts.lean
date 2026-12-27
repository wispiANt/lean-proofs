module

public import Target
public import Path

@[expose] public section

noncomputable section
open Finset Function TwoColours
namespace ExactSplit
variable {I : Type} [Fintype I] [DecidableEq I] (r : ℕ) (H : Family I)

def count (b : Bool) (x : Cube I) :=
  2^r * (H.filter fun e => ∀ i ∈ e, x i = b).card

def evenPart (x : Cube I) : ℝ :=
  ((count r H true x : ℝ) + count r H false x)/2 - H.card

def oddPart (x : Cube I) : ℝ :=
  ((count r H true x : ℝ) - count r H false x)/2

theorem failure (h : ¬ Good r H) (x : Cube I) :
    1 ≤ evenPart r H x + |oddPart r H x| := by
  let A := univ.filter fun i => x i = true
  have h' : ¬ (count r H true x ≤ H.card ∧ count r H false x ≤ H.card) := by
    intro hc
    apply h
    refine ⟨A, ?_, ?_⟩
    · simpa [count,A,subset_iff] using hc.1
    · simpa [count,A,subset_iff] using hc.2
  have ha := le_abs_self (oddPart r H x)
  have hb := neg_le_abs (oddPart r H x)
  unfold evenPart oddPart at *
  rcases lt_or_ge H.card (count r H true x) with hp | hp
  · have hh : (H.card:ℝ) + 1 ≤ count r H true x := by exact_mod_cast hp
    linarith
  · have hn := lt_of_not_ge (fun hn => h' ⟨hp,hn⟩)
    have hh : (H.card:ℝ) + 1 ≤ count r H false x := by exact_mod_cast hn
    linarith

theorem increasing (x : Cube I) (i : I) :
    oddPart r H (update x i false) ≤ oddPart r H (update x i true) := by
  have mono (b c : Bool) : count r H b (update x i c) ≤ count r H b (update x i b) := by
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he, fun j hj => ?_⟩
    by_cases hji : j = i
    · simp [hji]
    simpa [update_of_ne hji] using h j hj
  unfold oddPart
  gcongr
  · exact mono true _
  · exact mono false _

theorem end_sign (hr : 0 < r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    (b : Bool) : sign (oddPart r H (fun _ => b)) = spin b := by
  have pos : 0 < (2:ℝ)^r * H.card := by
    have := card_pos.mpr hm
    positivity
  have empty (a : Bool) (hne : b ≠ a) : count r H a (fun _ => b) = 0 := by
    have h : (H.filter fun e => ∀ _i ∈ e, b = a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,h⟩ := mem_filter.mp he
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by rw [hu e he]; exact hr)
      exact hne (h i hi)
    simp [count,h]
  have full : count r H b (fun _ => b) = 2^r * H.card := by simp [count]
  unfold oddPart sign spin
  cases b
  · rw [empty true (by decide), full, ite_eq_right]
    · rfl
    push_cast
    linarith
  · rw [empty false (by decide), full, ite_eq_left]
    · rfl
    push_cast
    linarith

/-- The common and perturbed paths share the same proof. -/
def curve (a : I → ℝ) (t : ℝ) (i : I) := t + (1-t*t)*a i
def velocity (a : I → ℝ) (t : ℝ) (i : I) := 1 - 2*t*a i

def midpoint (a : I → ℝ) := ∑ x, mass (curve a) x 0 * evenPart r H x

def remainder (a : I → ℝ) :=
  let E := fun s => errorTerm (evenPart r H) (oddPart r H) s (curve a) (velocity a)
  ((∫ t in (-1:ℝ)..0, E (-1) t) + (∫ t in (0:ℝ)..1, E 1 t))/2

theorem necessary (hr : 0 < r) (hu : ∀ e ∈ H, e.card = r) (hm : H.Nonempty)
    (bad : ¬ Good r H) (a : I → ℝ) (ha : ∀ i, |a i| ≤ 1/4) :
    1 ≤ midpoint r H a + remainder r H a := by
  refine path (evenPart r H) (oddPart r H) 1 (curve a) (velocity a)
    (increasing r H) (failure r H bad) ?_ ?_ ?_ ?_ ?_ (end_sign r H hr hu hm)
  · intro t ht i
    obtain ⟨hl,hu'⟩ := abs_le.mp (ha i)
    obtain ⟨htl,htu⟩ := ht
    have hn : 0 ≤ 1-t*t := by nlinarith
    unfold curve
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hl hn, sq_nonneg (1+t)]
    · nlinarith [mul_le_mul_of_nonneg_left hu' hn, sq_nonneg (1-t)]
  · intro t ht i
    have h := mul_le_mul (abs_le.mpr ht) (ha i) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [← abs_mul] at h
    unfold velocity
    linarith [(le_abs_self _).trans h]
  · intro t i
    have h := hasDerivAt_id' t
    convert (((h.mul h).const_sub 1).mul_const (a i) |>.add (hasDerivAt_id' t)) using 1
    · funext u
      simp only [curve,Pi.add_apply,Pi.mul_apply]
      ring
    · unfold velocity
      ring
  · intro i
    unfold velocity
    fun_prop
  · intro b i
    cases b <;> norm_num [spin,curve]

end ExactSplit
