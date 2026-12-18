module
public import Krivine.Budgets

@[expose] public section

noncomputable section
namespace Krivine
open PowerSeries

theorem unit_iff {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (1-a)*(1-b) = 1 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor
    · nlinarith [ha.1, ha.2, hb.1]
    · nlinarith [hb.1, hb.2, ha.1]
  · rintro ⟨rfl,rfl⟩; norm_num

theorem identity_summable : AtOne X := by
  unfold AtOne
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [term, coeff_X, hn]

def Interior : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 →
    x*y < 1 → ∀ c, Inverts x y c → (0 < x*y → AtOne c) ∧ Saving x y c

theorem reduction (hinter : Interior) (a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let x := 1 - a
    let y := 1 - b
    (∃! c, Inverts x y c) ∧
    ∀ c, Inverts x y c →
      PowerSeries.coeff 1 c = 1 ∧ PowerSeries.coeff 3 c = -(x*y)/6 ∧
      (x*y = 0 → c = PowerSeries.X) ∧
      (x*y = 1 → ∀ i : ℕ, PowerSeries.coeff (2*i) c = 0 ∧
        PowerSeries.coeff (2*i+1) c = (-1 : ℝ)^i / (Nat.factorial (2*i+1) : ℝ)) ∧
      (∃! r, Level c r) ∧
      ∀ r, Level c r → Real.arsinh 1 ≤ r ∧ (r = Real.arsinh 1 ↔ a = 0 ∧ b = 0) := by
  intro x y
  refine ⟨unique x y, ?_⟩
  intro c hc
  obtain ⟨h1,h3⟩ := low hc
  have hx : x ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩
  have hy : y ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hb.2,sub_le_self _ hb.1⟩
  have hu : x*y = 1 ↔ a = 0 ∧ b = 0 := unit_iff ha hb
  have hs : x*y = 1 → SineCoeffs c := by
    intro he
    obtain ⟨ha0,hb0⟩ := hu.mp he
    apply sine_coeffs _ Mix.endpoint
    simpa [x,y,ha0,hb0] using hc
  refine ⟨h1,h3,zero_case hc,hs,?_⟩
  rcases ((mul_le_mul_of_nonneg_right hx.2 hy.1).trans ((one_mul y).le.trans hy.2)).eq_or_lt with ht | ht
  · have hl := level_sine (hs ht)
    exact ⟨⟨_,hl,fun _ hr => unique_level hc hr hl⟩, fun _ hr =>
      ⟨(unique_level hc hr hl).ge, iff_of_true (unique_level hc hr hl) (hu.mp ht)⟩⟩
  obtain ⟨hconv,hsave⟩ := hinter x y hx hy ht c hc
  have hsum : AtOne c := by
    rcases (mul_nonneg hx.1 hy.1).eq_or_lt with hz | hz
    · rw [zero_case hc hz.symm]; exact identity_summable
    · exact hconv hz
  refine ⟨level_exists hc hsum, fun r hr => ?_⟩
  have h := above hsave ht hr
  exact ⟨h.le, iff_of_false h.ne' (mt hu.mpr ht.ne)⟩

end Krivine
