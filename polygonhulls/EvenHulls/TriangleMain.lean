module
public import EvenHulls.TriangleCasesA
public import EvenHulls.TriangleCasesB
public import EvenHulls.TriangleCasesC
public import EvenHulls.TriangleEight
public import EvenHulls.StarFive
public import EvenHulls.CloneSeven
public import EvenHulls.CloneGrid

@[expose] public section
noncomputable section
namespace EvenHulls.Triangle

def exceptional (m s : ℕ) :=
  (s=3 ∧ (m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=10 ∨ m=12)) ∨ (s=4 ∧ (m=5 ∨ m=6))

set_option maxHeartbeats 800000 in
theorem ordinary_comparison {m s : ℕ} (hm : 5 ≤ m) (hs : 3 ≤ s)
    (he : ¬exceptional m s) : Comparison m s := by
  by_cases h : covered m s
  · exact comparison h
  unfold covered at h
  unfold exceptional at he
  by_cases h₅ : m = 5
  · subst m
    exact comparison_five (by omega)
  by_cases h₇ : m = 7
  · subst m
    exact seven_comparison (by omega)
  have hs' : s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=8 ∨ s=9 := by omega
  rcases hs' with rfl|rfl|rfl|rfl|rfl|rfl
  · have hm' : m=9 ∨ m=11 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 := by omega
    rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Approx.cert_9_3
    · exact Approx.cert_11_3
    · exact Approx.cert_13_3
    · exact Approx.cert_14_3
    · exact Approx.cert_15_3
    · exact Approx.cert_16_3
    · exact Approx.cert_17_3
    · exact Approx.cert_18_3
    · exact Approx.cert_19_3
  · have hm' : m=8 ∨ m=9 ∨ m=10 ∨ m=11 := by omega
    rcases hm' with rfl|rfl|rfl|rfl
    · exact Approx.cert_8_4
    · exact Approx.cert_9_4
    · exact Approx.cert_10_4
    · exact Approx.cert_11_4
  · have hm' : m=8 ∨ m=9 := by omega
    rcases hm' with rfl|rfl
    · exact Approx.cert_8_5
    · exact Approx.cert_9_5
  · have hm' : m=8 := by omega
    rcases hm' with rfl
    · exact Approx.cert_8_6
  · have hm' : m=8 := by omega
    rcases hm' with rfl
    · exact Approx.cert_8_8
  · have hm' : m=8 := by omega
    rcases hm' with rfl
    · exact Approx.cert_8_9

theorem grid_spoke {m : ℕ} {u : Point} (hu : u ∈ grid m 0 0) (a : ℕ) :
    dot ((a:ℝ) • u) ((a:ℝ) • u) = (a:ℝ)^2 := by
  obtain ⟨i,_,rfl⟩ := hu
  exact spoke_sq _ _

theorem ordinary_triangle {m a b c : ℕ} (hm : 5 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : ¬exceptional m (a+b+c))
    {u v w : Point} (hu : u ∈ grid m 0 0) (hv : v ∈ grid m 0 0) (hw : w ∈ grid m 0 0) :
    let x := (a:ℝ) • u
    let y := (b:ℝ) • v
    let z := (c:ℝ) • w
    ∃ q ∈ scores m (a+b+c), det (x-y) (y-z) / 2 + gridSupport m (x-y) +
      gridSupport m (y-z) + gridSupport m (z-x) ≤ base m * ↑(a+b+c) + q := by
  obtain ⟨q,hq,hq'⟩ := ordinary_comparison hm (by omega) he
  have hf (d : Point) : ∃ p ∈ cell m (radius m) 0 (-alpha m), gridSupport m d ≤ det d p := by
    obtain ⟨p,hp,h⟩ := (gridSupport_max (show 4 ≤ m by omega) d).1
    exact ⟨p,hp,h.ge⟩
  exact ⟨q,hq,(integral_bound (by omega) ha hb hc hf
    (grid_spoke hu a) (grid_spoke hv b) (grid_spoke hw c)).trans hq'⟩

end EvenHulls.Triangle
