module

public import NearHalf.Challenge
public import EF.Biased
public import EF.Optimizers

@[expose] public section

/-! The common terminal block. All appeals to the EF bounds are at the fair bias. -/
open EF Finset
open EF.Weighted (peaks peak_iff exists_peak below eq_score)
noncomputable section
namespace NearHalf
variable {r t H a : ℕ}

theorem scale_single (fit : t+r*a ≤ H) :
    (1/2 : ℝ)^H * single (odds (1/2)) r H t a = V r t a := by
  have he : H-t-r*a + (t+r*a) = H := by omega
  rw [show odds (1/2) = 1 by norm_num [odds]]
  simp only [single,S,one_pow,mul_one,
    show (1:ℝ)+1 = 2 by norm_num,V,one_div,inv_pow]
  rw [← mul_assoc, inv_mul_eq_div, div_mul_eq_mul_div, div_eq_div_iff
    (by positivity) (by positivity)]
  conv_rhs => rhs; rw [← he, pow_add]
  ring

/-- Once the maximizers fit, truncation loses none and adds none. -/
theorem terminal_peaks {I : Finset ℕ} (hr : 3 ≤ r) (hn : t ≤ H)
    (hi : Peaks r t I) (fit : ∀ a ∈ I, t+r*a ≤ H) :
    peaks ((H-t)/r) (single (odds (1/2)) r H t) = I := by
  have pos : 0 < r := by omega
  have feas (b) : b ≤ (H-t)/r ↔ t+r*b ≤ H := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm b]; omega
  let g := single (odds (1/2)) r H t
  have cmp {b c} (hb : t+r*b ≤ H) (hc : t+r*c ≤ H) :
      g b ≤ g c ↔ V r t b ≤ V r t c := by
    rw [← scale_single hb,← scale_single hc,mul_le_mul_iff_right₀ (by positivity)]
  ext b
  rw [peak_iff]
  constructor
  · rintro ⟨hb,hm⟩
    obtain ⟨c,hc⟩ := hi.1
    exact (hi.2 b).mpr fun d => ((hi.2 c).mp hc d).trans
      ((cmp (fit c hc) ((feas b).mp hb)).mp
        ((below ((feas c).mpr (fit c hc))).trans hm))
  · intro hb
    obtain ⟨c,hc⟩ := exists_peak ((H-t)/r) g
    obtain ⟨hc,hm⟩ := peak_iff.mp hc
    exact ⟨(feas b).mpr (fit b hb),hm.trans
      ((cmp ((feas c).mp hc) (fit b hb)).mpr ((hi.2 b).mp hb c))⟩

theorem equal_caps (hr : 0 < r) {c : Fin r → ℕ} (h : Balanced (r*a) c) :
    ∀ i, c i = a := by
  obtain ⟨S,hs,he⟩ := h.describe hr
  have empty : S = ∅ := card_eq_zero.mp (hs.trans (Nat.mul_mod_right _ _))
  simpa [empty,Nat.mul_div_cancel_left _ hr] using he

def productMass (p : ℝ) (F : Fin r → Family H) := ∏ i, μ p (F i)

/-- Divisibility excludes EF's incomplete group. The same core works in every row. -/
theorem terminal {I : Finset ℕ} (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ H)
    (hd : r ∣ H-t) (hi : Peaks r t I) (fit : ∀ a ∈ I, t+r*a ≤ H)
    (ha : a ∈ I) (F : Fin r → Family H) (cross : Cross t F) :
    productMass (1/2) F ≤ V r t a ^ r ∧
    (productMass (1/2) F = V r t a ^ r ↔
      ∃ b ∈ I, ∃ C : PointSet H, C.card = t+r*b ∧ ∀ i, F i = omissions C b) := by
  let q := odds (1/2)
  let f := score q r H t
  let g := single q r H t
  let B := best (H-t) f
  have pos : 0 < r := by omega
  have opt := EF.optimizers r H t hr ht hn (1/2) (by norm_num) le_rfl
  have classify : ∀ l ∈ peaks (H-t) f, ∃ b ∈ I, l = H-t-r*b := by
    intro l hl
    rcases opt.2.2.1 l hl with h|h
    · exact (h.2 hd).elim
    rw [← terminal_peaks hr hn hi fit]
    exact h
  have common (b) (hb : b ∈ I) : g b = best ((H-t)/r) g := by
    rw [← terminal_peaks hr hn hi fit] at hb
    exact (mem_filter.mp hb).2
  have value (b) (hb : b ∈ I) : f (H-t-r*b) = B := by
    obtain ⟨l,hl⟩ := exists_peak (H-t) f
    obtain ⟨c,hc,rfl⟩ := classify l hl
    have eq : single q r H t b = single q r H t c := (common b hb).trans (common c hc).symm
    have fb := fit b hb
    have fc := fit c hc
    change score q r H t _ = B
    rw [eq_score hr hn (by omega : r*b ≤ H-t),eq,
      ← eq_score hr hn (by omega : r*c ≤ H-t)]
    exact (mem_filter.mp hl).2
  have va := fit a ha
  have norm : (1/2 : ℝ)^(H*r)*B = V r t a ^ r := by
    rw [← value a ha,← scale_single va,mul_pow,pow_mul]
    unfold f q
    rw [eq_score hr hn (by omega : r*a ≤ H-t)]
  have ef := (EF.biased_theorem r H t hr ht hn (1/2) (by norm_num) le_rfl).1 F cross
  rw [← norm]
  refine ⟨ef.1,ef.2.trans ?_⟩
  constructor
  · rintro ⟨l,hl,he,C,hC,c,hc,hF⟩
    obtain ⟨b,hb,rfl⟩ := classify l (mem_filter.mpr
      ⟨mem_range.mpr (by omega),he⟩)
    have hfit := fit b hb
    rw [show H-t-(H-t-r*b) = r*b by omega] at hc
    exact ⟨b,hb,C,by omega,fun i => by rw [hF i,equal_caps pos hc i]⟩
  · rintro ⟨b,hb,C,hC,hF⟩
    have hfit := fit b hb
    refine ⟨H-t-r*b,Nat.sub_le _ _,value b hb,C,by omega,fun _ => b,?_,hF⟩
    exact ⟨by simp [show H-t-(H-t-r*b) = r*b by omega],fun _ _ => by simp⟩
end NearHalf
