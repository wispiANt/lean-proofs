module

public import BoundedTail
public import Single

@[expose] public section

open Set TwoColours TwoColours.Binomial
noncomputable section
namespace AllColours.Bounded.Data
variable {r k i : ℕ} {a b d w v p : ℝ} (P : Data r a b d w) (R : ℝ → ℝ)

def ordinary (i : ℕ) (v : ℝ) :=
  let z := eta P.clock v
  P.pref v * max 0 (P.A v * (1-z-slope a w v) * prob (r-1-1) i z +
    P.signed v / (↑(r-1:ℕ):ℝ) * Binomial.tail (r-1) i z)

def transfer (i : ℕ) (p v : ℝ) :=
  P.pref v * slope a w v * ((r-1-1).choose i:ℝ) *
    (1-eta P.clock v)^(r-1-1-i) * P.future i p v * P.fee R i p v

lemma single (hi : i < r-1) (p v : ℝ) :
    P.early R 1 i p v = P.ordinary i v + P.transfer R i p v := by
  have hn : (0:ℝ) < ↑(r-1:ℕ) := by exact_mod_cast (show 0 < r-1 by omega)
  simp only [early,ordinary,transfer,mult,ord,extra,show 1+i-1 = i by omega,
    Nat.sub_self,pow_zero,div_one,Nat.cast_one,mul_one,
    show r-1-i-1 = r-1-1-i by omega,prob,tail_eq hi]
  rw [mul_assoc,mul_add,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero,mul_add]
  apply congrArg₂ (· + ·)
  · congr 2
    field_simp
  · ring

lemma late_mass (hp : p ∈ Ioo (0:ℝ) 1)
    (h : 2 ≤ k+i ∨ p ≤ a) :
    P.late R k i p = P.A p * R p * (eta P.clock p / P.clock.h p)^k *
      prob (r-1-k) i (eta P.clock p) := by
  have hz : (P.rates R).z (k+i) p = 1-P.clock.h p := by
    simp only [rates]
    split
    · have h' : p ≤ a := h.resolve_left (by omega)
      rw [show P.clock.h p = P.clock.h a from (P.left h').1.trans (P.left le_rfl).1.symm]
    · rfl
  have hq := sub_pos.mpr hp.2
  have he : (1-P.clock.h p)/(1-p) = 1-eta P.clock p := by
    unfold eta; field_simp; ring
  rw [late,ell,hz,he,show r-1-(k+i) = r-1-k-i by omega,
    show ratio P.clock (P.rates R) a b p = P.A p from rfl,
    show (P.rates R).R p = R p from rfl,prob,pow_add,div_pow]
  ring

lemma late_zero (p : ℝ) :
    P.late R 1 0 p = P.A p * R p * (eta P.clock p / P.clock.h p) *
      ((1-P.clock.h a)/(1-p))^(r-1-1) := by
  simp only [late,ell,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.add_zero,pow_one,
    show ratio P.clock (P.rates R) a b p = P.A p from rfl,
    show (P.rates R).R p = R p from rfl,show (P.rates R).z 1 p = 1-P.clock.h a from rfl]
  ring

end AllColours.Bounded.Data
