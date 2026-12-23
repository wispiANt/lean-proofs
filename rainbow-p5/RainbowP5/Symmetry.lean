module

public import RainbowP5.Row
public import RainbowP5.Raw

@[expose] public section
namespace RainbowP5.Sweep
set_option maxHeartbeats 2000000
variable (h : loop 64 symRow = true)
include h

theorem dp (a b : Label) : slot (tabD a) b = slot (tabD b) a ∧
    bit adj (64*a.val+b.val) = bit adj (64*b.val+a.val) := by
  have ha := get h a.isLt
  unfold symRow at ha
  have hb := get ha b.isLt
  simp only [Bool.and_eq_true,beq_iff_eq] at hb
  exact hb.1

theorem pq (a b c : Label) :
    (slot (tabP a) (64*b.val+c.val) = slot (tabP b) (64*a.val+c.val) ∧
     slot (tabP a) (64*b.val+c.val) = slot (tabP a) (64*c.val+b.val)) ∧
    (slot (tabQ a) (64*b.val+c.val) = slot (tabQ b) (64*a.val+c.val) ∧
     slot (tabQ a) (64*b.val+c.val) = slot (tabQ a) (64*c.val+b.val)) := by
  have ha := get h a.isLt
  unfold symRow at ha
  have hb := get ha b.isLt
  rw [Bool.and_eq_true] at hb
  have hc := get hb.2 c.isLt
  simpa only [trans,Bool.and_eq_true,beq_iff_eq] using hc

theorem pair1 (a b c d : Label) : signedPair a b c d = signedPair b a c d := by
  simp only [signedPair,(dp h a b).1]
theorem pair2 (a b c d : Label) : signedPair a b c d = signedPair a b d c := by
  simp only [signedPair,(dp h c d).2]
theorem triple1 (a b c d : Label) : signedTriple a b c d = signedTriple b a c d := by
  simp only [signedTriple,(pq h a b c).1.1,(pq h a b c).2.1]
theorem triple2 (a b c d : Label) : signedTriple a b c d = signedTriple a c b d := by
  simp only [signedTriple,(pq h a b c).1.2,(pq h a b c).2.2]

theorem firstTwo (a b c d : Label) : signedScore a b c d = signedScore b a c d := by
  unfold signedScore
  rw [pair1 h a b c d,pair2 h c d a b,triple1 h a b c d,triple1 h a b d c]
  omega
theorem middleTwo (a b c d : Label) : signedScore a b c d = signedScore a c b d := by
  unfold signedScore
  rw [pair1 h b c a d,pair2 h a d b c,triple2 h a b c d,triple1 h b c d a]
  omega
theorem lastTwo (a b c d : Label) : signedScore a b c d = signedScore a b d c := by
  unfold signedScore
  rw [pair1 h c d a b,pair2 h a b c d,triple2 h a c d b,triple2 h b c d a]
  omega

def act (p : Nat) (a : Label) : Label :=
  ⟨image p a, Nat.lt_succ_of_le Nat.and_le_right⟩

theorem comm12 (a b c d : Label) : coeff a b c d = coeff b a c d := by
  have e (p : Nat) : contribution p a b c d = contribution p b a c d :=
    firstTwo h (act p a) (act p b) (act p c) (act p d)
  simp only [coeff,e]
theorem comm23 (a b c d : Label) : coeff a b c d = coeff a c b d := by
  have e (p : Nat) : contribution p a b c d = contribution p a c b d :=
    middleTwo h (act p a) (act p b) (act p c) (act p d)
  simp only [coeff,e]
theorem comm34 (a b c d : Label) : coeff a b c d = coeff a b d c := by
  have e (p : Nat) : contribution p a b c d = contribution p a b d c :=
    lastTwo h (act p a) (act p b) (act p c) (act p d)
  simp only [coeff,e]

theorem allPositive (done : loop 64 (fun d => loop (d+1) (slice d)) = true)
    (a b c d : Label) : 0 < coeff a b c d := by
  have insert1 (x y z w : Label) (hy : y.val ≤ z.val) (hz : z.val ≤ w.val) : 0 < coeff x y z w := by
    by_cases e : x.val ≤ y.val
    · exact sound done _ _ _ _ e hy hz w.isLt
    rw [comm12 h]
    by_cases f : x.val ≤ z.val
    · exact sound done _ _ _ _ (by omega) f hz w.isLt
    rw [comm23 h]
    by_cases g : x.val ≤ w.val
    · exact sound done _ _ _ _ hy (by omega) g w.isLt
    rw [comm34 h]
    exact sound done _ _ _ _ hy hz (by omega) x.isLt
  have insert2 (x y z w : Label) (hz : z.val ≤ w.val) : 0 < coeff x y z w := by
    by_cases e : y.val ≤ z.val
    · exact insert1 x y z w e hz
    rw [comm23 h]
    by_cases f : y.val ≤ w.val
    · exact insert1 x z y w (by omega) f
    rw [comm34 h]
    exact insert1 x z w y hz (by omega)
  by_cases e : c.val ≤ d.val
  · exact insert2 a b c d e
  rw [comm34 h]
  exact insert2 a b d c (by omega)

end RainbowP5.Sweep
