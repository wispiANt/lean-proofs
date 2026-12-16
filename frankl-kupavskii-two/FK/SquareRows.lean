module

public import FK.SquareDefs
@[expose] public section

namespace FK.Cert

noncomputable def cut (k a p : ℝ) := mLo k a + (mHi k a - mLo k a)*p/100

def row (k : ℕ) (l r M : ℝ) : Prop :=
  k = 7 ∧ ((l=0 ∧ r=40 ∧ M=460/1000) ∨ (l=40 ∧ r=60 ∧ M=370/1000) ∨
    (l=60 ∧ r=70 ∧ M=350/1000) ∨ (l=70 ∧ r=75 ∧ M=335/1000) ∨
    (l=75 ∧ r=80 ∧ M=320/1000) ∨ (l=80 ∧ r=85 ∧ M=310/1000) ∨
    (l=85 ∧ r=100 ∧ M=295/1000)) ∨
  k = 8 ∧ ((l=0 ∧ r=50 ∧ M=510/1000) ∨ (l=50 ∧ r=100 ∧ M=395/1000)) ∨
  (l=0 ∧ r=50 ∨ l=50 ∧ r=100) ∧ (k = 9 ∧ M=460/1000 ∨
    10 ≤ k ∧ k ≤ 12 ∧ M=495/1000 ∨ 13 ≤ k ∧ k ≤ 19 ∧ M=520/1000)

end FK.Cert
