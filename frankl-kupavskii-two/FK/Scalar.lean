module

public import EMC.CertificateDefs
public import FK.Basic

@[expose] public section

noncomputable section
namespace FK

def density (k : ℕ) : ℝ := ((hmSize (3*k+1) k : ℝ)+1) / ((3*k+1).choose k : ℝ)
def cap (k : ℕ) : ℝ := (if k ≤ 8 then 428 else if k = 9 then 431 else 470 : ℝ)/1000
def coordCap (k : ℕ) : ℝ := (3*(k:ℝ))/(2*k+1)*(1-density k)

end FK
