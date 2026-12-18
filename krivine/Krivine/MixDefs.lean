module
public import Krivine.DiskMixture

@[expose] public section

noncomputable section

namespace Krivine.Mix
open Finset

def rise (a : ℝ) (n : ℕ) := (ascPochhammer ℝ n).eval a

def mass (x : ℝ) (N i : ℕ) :=
  (N.choose i : ℝ) * (rise (x/2) i * rise ((1-x)/2) (N-i)) / rise (1/2) N

def moment (x : ℝ) (k N : ℕ) :=
  ∑ i ∈ range (N+1), mass x N i * ((i : ℝ) / N)^k

def limitMoment (x : ℝ) (k : ℕ) := rise (x/2) k / rise (1/2) k

def support (N : ℕ) := range (N+1) ×ˢ range (N+1)

def weight (x y : ℝ) (N : ℕ) (ij : ℕ × ℕ) := mass x N ij.1 * mass y N ij.2

def node (N : ℕ) (ij : ℕ × ℕ) := ((ij.1 : ℝ)/N) * ((ij.2 : ℝ)/N)

end Krivine.Mix
