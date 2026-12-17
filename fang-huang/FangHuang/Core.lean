module
public import FangHuang.Definitions

@[expose] public section

namespace FangHuang

variable {n : ℕ}

noncomputable def chi (s : Finset (Fin n)) (x : Vertex n) : ℝ :=
  ∏ i ∈ s, if x i then (-1 : ℝ) else 1

noncomputable def mass (F : Finset (Vertex n)) (s : Finset (Fin n)) : ℝ :=
  (∑ x ∈ F, chi s x) ^ 2

noncomputable def eig (a : ℕ → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ x : Vertex n, -a (hammingDist x (fun _ => false)) * chi s x

end FangHuang
