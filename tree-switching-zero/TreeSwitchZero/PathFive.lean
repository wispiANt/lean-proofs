module

public import TreeSwitchZero.Assembly

@[expose] public section


/-! Certificate for the path on five vertices.
The vertices in path order are 2,1,0,3,4. Check the supplied signing at 1.
Use Cayley–Hamilton for exact annihilation in the full-degree case. -/
namespace TreeSwitchZero
open Matrix TreeSwitch TreePilot

variable {V : Type} [Fintype V] [DecidableEq V]

def walks (A : Matrix V V ℤ) (s : V → ℤˣ) (d : ℕ) : Matrix V (Fin d) ℤ :=
  Matrix.of fun i j => ((A ^ (j : ℕ)) *ᵥ (fun v => (s v : ℤ))) i

theorem modular_rank (A : Matrix V V ℤ) (s : V → ℤˣ) {d : ℕ}
    (rows : Fin d → V) (L : Matrix (Fin d) (Fin d) (ZMod 1009))
    (h : L * (Int.castRingHom (ZMod 1009)).mapMatrix
      ((walks A s d).submatrix rows id) = 1) :
    LinearIndependent ℝ (fun i : Fin d => (A.map (Int.castRingHom ℝ) ^ (i : ℕ)) *ᵥ val s) := by
  let M := (walks A s d).submatrix rows id
  have hn : M.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det h
    rw [det_mul, ← RingHom.map_det, show ((walks A s d).submatrix rows id).det = 0 from hz,
      map_zero, mul_zero, det_one] at hh
    exact (by decide : (0 : ZMod 1009) ≠ 1) hh
  have hr : ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (M.det : ℝ) ≠ 0
    exact_mod_cast hn
  let res : (V → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.funLeft ℝ ℝ rows
  apply LinearIndependent.of_comp res
  convert linearIndependent_cols_of_det_ne_zero hr using 1
  ext j i
  change ((A.map (Int.castRingHom ℝ) ^ (j : ℕ)) *ᵥ val s) (rows i) =
    (Int.castRingHom ℝ) (((A ^ (j : ℕ)) *ᵥ fun v => (s v : ℤ)) (rows i))
  rw [← Matrix.map_pow]
  simp [mulVec, dotProduct, val]

namespace PathFive

def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,1,0,1,0; 1,0,1,0,0; 0,1,0,0,0; 1,0,0,0,1; 0,0,0,1,0]

def s (i : Fin 5) : ℤˣ := if i = 1 then -1 else 1

def inverse : Matrix (Fin 5) (Fin 5) (ZMod 1009) :=
  !![1008,0,1,0,1; 0,126,756,126,253; 758,756,377,253,377;
     0,883,757,883,252; 252,757,631,252,631]

noncomputable def B := A.map (Int.castRingHom ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem all_roots : ∀ l ∈ (switched B s).charpoly.roots, MainAt (switched B s) l := by
  have sym : A.IsSymm := by
    change A.transpose = A
    decide +kernel
  apply main_of_certificate B (sym.map _) s B.charpoly B.charpoly_monic B.aeval_self_charpoly
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact modular_rank A s id inverse (by decide +kernel)

end PathFive
end TreeSwitchZero
