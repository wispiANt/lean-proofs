module
public import OneSixteenth.Uniform.Final
public import OneSixteenth.Finite

@[expose] public section


/-! # The family form

For a down-closed `F` at density `1/16` and `n ≥ 60`, the family facts `0 ≤ τ ≤ 1` (General.lean)
and `n·W_n ≤ W_1` (`top_le`, OneEighth) are discharged. The hypothesis `hpad` is exactly the
conclusion of `pad_sign` (Uniform/Pad.lean). Main.lean supplies both facts. -/
namespace FangHuang
open Finset
variable {n : ℕ}

theorem uniform_family (F : Finset (Vertex n)) (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F)
    (hn : 60 ≤ n) (t : ℕ) (h3 : 3 ≤ t) (h4 : t + 4 ≤ n) (ha : FarAlt n (lev F))
    (hpad : lev F 1 + 3/16 * tau F ≤ 4) : Good n t (lev F) := by
  have hτ0 := tau_nonneg16 F hF
  have hτ1 := tau_le_one16 F hF hd
  have htop := top_le F hd
  unfold tau at hτ0 hτ1 hpad
  exact uniform_good_all n t hn h3 h4 (lev F) (base_of_downClosed F hF hd) ha hτ0 hτ1 hpad
    (by linarith [mul_comm (lev F n) (n:ℝ)])

end FangHuang
