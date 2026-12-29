module

public import GeneralPosition.BuildTree
public import GeneralPosition.Descent

@[expose] public section

open Finset
namespace Cascade.Failure
open Binary
variable {d r k : ℕ} (f : Failure d r k)

theorem tree : f.Tree := by
  intro c hc hd t ht ht' J Y L hl hg hf hn hj hm
  have hD : 400000 ≤ transverse f.X f.x := by
    have : 10^36 ≤ 10^36*c^8 := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  obtain ⟨q,hq,hu,hw⟩ := tree_depth hc hd.le
  have hsp : 2*transverse f.X f.x ≤ c*(spare J Y L).card := by
    rw [div_le_iff₀ (by positivity),mul_comm _ (c:ℝ)] at hm
    exact_mod_cast hm
  have htj : transverse f.X f.x ≤ 64*c^2*J.card := by
    exact_mod_cast ht'.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  obtain ⟨m,hly,_,hm'⟩ := build_layers hq hc hD hu hw hj htj (by omega : 1 ≤ q)
    le_rfl hl hg hf hsp (need_le _ _) le_rfl
  rw [Nat.sub_self,show loss 0 = 2048 by rfl] at hm'
  have hh := (widths hq hc hw htj q).2
  rw [Nat.sub_self] at hh
  have he : c*J.card*J.card ≤ 16384*(f.strict J Y).card := by
    apply le_trans (Nat.mul_le_mul hm' hh)
    apply le_trans _ (Nat.mul_le_mul_left 16384 hly.finish)
    ring_nf
    exact le_rfl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (16384:ℝ)]
  apply le_trans _ (show (c:ℝ)*J.card*J.card ≤ 16384*(f.strict J Y).card by exact_mod_cast he)
  gcongr

theorem beyond_finite (hd : 400000 ≤ transverse f.X f.x) : False :=
  f.large_contra hd f.tree

end Cascade.Failure
