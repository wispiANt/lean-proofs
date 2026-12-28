module

public import Joined.NodeCost

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_offset_sizes {K g L b a d e : ℕ} (i : ℤ) (hi : i ∈ Icc (-(L:ℤ)) L)
    (hk : L ≤ K) (hg : L ≤ g) (ha : b*(K+L) ≤ a) (hd : b*(g+L) ≤ d)
    (he : e ≤ b*(g-L)) :
    let k := ((K:ℤ)+i).toNat
    let l := ((g:ℤ)-i).toNat
    let x := (((b*K:ℕ):ℤ)+b*i).toNat
    let y := (((b*g-e:ℕ):ℤ)-b*i).toNat
    k+l = K+g ∧ K-L ≤ k ∧ k ≤ K+L ∧ g-L ≤ l ∧ l ≤ g+L ∧
      (k:ℝ) = K+(i:ℝ) ∧ x = b*k ∧ y+e = b*l ∧ x ≤ a ∧ y ≤ d := by
  intro k l x y
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
  have hk' : (k:ℤ) = K+i := by unfold k;omega
  have hl' : (l:ℤ) = g-i := by unfold l;omega
  have hx : x = b*k := by
    unfold x
    rw [Nat.cast_mul,← mul_add,← hk',← Nat.cast_mul,Int.toNat_natCast]
  have he' := he.trans (Nat.mul_le_mul_left b (Nat.sub_le g L))
  have he'' := he.trans (Nat.mul_le_mul_left b (show g-L ≤ l by omega))
  have hy : y+e = b*l := by
    unfold y
    rw [Nat.cast_sub he',Nat.cast_mul,sub_right_comm,← mul_sub,← hl',← Nat.cast_mul,
      ← Nat.cast_sub he'',Int.toNat_natCast,Nat.sub_add_cancel he'']
  have hw : (k:ℝ) = K+(i:ℝ) := by exact_mod_cast hk'
  have hx' := (Nat.mul_le_mul_left b (by omega : k ≤ K+L)).trans ha
  have hy' := (Nat.mul_le_mul_left b (by omega : l ≤ g+L)).trans hd
  exact ⟨by omega,by omega,by omega,by omega,by omega,hw,hx,hy,by omega,by omega⟩

end Window.Pairs
