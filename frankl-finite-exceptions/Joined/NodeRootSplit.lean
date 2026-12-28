module

public import Joined.NodeReverseInterval

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def nodeReverse {m N : ℕ} (π : OrderPair m N) : OrderPair m N :=
  (Fin.revPerm.trans π.1, Fin.revPerm.trans π.2)

theorem node_root_split {m N n a b K g z e : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (π : OrderPair m N) (x y : ℤ)
    (hm : m = (a+b)*K+z) (hn : N+z = (a*g-e)+(b*g-e)) (hxy : x+y = z)
    (ha : 0 ≤ ((a*K:ℕ):ℤ)+x) (hb : 0 ≤ ((b*K:ℕ):ℤ)+y)
    (ha' : 0 ≤ ((a*g-e:ℕ):ℤ)-x) (hb' : 0 ≤ ((b*g-e:ℕ):ℤ)-y) :
    let X := chainBlock (π.1.toEmbedding.trans σ) (π.2.toEmbedding.trans τ) 0 0 (a*K) (a*g-e) x
    let ρ := nodeReverse π
    let Y := chainBlock (ρ.1.toEmbedding.trans σ) (ρ.2.toEmbedding.trans τ) 0 0 (b*K) (b*g-e) y
    Disjoint X Y ∧ X ∪ Y = univ.map σ ∪ univ.map τ := by
  rw [add_mul] at hm
  have h₁ := node_reverse_interval σ π.1 (k := (((a*K:ℕ):ℤ)+x).toNat)
    (l := (((b*K:ℕ):ℤ)+y).toNat) (by omega)
  have h₂ := node_reverse_interval τ π.2 (k := (((a*g-e:ℕ):ℤ)-x).toNat)
    (l := (((b*g-e:ℕ):ℤ)-y).toNat) (by omega)
  dsimp only [chainBlock,nodeReverse] at *
  rw [← h₁.2,← h₂.2] at hd ⊢
  refine ⟨?_,by ac_rfl⟩
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨h₁.1,hd.mono subset_union_left subset_union_right⟩,
    ⟨hd.symm.mono subset_union_left subset_union_right,h₂.1⟩⟩

end Window.Pairs
