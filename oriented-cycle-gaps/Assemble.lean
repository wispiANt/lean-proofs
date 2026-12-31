module

public import StageLift
public import Split
public import Initial
public import Sparse

@[expose] public section

namespace YK3
open Finset
open scoped Classical
noncomputable section

theorem separated {k : ℕ} (hk : 3 ≤ k) {C : ℝ} (hc : 0 < C) (hlt : C < threshold k) :
    ∃ B : Base k, ∃ S : B.Stage, S.expensive C := by
  obtain ⟨G,gap⟩ := initial_net hk hc hlt
  obtain ⟨T,ft,nt,m,flat,h⟩ := G.split hk hc gap
  exact flat.initial h

theorem preservation {k : ℕ} (hk : 3 ≤ k) {C : ℝ} (hc : 0 < C) (B : Base k) :
    B.Preserves C := by
  intro S hs w _ free
  obtain ⟨ρ,hρ,trans⟩ := S.net.transfer (by omega) (Transfer.counting_sparse hk)
    hc.le (S.net_expensive hs)
  refine ⟨ρ,hρ,?_⟩
  intro F reg
  let : Nonempty (Fin F.t) := ⟨⟨0,F.pos⟩⟩
  let m := S.matrix w F
  let G := S.net.lift m
  have gap : G.Expensive C := trans m (S.matrix_nonneg w F)
    (S.matrix_cut w F hρ reg) (S.matrix_good w F reg free)
  obtain ⟨T,ft,nt,v,flat,h⟩ := G.split hk hc gap
  let H := G.lift v
  let p : H.V → Fin S.size := fun u => u.1.1
  let a : H.V → Fin F.t := fun u => u.1.2
  refine S.realize w F H flat h p a ?_ ?_ ?_ ?_
  · intro e
    exact e.val.1.val.1.property
  · intro e he
    have hu : S.restricted w e.val.1.val.1 := he
    have hp : 0 < S.matrix w F e.val.1.val.1 e.val.1.val.2 := e.val.1.property
    rw [Base.Stage.matrix,ite_eq_left hu,Fiber.density] at hp
    split at hp
    · assumption
    · exact (lt_irrefl _ hp).elim
  · intro e
    rfl
  · intro z hz
    exact hz.1.1.2

theorem construction : Construction :=
  assemble (fun _ hk _ hc hlt => separated hk hc hlt) sparse_supply
    (fun _ hk _ hc _ B => preservation hk hc B)

theorem full : Target := target_of_construction construction
end
end YK3
