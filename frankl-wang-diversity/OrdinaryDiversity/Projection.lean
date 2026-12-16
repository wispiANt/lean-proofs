module

public import OrdinaryDiversity.ShadowStepLayer
public import OrdinaryDiversity.MachineRank

@[expose] public section

namespace FranklWang

theorem projection {n t : ℕ} {F : Family n} (hf : intersecting F)
    (hk : 4 ≤ t) (hn : 2*t < n) : Replay.ProjectionData F t :=
  Slice.projection_of_layer hf hk hn (Slice.projected_layer _ _) (fun _ => Slice.projected_layer _ _)

end FranklWang
