module

public import InducedPlanar.Fan

@[expose] public section

/- Finite link certificates. Each noCross invocation contracts four
   explicitly displayed arcs. The noFan invocations test four neighbors
   in path order. The unused constraints have been pruned. -/
open SimpleGraph List
namespace PlanarTuran
variable {V : Type} {G : SimpleGraph V} {m : Prop}
set_option maxHeartbeats 4000000

theorem check6 {x v0 v1 v2 v3 v4 v5 : V}
    (hp : G.IsWagnerPlanar) (hf : G.IsInducedSubgraphFree (fan m))
    (hn : [v0,v1,v2,v3,v4,v5].Nodup) (ch : Closed G [v0,v1,v2,v3,v4,v5])
    (hx : ∀ y ∈ [v0,v1,v2,v3,v4,v5], G.Adj x y) :
    (G.Adj v0 v2 ∧ ¬G.Adj v0 v3 ∧ G.Adj v0 v4 ∧ ¬G.Adj v1 v3 ∧ ¬G.Adj v1 v4 ∧ ¬G.Adj v1 v5 ∧ G.Adj v2 v4 ∧ ¬G.Adj v2 v5 ∧ ¬G.Adj v3 v5) ∨
      (¬G.Adj v0 v2 ∧ ¬G.Adj v0 v3 ∧ ¬G.Adj v0 v4 ∧ G.Adj v1 v3 ∧ ¬G.Adj v1 v4 ∧ G.Adj v1 v5 ∧ ¬G.Adj v2 v4 ∧ ¬G.Adj v2 v5 ∧ G.Adj v3 v5) := by
  have nd := nodup_cons.mpr (And.intro (fun h => (hx x h).ne rfl) hn)
  have a0 := hx v0 mem_cons_self
  have a1 := hx v1 (mem_cons_of_mem _ mem_cons_self)
  have a2 := hx v2 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
  have a3 := hx v3 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))
  have a4 := hx v4 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))
  have a5 := hx v5 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
  have c0124 := noCross (A := [v0]) (B := [v1]) (C := [v2,v3])
    (D := [v4,v5]) hp nd ch a0 a1 a2 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0125 := noCross (A := [v0]) (B := [v1]) (C := [v2,v3,v4])
    (D := [v5]) hp nd ch a0 a1 a2 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0134 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3])
    (D := [v4,v5]) hp nd ch a0 a1 a3 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0135 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3,v4])
    (D := [v5]) hp nd ch a0 a1 a3 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0234 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3])
    (D := [v4,v5]) hp nd ch a0 a2 a3 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0235 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3,v4])
    (D := [v5]) hp nd ch a0 a2 a3 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0245 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4])
    (D := [v5]) hp nd ch a0 a2 a4 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0345 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4])
    (D := [v5]) hp nd ch a0 a3 a4 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c1234 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3])
    (D := [v4,v5]) hp nd ch a1 a2 a3 a4 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1235 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3,v4])
    (D := [v5]) hp nd ch a1 a2 a3 a5 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1245 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4])
    (D := [v5]) hp nd ch a1 a2 a4 a5 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1345 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4])
    (D := [v5]) hp nd ch a1 a3 a4 a5 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have f0134 := noFan hf a0 a1 a3 a4
  have f0523 := noFan hf a0 a5 a2 a3
  have f1245 := noFan hf a1 a2 a4 a5
  have f0123 := noFan hf a0 a1 a2 a3
  have f0432 := noFan hf a0 a4 a3 a2
  have f0543 := noFan hf a0 a5 a4 a3
  have f1043 := noFan hf a1 a0 a4 a3
  have f1054 := noFan hf a1 a0 a5 a4
  have f1234 := noFan hf a1 a2 a3 a4
  have f1345 := noFan hf a1 a3 a4 a5
  have chain := isChain_cons_append_singleton_iff_forall₂.mpr (show Forall₂ G.Adj [v0,v1,v2,v3,v4,v5] [v1,v2,v3,v4,v5,v0] from ch)
  simp only [cons_append,nil_append,isChain_cons_cons] at chain
  simp only [nodup_cons,mem_cons,not_or] at hn
  have s01 : G.Adj v0 v1 ↔ G.Adj v1 v0 := adj_comm G _ _
  have s23 : G.Adj v2 v3 ↔ G.Adj v3 v2 := adj_comm G _ _
  have s24 : G.Adj v2 v4 ↔ G.Adj v4 v2 := adj_comm G _ _
  have s25 : G.Adj v2 v5 ↔ G.Adj v5 v2 := adj_comm G _ _
  have s34 : G.Adj v3 v4 ↔ G.Adj v4 v3 := adj_comm G _ _
  have s35 : G.Adj v3 v5 ↔ G.Adj v5 v3 := adj_comm G _ _
  have s45 : G.Adj v4 v5 ↔ G.Adj v5 v4 := adj_comm G _ _
  have s05 : G.Adj v0 v5 ↔ G.Adj v5 v0 := adj_comm G _ _
  simp only [← s05, ← s01, ← s23, ← s24, ← s25, ← s34, ← s35, ← s45] at chain f0134 f0523 f1245 f0123 f0432 f0543 f1043 f1054 f1234 f1345
  clear s05 s01 s23 s24 s25 s34 s35 s45
  grind +splitImp (splits := 60) only

theorem check7 {x v0 v1 v2 v3 v4 v5 v6 : V}
    (hp : G.IsWagnerPlanar) (hf : G.IsInducedSubgraphFree (fan m))
    (hn : [v0,v1,v2,v3,v4,v5,v6].Nodup) (ch : Closed G [v0,v1,v2,v3,v4,v5,v6])
    (hx : ∀ y ∈ [v0,v1,v2,v3,v4,v5,v6], G.Adj x y) :
    False := by
  have nd := nodup_cons.mpr (And.intro (fun h => (hx x h).ne rfl) hn)
  have a0 := hx v0 mem_cons_self
  have a1 := hx v1 (mem_cons_of_mem _ mem_cons_self)
  have a2 := hx v2 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
  have a3 := hx v3 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))
  have a4 := hx v4 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))
  have a5 := hx v5 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
  have a6 := hx v6 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))))
  have c0123 := noCross (A := [v0]) (B := [v1]) (C := [v2])
    (D := [v3,v4,v5,v6]) hp nd ch a0 a1 a2 a3 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0124 := noCross (A := [v0]) (B := [v1]) (C := [v2,v3])
    (D := [v4,v5,v6]) hp nd ch a0 a1 a2 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0125 := noCross (A := [v0]) (B := [v1]) (C := [v2,v3,v4])
    (D := [v5,v6]) hp nd ch a0 a1 a2 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0135 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3,v4])
    (D := [v5,v6]) hp nd ch a0 a1 a3 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0136 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3,v4,v5])
    (D := [v6]) hp nd ch a0 a1 a3 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0146 := noCross (A := [v0]) (B := [v1,v2,v3]) (C := [v4,v5])
    (D := [v6]) hp nd ch a0 a1 a4 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0235 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3,v4])
    (D := [v5,v6]) hp nd ch a0 a2 a3 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0236 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3,v4,v5])
    (D := [v6]) hp nd ch a0 a2 a3 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0245 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4])
    (D := [v5,v6]) hp nd ch a0 a2 a4 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0246 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4,v5])
    (D := [v6]) hp nd ch a0 a2 a4 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0356 := noCross (A := [v0,v1,v2]) (B := [v3,v4]) (C := [v5])
    (D := [v6]) hp nd ch a0 a3 a5 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c1236 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3,v4,v5])
    (D := [v6]) hp nd ch a1 a2 a3 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1246 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4,v5])
    (D := [v6]) hp nd ch a1 a2 a4 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1346 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4,v5])
    (D := [v6]) hp nd ch a1 a3 a4 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1356 := noCross (A := [v0,v1,v2]) (B := [v3,v4]) (C := [v5])
    (D := [v6]) hp nd ch a1 a3 a5 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have f0134 := noFan hf a0 a1 a3 a4
  have f0145 := noFan hf a0 a1 a4 a5
  have f0623 := noFan hf a0 a6 a2 a3
  have f1256 := noFan hf a1 a2 a5 a6
  have c0134 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3])
    (D := [v4,v5,v6]) hp nd ch a0 a1 a3 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0234 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3])
    (D := [v4,v5,v6]) hp nd ch a0 a2 a3 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0345 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4])
    (D := [v5,v6]) hp nd ch a0 a3 a4 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c1234 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3])
    (D := [v4,v5,v6]) hp nd ch a1 a2 a3 a4 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1345 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4])
    (D := [v5,v6]) hp nd ch a1 a3 a4 a5 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := [v6]) hp nd ch a1 a4 a5 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c2456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := [v6]) hp nd ch a2 a4 a5 a6 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)) mem_cons_self mem_cons_self mem_cons_self
  have c3456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := [v6]) hp nd ch a3 a4 a5 a6 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))) mem_cons_self mem_cons_self mem_cons_self
  have f0123 := noFan hf a0 a1 a2 a3
  have f0245 := noFan hf a0 a2 a4 a5
  have f0432 := noFan hf a0 a4 a3 a2
  have f0543 := noFan hf a0 a5 a4 a3
  have f0654 := noFan hf a0 a6 a5 a4
  have f1043 := noFan hf a1 a0 a4 a3
  have f1054 := noFan hf a1 a0 a5 a4
  have f1234 := noFan hf a1 a2 a3 a4
  have f1345 := noFan hf a1 a3 a4 a5
  have chain := isChain_cons_append_singleton_iff_forall₂.mpr (show Forall₂ G.Adj [v0,v1,v2,v3,v4,v5,v6] [v1,v2,v3,v4,v5,v6,v0] from ch)
  simp only [cons_append,nil_append,isChain_cons_cons] at chain
  simp only [nodup_cons,mem_cons,not_or] at hn
  have s01 : G.Adj v0 v1 ↔ G.Adj v1 v0 := adj_comm G _ _
  have s23 : G.Adj v2 v3 ↔ G.Adj v3 v2 := adj_comm G _ _
  have s24 : G.Adj v2 v4 ↔ G.Adj v4 v2 := adj_comm G _ _
  have s26 : G.Adj v2 v6 ↔ G.Adj v6 v2 := adj_comm G _ _
  have s34 : G.Adj v3 v4 ↔ G.Adj v4 v3 := adj_comm G _ _
  have s35 : G.Adj v3 v5 ↔ G.Adj v5 v3 := adj_comm G _ _
  have s36 : G.Adj v3 v6 ↔ G.Adj v6 v3 := adj_comm G _ _
  have s45 : G.Adj v4 v5 ↔ G.Adj v5 v4 := adj_comm G _ _
  have s46 : G.Adj v4 v6 ↔ G.Adj v6 v4 := adj_comm G _ _
  have s56 : G.Adj v5 v6 ↔ G.Adj v6 v5 := adj_comm G _ _
  have s06 : G.Adj v0 v6 ↔ G.Adj v6 v0 := adj_comm G _ _
  simp only [← s06, ← s01, ← s23, ← s24, ← s26, ← s34, ← s35, ← s36, ← s45, ← s46, ← s56] at chain f0134 f0145 f0623 f1256 f0123 f0245 f0432 f0543 f0654 f1043 f1054 f1234 f1345
  clear s06 s01 s23 s24 s26 s34 s35 s36 s45 s46 s56
  grind +splitImp (splits := 60) only

theorem check8 {x v0 v1 v2 v3 v4 v5 v6 v7 : V} {t : List V}
    (hp : G.IsWagnerPlanar) (hf : G.IsInducedSubgraphFree (fan m))
    (hn : (v0::v1::v2::v3::v4::v5::v6::v7::t).Nodup) (ch : Closed G (v0::v1::v2::v3::v4::v5::v6::v7::t))
    (hx : ∀ y ∈ (v0::v1::v2::v3::v4::v5::v6::v7::t), G.Adj x y) :
    False := by
  have nd := nodup_cons.mpr (And.intro (fun h => (hx x h).ne rfl) hn)
  have a0 := hx v0 mem_cons_self
  have a1 := hx v1 (mem_cons_of_mem _ mem_cons_self)
  have a2 := hx v2 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))
  have a3 := hx v3 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))
  have a4 := hx v4 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))
  have a5 := hx v5 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
  have a6 := hx v6 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))))
  have a7 := hx v7 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))))
  have c0246 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4,v5])
    (D := (v6::v7::t)) hp nd ch a0 a2 a4 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0247 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4,v5,v6])
    (D := (v7::t)) hp nd ch a0 a2 a4 a7 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0256 := noCross (A := [v0,v1]) (B := [v2,v3,v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a0 a2 a5 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0257 := noCross (A := [v0,v1]) (B := [v2,v3,v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a0 a2 a5 a7 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0346 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4,v5])
    (D := (v6::v7::t)) hp nd ch a0 a3 a4 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0347 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4,v5,v6])
    (D := (v7::t)) hp nd ch a0 a3 a4 a7 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0356 := noCross (A := [v0,v1,v2]) (B := [v3,v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a0 a3 a5 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0357 := noCross (A := [v0,v1,v2]) (B := [v3,v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a0 a3 a5 a7 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c1246 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4,v5])
    (D := (v6::v7::t)) hp nd ch a1 a2 a4 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1247 := noCross (A := [v0,v1]) (B := [v2,v3]) (C := [v4,v5,v6])
    (D := (v7::t)) hp nd ch a1 a2 a4 a7 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1256 := noCross (A := [v0,v1]) (B := [v2,v3,v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a1 a2 a5 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1257 := noCross (A := [v0,v1]) (B := [v2,v3,v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a1 a2 a5 a7 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1346 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4,v5])
    (D := (v6::v7::t)) hp nd ch a1 a3 a4 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1347 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4,v5,v6])
    (D := (v7::t)) hp nd ch a1 a3 a4 a7 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1356 := noCross (A := [v0,v1,v2]) (B := [v3,v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a1 a3 a5 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1357 := noCross (A := [v0,v1,v2]) (B := [v3,v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a1 a3 a5 a7 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have f0145 := noFan hf a0 a1 a4 a5
  have f2367 := noFan hf a2 a3 a6 a7
  have c0124 := noCross (A := [v0]) (B := [v1]) (C := [v2,v3])
    (D := (v4::v5::v6::v7::t)) hp nd ch a0 a1 a2 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0125 := noCross (A := [v0]) (B := [v1]) (C := [v2,v3,v4])
    (D := (v5::v6::v7::t)) hp nd ch a0 a1 a2 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0134 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3])
    (D := (v4::v5::v6::v7::t)) hp nd ch a0 a1 a3 a4 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0135 := noCross (A := [v0]) (B := [v1,v2]) (C := [v3,v4])
    (D := (v5::v6::v7::t)) hp nd ch a0 a1 a3 a5 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a0 a4 a5 a6 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0457 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a0 a4 a5 a7 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c0567 := noCross (A := [v0,v1,v2,v3,v4]) (B := [v5]) (C := [v6])
    (D := (v7::t)) hp nd ch a0 a5 a6 a7 mem_cons_self mem_cons_self mem_cons_self mem_cons_self
  have c1234 := noCross (A := [v0,v1]) (B := [v2]) (C := [v3])
    (D := (v4::v5::v6::v7::t)) hp nd ch a1 a2 a3 a4 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1345 := noCross (A := [v0,v1,v2]) (B := [v3]) (C := [v4])
    (D := (v5::v6::v7::t)) hp nd ch a1 a3 a4 a5 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a1 a4 a5 a6 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1457 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a1 a4 a5 a7 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c1567 := noCross (A := [v0,v1,v2,v3,v4]) (B := [v5]) (C := [v6])
    (D := (v7::t)) hp nd ch a1 a5 a6 a7 (mem_cons_of_mem _ mem_cons_self) mem_cons_self mem_cons_self mem_cons_self
  have c2456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a2 a4 a5 a6 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)) mem_cons_self mem_cons_self mem_cons_self
  have c2457 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a2 a4 a5 a7 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)) mem_cons_self mem_cons_self mem_cons_self
  have c2567 := noCross (A := [v0,v1,v2,v3,v4]) (B := [v5]) (C := [v6])
    (D := (v7::t)) hp nd ch a2 a5 a6 a7 (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)) mem_cons_self mem_cons_self mem_cons_self
  have c3456 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5])
    (D := (v6::v7::t)) hp nd ch a3 a4 a5 a6 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))) mem_cons_self mem_cons_self mem_cons_self
  have c3457 := noCross (A := [v0,v1,v2,v3]) (B := [v4]) (C := [v5,v6])
    (D := (v7::t)) hp nd ch a3 a4 a5 a7 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))) mem_cons_self mem_cons_self mem_cons_self
  have c3567 := noCross (A := [v0,v1,v2,v3,v4]) (B := [v5]) (C := [v6])
    (D := (v7::t)) hp nd ch a3 a5 a6 a7 (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))) mem_cons_self mem_cons_self mem_cons_self
  have f0123 := noFan hf a0 a1 a2 a3
  have f0134 := noFan hf a0 a1 a3 a4
  have f0156 := noFan hf a0 a1 a5 a6
  have f0234 := noFan hf a0 a2 a3 a4
  have f0245 := noFan hf a0 a2 a4 a5
  have f0256 := noFan hf a0 a2 a5 a6
  have f0345 := noFan hf a0 a3 a4 a5
  have f0356 := noFan hf a0 a3 a5 a6
  have f0432 := noFan hf a0 a4 a3 a2
  have f0543 := noFan hf a0 a5 a4 a3
  have f1045 := noFan hf a1 a0 a4 a5
  have f1056 := noFan hf a1 a0 a5 a6
  have f4567 := noFan hf a4 a5 a6 a7
  have chain := ch.chain
  simp only [isChain_cons_cons] at chain
  simp only [nodup_cons,mem_cons,not_or] at hn
  have s01 : G.Adj v0 v1 ↔ G.Adj v1 v0 := adj_comm G _ _
  have s23 : G.Adj v2 v3 ↔ G.Adj v3 v2 := adj_comm G _ _
  have s24 : G.Adj v2 v4 ↔ G.Adj v4 v2 := adj_comm G _ _
  have s34 : G.Adj v3 v4 ↔ G.Adj v4 v3 := adj_comm G _ _
  have s35 : G.Adj v3 v5 ↔ G.Adj v5 v3 := adj_comm G _ _
  have s45 : G.Adj v4 v5 ↔ G.Adj v5 v4 := adj_comm G _ _
  simp only [← s01, ← s23, ← s24, ← s34, ← s35, ← s45] at chain f0145 f2367 f0123 f0134 f0156 f0234 f0245 f0256 f0345 f0356 f0432 f0543 f1045 f1056 f4567
  clear s01 s23 s24 s34 s35 s45
  grind +splitImp (splits := 60) only

end PlanarTuran
