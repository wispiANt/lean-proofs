module

public import Joined.Tree.RepartitionStageRows

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

/-- A uniform split can be sampled from a fixed-size type of choices,
independent of the label set currently in the pair. -/
abbrev RepartitionHalfSeed (k : ℕ) := {X : Row (2*k) // X ∈ slice (2*k) k}

noncomputable def repartitionHalfRead {m k : ℕ} (U : Row m) (hU : U.card = 2*k)
    (s : RepartitionHalfSeed k) : Row m :=
  s.val.map (U.orderEmbOfFin hU).toEmbedding

theorem repartition_half_read_mem {m k : ℕ} (U : Row m) (hU : U.card = 2*k)
    (s : RepartitionHalfSeed k) : repartitionHalfRead U hU s ∈ U.powersetCard k := by
  refine mem_powersetCard.mpr ⟨?_,by
    simp only [repartitionHalfRead,card_map,(mem_powersetCard.mp s.property).2]⟩
  exact (map_subset_map.mpr (subset_univ s.val)).trans (map_orderEmbOfFin_univ U hU).le

/-- Reading fixed-size split seeds through the actual paired union
gives the uniform conditional law of its chosen half. -/
theorem repartition_uniform_half_read {m k : ℕ} (U : Row m) (hU : U.card = 2*k)
    (F : Row m → ℝ) :
    (𝔼 s : RepartitionHalfSeed k, F (repartitionHalfRead U hU s)) =
      𝔼 X ∈ U.powersetCard k, F X := by
  classical
  let e := (U.orderEmbOfFin hU).toEmbedding
  refine expect_nbij (repartitionHalfRead U hU) (fun s _ => repartition_half_read_mem U hU s) (fun _ _ => rfl) ?_ ?_
  · intro X _ Y _ h
    exact Subtype.ext ((map_injective e) h)
  · intro X hx
    have hout : U.powersetCard k = (slice (2*k) k).map (Finset.mapEmbedding e).toEmbedding := by
      change U.powersetCard k = ((univ : Row (2*k)).powersetCard k).map (Finset.mapEmbedding e).toEmbedding
      rw [← powersetCard_map]
      congr 1
      exact (map_orderEmbOfFin_univ U hU).symm
    obtain ⟨s,hs,he⟩ := mem_map.mp (hout ▸ hx)
    exact ⟨⟨s,hs⟩,mem_univ _,he⟩

/-- Splitting a pair by such a seed keeps its complement exactly,
and the other components can be conditioned on independently. -/
theorem repartition_two_part_uniform_half {m N k l : ℕ} (U : Row m) (V : Row N)
    (hU : U.card = 2*k) (hV : V.card = 2*l)
    (F : Row m → Row N → Row m → Row N → ℝ) :
    (𝔼 s : RepartitionHalfSeed k, 𝔼 t : RepartitionHalfSeed l,
      F (repartitionHalfRead U hU s) (repartitionHalfRead V hV t)
        (U \ repartitionHalfRead U hU s) (V \ repartitionHalfRead V hV t)) =
      𝔼 X ∈ U.powersetCard k, 𝔼 Y ∈ V.powersetCard l, F X Y (U \ X) (V \ Y) := by
  calc
    _ = 𝔼 s : RepartitionHalfSeed k, 𝔼 Y ∈ V.powersetCard l,
      F (repartitionHalfRead U hU s) Y (U \ repartitionHalfRead U hU s) (V \ Y) :=
      expect_congr rfl fun s _ => repartition_uniform_half_read V hV
        (fun Y => F (repartitionHalfRead U hU s) Y (U \ repartitionHalfRead U hU s) (V \ Y))
    _ = _ := repartition_uniform_half_read U hU (fun X => 𝔼 Y ∈ V.powersetCard l, F X Y (U \ X) (V \ Y))

end WindowTree
