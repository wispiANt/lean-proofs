module
public import HY.Local

@[expose] public section
namespace HenningYeo.Prices
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem edge_check : edgesOK := by decide +kernel
theorem selected_check : ∀ b ∈ profiles, selectedOK b := by decide +kernel
theorem external_check : ∀ b ∈ profiles, externalOK b := by decide +kernel
theorem pair_check : ∀ b ∈ profiles, twoOK b := by decide +kernel
theorem move_check : ∀ s ∈ [0,1], ∀ b ∈ profiles, moveOK s b := by decide +kernel
theorem inside_check : ∀ b ∈ profiles, insideOK b := by decide +kernel
theorem outside_check : ∀ b ∈ profiles, outsideOK b := by decide +kernel

end HenningYeo.Prices
