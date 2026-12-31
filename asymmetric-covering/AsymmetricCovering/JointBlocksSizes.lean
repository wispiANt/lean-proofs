module
public import AsymmetricCovering.JointBlocksInput
public import AsymmetricCovering.Fields
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the two field extensions and matching parameters in order,
before the size of the short alphabet is known. -/
@[expose] public section
namespace AsymmetricCovering.Geometry.Tower
open Labeling
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

theorem rate_specialize {m : ℕ} (hm : 3 ≤ m) {β : ℝ} (hb : 0 < β) :
    markRate m ∈ Set.Ioo (0:ℝ) 1 ∧
    1-reserveRate m β ∈ Set.Ioo (0:ℝ) 1 ∧
    density (m-1) (markRate m) β = 1-reserveRate m β := by
  have hh : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hd : 1 < (m:ℝ)-1 := by linarith
  have hd' : 0 < (m:ℝ)-1 := by linarith
  have hu : β < (m:ℝ)-1+β := by linarith
  have hl : 0 < (m:ℝ)-1+β := hb.trans hu
  have hs := one_lt_pow₀ hd (by decide : 2 ≠ 0)
  have hq : β / ((m:ℝ)-1+β) < 1 := (div_lt_one hl).mpr hu
  have hq' : 0 < β / ((m:ℝ)-1+β) := div_pos hb hl
  unfold density markRate reserveRate
  rw [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one]
  refine ⟨⟨by positivity,(div_lt_one (by positivity)).mpr hs⟩,⟨by linarith,by linarith⟩,?_⟩
  have he : ((m:ℝ)-1) * (1/((m:ℝ)-1)^2) * β = β / ((m:ℝ)-1) := by
    field_simp
  rw [he]
  field_simp
  ring

theorem fixed_field (h : FixedTables) (F I : Type) [Field F] [Field I] [DecidableEq I]
    [Fintype F] [Fintype Fˣ] [Fintype I] [Fintype Iˣ]
    (hF : 4 ≤ Fintype.card F) (hI : 3 ≤ Fintype.card I)
    {β ξ : ℝ} (hb : 0 < β) (hb' : β < 1/4) (hξ : 0 < ξ) :
    ∃ C D : ℝ, ∀ (K : Type) [Field K] [Fintype K], D ≤ Fintype.card K →
      Tower F I K → sized_frozen (Fintype.card F) (Fintype.card I) (Fintype.card K) β ξ C := by
  obtain ⟨hp,hρ,he⟩ := rate_specialize hI hb
  have hu : Fintype.card Iˣ = Fintype.card I - 1 := by
    convert Fintype.card_units I using 2
  rw [← hu] at he
  have hh := Stream.both F I (markRate (Fintype.card I)) β ξ hp ⟨hb,by linarith⟩ hξ
  dsimp only at hh
  rw [he] at hh
  obtain ⟨s₀,s₁,hs₀,hs₁,D,C,hC,hK⟩ := hh
  refine ⟨C,D,?_⟩
  intro K _ _ hk T
  obtain ⟨W,W₀,hsub,hne,hne',hw,hw₀,hM⟩ := hK K hk
  refine ⟨F,I,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,T,rfl,rfl,rfl,?_⟩
  exact h F I K T β ξ C s₀ s₁ W W₀ hF hI hb hb' hξ hC hs₀ hs₁ hp hρ hsub hne hne' hw hw₀ hM

theorem sizes_of_fixed (h : FixedTables) : LargeSizes sized_frozen := by
  intro f hf β hb hb' a
  have hf' : 0 < f := by omega
  obtain ⟨i,hi,hk⟩ := arbitrarily_large_tower hf' (max a 2)
  let F := GaloisField 2 f
  let I := GaloisField 2 i
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype I := Fintype.ofFinite I
  have he : Fintype.card F = 2^f :=
    (Nat.card_eq_fintype_card.symm).trans (GaloisField.card 2 f hf'.ne')
  have hF : 4 ≤ Fintype.card F := by
    rw [he]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hf
  have hm : max a 2 < Fintype.card I := hi.trans_eq Nat.card_eq_fintype_card
  refine ⟨Fintype.card I,by omega,?_⟩
  intro ξ hξ
  obtain ⟨C,D,hD⟩ := fixed_field h F I hF (by omega) hb hb' hξ
  refine ⟨C,?_⟩
  intro b
  obtain ⟨k,hk',⟨T⟩⟩ := hk (max b ⌈D⌉₊)
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite K
  have hM : max b ⌈D⌉₊ < Fintype.card K := hk'.trans_eq Nat.card_eq_fintype_card
  have hcap : D ≤ Fintype.card K := (Nat.le_ceil D).trans (Nat.cast_le.mpr (by omega))
  refine ⟨Fintype.card K,by omega,?_⟩
  rw [← he]
  exact hD K hcap T

theorem compression_of_fixed (h : FixedTables) : Compression :=
  compression_of_tables (sizes_of_fixed h)

end
end AsymmetricCovering.Geometry.Tower
