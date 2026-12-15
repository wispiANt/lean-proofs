module

public import Fusible.Integration
public import Fusible.Roofs

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB.Roofs
open GapA2 Cell EnxLimit Freeze Integration MinimalFailure
open Theorem6 (bit bit_pos)
noncomputable section

theorem firstRoof_proved : Integration.FirstRoof := @firstRoof

/-- Transport the same selection to the natural-floor table. -/
theorem selectWidth_proved : Integration.SelectWidth := by
  intro C n P v F g m _
  obtain ⟨D,s,miss,_⟩ := CoarseMate.minimal_width m
  refine ⟨D,?_,miss⟩
  obtain ⟨⟨cap,ud,dh,_,cases⟩,test⟩ := s
  have ratio : bit D / bit (hmax g) = ((2^(hmax g-D) : ℕ):ℚ) := by
    rw [div_eq_iff (bit_pos _).ne']
    push_cast
    exact (scale (by omega : D ≤ hmax g)).symm
  have good (ex : ¬ (n = 0 ∧ ref P v n-(v+1-gapOf v / 2^n) < bit (hmax g))) :
      ¬ ⌊bit D / bit (hmax g)⌋₊ ∣ ⌊g / bit (hmax g)⌋₊ + 1 := by
    rw [ratio,Nat.floor_natCast]
    exact test.resolve_left ex
  refine ⟨cap,ud,?_⟩
  rcases cases with ⟨lt,room,four,⟨a,fac⟩,_,_⟩ | ⟨lt,small,hn,wd⟩ | bottom
  · have row := m.failed.row
    have fr : IsFusible (ref P v n) := membership row.lim.1 row.iv m.failed.ih
    have cast := Int.natCast_floor_eq_floor (div_nonneg fr.nonneg (bit_pos (hmax g)).le)
    rw [← cast] at fac four
    have nonneg : 0 ≤ 2*a+1 :=
      nonneg_of_mul_nonneg_left (fac ▸ Int.natCast_nonneg _ :
        0 ≤ (2*a+1)*2^(hmax g-D)) (by positivity)
    obtain ⟨z,hz⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ a)
    rw [hz,mul_comm (2*(z:ℤ)+1)] at fac
    refine .inl ⟨lt,room,by exact_mod_cast four,⟨hmax g-D,z,by exact_mod_cast fac,?_⟩,
      good (fun h => room.not_gt h.2)⟩
    rw [mul_comm,scale (by omega : D ≤ hmax g)]
  · exact .inr (.inl ⟨lt,small,hn,wd,good (by rintro ⟨e,_⟩; omega)⟩)
  · exact .inr (.inr bottom)

/-- Full initial infinite-roof call on the given minimum. -/
theorem initial_infinite {C n : ℕ} {P v F g : ℚ} (m : Minimal C P v F g n) :
    ∃ D, Integration.Surv P v g n D ∧ Integration.Missing g D ∧
      InfiniteLeftRank (Integration.up g (bit D)) :=
  Integration.initial Integration.coarse_proved selectWidth_proved firstRoof_proved m

end
end FusibleNumber.TheoremC.HeightBridge.EB.Roofs

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.firstRoof_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.selectWidth_proved
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.Roofs.initial_infinite
