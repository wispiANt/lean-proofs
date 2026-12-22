module

public import EH26.PruningRare

/-! Average over the actual mixed census, retaining the band coordinate. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open scoped Classical
variable {X : Type} {k d i b : Nat} {s : Laws.Source X k d}

theorem band_average (w : s.Sample) (f : Nat → X → Rat) {c : Rat}
    (bound : ∀ b, s.L.mean (f b) ≤ c) :
    (Album.paths w).mean (fun y => f y.2 y.1.1) ≤ c := by
  let bs := List.range s.F.q
  have h := total_le bs (fun b => s.L.mean (f b)) (fun _ => c) (fun b _ => bound b)
  rw [total_const,← sum_mean s.L bs (fun x b => f b x),← w.marginal,empirical_mean] at h
  have p := Rat.natCast_pos.mpr w.pos
  have q : 0 < (bs.length:Rat) := Rat.natCast_pos.mpr (by simp [bs,s.F.many])
  have l := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt p)
  rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt p),Rat.one_mul] at l
  rw [empirical_mean]
  change ((grid w.xs bs Prod.mk).length:Rat)⁻¹ *
    total (grid w.xs bs Prod.mk) (fun y => f y.2 y.1.1) ≤ _
  rw [grid_len,grid_sum,Rat.natCast_mul]
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos p q)
  rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos p q)),Rat.one_mul,
    Rat.mul_assoc]
  exact l

theorem mixed_rare (w : s.Sample) {c : Rat} (bound : ∀ b, charge s.L (rare s i b) ≤ c) :
    charge (Album.paths w) (fun x => decide (¬Frequent s i x)) ≤ c := by
  apply Rat.le_trans _ (band_average w (fun b x => flag (rare s i b x)) bound)
  apply mono
  intro x _
  simp only [flag,decide_eq_true_eq,Frequent,rare,Rat.le_refl]
  split <;> simp_all [Rat.le_refl]

end EH26.Dense

namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Registers Laws EH25.Geo Band EH26.Dense
open scoped Classical
variable {X : Type} {k d T i : Nat} {F : Frame k d} (R : Run F X T)

def rate (d n t : Nat) := ((d*(n*t+1)^2:Nat):Rat) * ((d^5:Nat):Rat)⁻¹

theorem frequency (hd : 0 < d) (small : ∀ x, R.S.full x < d) (hi : i ∈ R.S.times) :
    charge (Album.paths R.w) (fun x => decide (¬Frequent R.S i x)) ≤ rate d R.n T := by
  let u := List.range (R.n*T+1)
  let keys := grid (List.range d) (grid u u Prod.mk) Prod.mk
  have l : keys.length = d*(R.n*T+1)^2 := by simp [keys,grid_len,u,Nat.pow_two]
  apply mixed_rare
  intro b
  rw [rate,← l]
  refine rare_bound hd keys (R.token i b) ?_ (fun _ hx _ hy h t => decode hi hx hy h t)
  intro x hx
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (small x),List.mem_map.mpr
    ⟨_,List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le
      (R.tally_limit hi b (by decide : 0 < 2) hx)),List.mem_map.mpr
      ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (R.tally_limit hi b (by decide : 1 < 2) hx)),
        rfl⟩⟩,rfl⟩⟩

end EH26.Noise.Run
