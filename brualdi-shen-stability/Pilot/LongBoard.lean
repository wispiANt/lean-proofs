module

public import Pilot.Simplex
public import Shen.Long.Crossing
public import Shen.Long.Reserves.Bridge

@[expose] public section

namespace BrualdiShen
open Long Long.Reserves Correction

theorem long_even {k n : ℕ} (hk : 2 ≤ k) (A : Board (2*k) n)
    (h : Balanced A) (hl : (2*k)^6 ≤ 2*n) : Tiles A := by
  obtain ⟨G⟩ := groups h hk hl
  let C := fun v => Classical.choice (column h hk G v)
  obtain ⟨plan⟩ := sparsePlan h hk G C
  obtain ⟨u,v,hnorm,hw⟩ := coordinates h G
  obtain ⟨Q,hfixed,hbound⟩ := bridge h plan _ u v hw
    (Halving.round_simplex (fun i : ↥plan.split => plan.w i.val)
      (fun i => plan.nonneg i.val) (fun i => plan.norm i.val))
  apply finish_plan h hk plan Q hfixed
  rw [hnorm]
  exact hbound

variable {m n : ℕ}

theorem long_board (hm : 0 < m) (_hn : 0 < n) (em : Even m) (_en : Even n)
    (hle : m ≤ n) (A : Board m n) (hA : Balanced A) (hlong : m^6 ≤ 2*n) :
    Tiles A := by
  obtain ⟨k,hk⟩ := em
  rw [← two_mul] at hk
  subst m
  by_cases h : 2 ≤ k
  · exact long_even h A hA hlong
  have h2 : k = 1 := by omega
  subst k
  exact height_two A hA

end BrualdiShen
