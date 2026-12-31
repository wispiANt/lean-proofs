module

public import AlonThree.Numeric
public import AlonThree.Measures
public import AlonThree.ShuffleGain
public import AlonThree.ColorLists
public import AlonThree.PhysicalTrial

@[expose] public section

/-! # Selecting one layout for all physical outcomes -/

namespace AlonThree.Plan
open Stage Descent Finset
open scoped Classical
noncomputable section

variable {c p Δ : ℝ} {v b C τ y n z : ℕ} {a : Stage c v}
    (r : Stage.Step b C a) (child : Result r.next (p+Δ) (slotRate b (C*v)) y n z)
    (j : Inner r p) (u : Setup b v τ child.X child.col (Fintype.card child.P) r.next.loss)

local notation "D" => Fintype.card child.P
local notation "N" => child.order
local notation "ρ" => slotRate b (C*v)
local notation "L" => 2^(τ-1000*v^2)
local notation "R" => Amplify.nextZ v (τ/v^4) z

theorem list_budget
    (num : Numeric b C v τ (D) (Fintype.card child.X) (N) Δ) (i : Fin 3) :
    ((N):ℝ)/2^(v^2) ≤ ((colorList child.col i).card : ℝ) * (Δ/6)^2 := by
  have eq : 3*((colorList child.col i).card : ℝ) = Fintype.card child.X := by
    exact_mod_cast colorList_card child.balanced i
  have h := num.sites
  rw [← eq, mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h
  exact h

set_option maxHeartbeats 1200000 in
theorem fix_schedule
    (num : Numeric b C v τ (D) (Fintype.card child.X) (N) Δ)
    (hv : 1 ≤ v) (hd : 0 ≤ Δ)
    (lower : (2:ℝ)^(2*(C*v)) ≤ ((N):ℝ)/2^z)
    (m : ℝ) (hm : m ≤ 2^(τ+1)*((N):ℝ)) (hx : 1 ≤ m/2^(R))
    (w : Physical r.next.A j.F j.e (send u.roster) (D) u.K child.X a.s a.L p (slotRate b v))
    (hs : (∑ i with (L) ≤ (spoiledLists child.col (w.Zbad i) (w.Pbad i) (ρ) p Δ).card,
      w.trial.w i) ≤ Real.exp (-(2*(m/2^(R))))) :
    ∃ (spl : child.X → Setup.I b v) (addr : r.next.V ↪ Setup.I b v)
      (π : Setup.S v τ → u.C → Shuffle (D) child.col),
      (∑ i with ¬ (assembled r child j u spl addr π).Success a.s a.L
        ((2^τ-Setup.H b v τ)*child.k) (w.trial.sites i) (w.trial.slots i), w.trial.w i)
        ≤ Real.exp (-(m/2^(R))) := by
  obtain ⟨spl,split⟩ := split_colorLists child.balanced num.lists
  obtain ⟨addr⟩ := block_address r
  refine ⟨spl,addr,?_⟩
  have hp := (slotRate_pos b (C*v)).le
  obtain ⟨menu,units⟩ := Amplify.local_budget num.menu num.log_units lower
  have hm₀ : 0 ≤ m := by
    have := (le_div_iff₀ (by positivity)).mp hx
    exact le_trans (by positivity) this
  refine shuffle_gain (cost := Setup.cost τ) (h := L) u.geo child.col child.numbered spl
    w.Zbad w.Pbad w.trial.w w.trial.nonneg w.trial.total
    (univ.filter fun i => (L) ≤ (spoiledLists child.col (w.Zbad i) (w.Pbad i) (ρ) p Δ).card)
    (fun π => univ.filter fun i => ¬ (assembled r child j u spl addr π).Success a.s a.L
      ((2^τ-Setup.H b v τ)*child.k) (w.trial.sites i) (w.trial.slots i))
    hs ?_ child.numberedTrial child.number_spec.2.2.2.2 ?_ ?_ ?_ hp hd ?_ ?_ ?_ ?_ ?_ ?_ hx
  · intro i hi
    exact (lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ i,h⟩)).le
  · intro i l
    refine le_trans (le_of_eq ?_) (split i l)
    congr 2
    ext x
    simp
  · rw [Fintype.card_fin]
    unfold Setup.W
    positivity
  · rw [Fintype.card_fin]
    apply presentation_room u.mesh
    push_cast
    exact num.margin
  · refine (num.eight.trans num.slots).trans ?_
    gcongr
    norm_num
  · intro i
    refine (num.eight.trans (list_budget r child num i)).trans ?_
    gcongr
    norm_num
  · intro π i hi
    exact assembled_obstruction r child j u spl addr π _ _ _ _ (w.hz i) (w.good i)
      (w.reserve i) (mem_filter.mp hi).2
  · simpa only [Setup.I,Fintype.card_fin] using menu
  · rw [u.units]
    push_cast
    exact units
  · simpa only [Setup.S,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
      (Amplify.schedule_budget (s := τ/v^4) (z := z) hv hm hm₀ (by positivity))

end
end AlonThree.Plan
