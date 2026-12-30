module
public import HY.StationaryRates

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical Stationary
variable {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)} {x : α}

/-- Pair every swap fixing the distinguished vertex with its inverse.
Each pair has nonnegative total charge. Summing incidence rates pays for
all these charges, including swaps changing two incidences together. -/
theorem fee_nonneg (h : Five V E) (l : Linear E) (bd : Bounded V E 3)
    (supp : support E = V) (hx : x ∈ V) :
    0 ≤ ∑ T ∈ minima V E, ∑ e ∈ star E x, fee E T x e := by
  have state : ∀ T ∈ minima V E, State V E T :=
    fun _ ht => ⟨h,l,bd,supp,mem_minima.mp ht⟩
  refine le_trans ?_ (sum_le_sum fun T ht => charge_le_fee (state T ht) hx)
  rw [sum_sigma' (minima V E) (fun T => hops V E T x) (fun T m => charge E T x m)]
  let M := (minima V E).sigma (fun T => hops V E T x)
  let rev : (Σ _ : Finset α, α × α) → (Σ _ : Finset α, α × α) :=
    fun p => ⟨Stationary.next p.1 p.2,p.2.swap⟩
  let w : (Σ _ : Finset α, α × α) → ℤ := fun p => charge E p.1 x p.2
  have closed : ∀ p ∈ M, rev p ∈ M := by
    rintro ⟨T,m⟩ hm
    obtain ⟨ht,hm⟩ := mem_sigma.mp hm
    obtain ⟨s',back,_⟩ := Stationary.inverse (state T ht) hm
    exact mem_sigma.mpr ⟨mem_minima.mpr s'.opt,back⟩
  have inv : ∀ p ∈ M, rev (rev p) = p := by
    rintro ⟨T,m⟩ hm
    obtain ⟨ht,hm⟩ := mem_sigma.mp hm
    have back := (Stationary.inverse (state T ht) hm).2.2.1
    simp [rev,back]
  have change : (∑ p ∈ M, w (rev p)) = ∑ p ∈ M, w p :=
    sum_nbij' rev rev closed closed inv inv (fun _ _ => rfl)
  have pair : 0 ≤ ∑ p ∈ M, (w p + w (rev p)) := by
    refine sum_nonneg fun p hp => ?_
    obtain ⟨ht,hm⟩ := mem_sigma.mp hp
    exact rev_nonneg (state _ ht) hx hm
  rw [sum_add_distrib,change] at pair
  change 0 ≤ ∑ p ∈ M, w p
  omega

end HenningYeo.Prices
