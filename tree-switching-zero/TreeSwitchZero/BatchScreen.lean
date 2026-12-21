module

public import TreeSwitchZero.BatchProduct
public import TreeSwitchZero.BatchSmall
public import TreeSwitchZero.SieveAllowed
public import TreeSwitchZero.SieveIrred

@[expose] public section


/-! Kernel verification of a filtered finite batch requires an accepted
shape, or a factorization into too few distinct irreducibles. -/
namespace TreeSwitchZero.Enumeration
open CensusCheck Visibility

def passesCheap (n : ℕ) (t : Shape) : Bool :=
  (allowed n).any fun d => decide (d ∣ (score (3 : ℤ) t).1)

def selected (n : ℕ) (t : Shape) : Bool :=
  passesCheap n t && fit n 100000019 (score (100000019 : ℤ) t).1

def Screened (n : ℕ) : Prop :=
  ∀ t ∈ shapes n, selected n t = true → Classified representatives (model t)

def explains (n : ℕ) (data : List (List (List ℤ))) (t : Shape) : Bool :=
  decide (t ∈ accepted) || (decide (Fintype.card (model t).Node = n) &&
    data.any (fun cs => confirms n t cs))

def Valid (n : ℕ) (data : List (List (List ℤ))) : Prop :=
  ∀ cs ∈ data, 2 * cs.toFinset.card ≤ n+1 ∧ ∀ c ∈ cs, Irreducible (monicPoly c)

theorem valid_of_check {n : ℕ} {data : List (List (List ℤ))}
    (hc : ∀ cs ∈ data, 2 * cs.toFinset.card ≤ n+1 ∧ ∀ c ∈ cs, primality c = true) :
    Valid n data := fun cs h => ⟨(hc cs h).1, fun c k => primality_sound c ((hc cs h).2 c k)⟩

theorem explain_sound {n : ℕ} {data : List (List (List ℤ))} (h : Valid n data)
    {t : Shape} (he : explains n data t = true) : Classified representatives (model t) := by
  simp only [explains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at he
  rcases he with ha | ⟨hn,cs,hcs,hc⟩
  · exact accepted_sound t ha
  · exact reject_product cs hn (h cs hcs).2 (h cs hcs).1 hc

theorem screen {n : ℕ} {data : List (List (List ℤ))} (h : Valid n data)
    (he : ((shapes n).filter (selected n)).all (explains n data) = true) : Screened n :=
  fun _ hm hs => explain_sound h (List.all_eq_true.mp he _ (List.mem_filter.mpr ⟨hm,hs⟩))

theorem screen_small {n : ℕ} (h : n ∈ [5,6,7,9,11]) : Screened n :=
  fun t hm hs => first_batch h t hm (Bool.and_eq_true_iff.mp hs).2

end TreeSwitchZero.Enumeration
