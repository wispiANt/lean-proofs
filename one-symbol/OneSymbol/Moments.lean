module
public import OneSymbol.Product
public import OneSymbol.Definitions
public import OneSymbol.Matrix
public import Mathlib.Data.Fintype.Option

@[expose] public noncomputable section
namespace OneSymbol
open Finset

variable {n k : ℕ} {K : Type} [Field K] {F : Finset (Fin n → Fin k)}

abbrev Tests (n k : ℕ) (K : Type) := Fin n → Fin k → K

def moment (w : F → K) (V : Finset (Fin n)) (v : Tests n k K) : K :=
  ∑ x : F, (∏ i ∈ V, v i (x.val i)) * w x

def Low (d : ℕ) (w : F → K) : Prop :=
  ∀ V : Finset (Fin n), V.card < d → ∀ v, moment w V v = 0

theorem moment_ext (w : F → K) (V : Finset (Fin n)) {u v : Tests n k K}
    (h : ∀ i ∈ V, u i = v i) : moment w V u = moment w V v := by
  apply sum_congr rfl
  intro x _
  rw [prod_congr (s₁ := V) (s₂ := V) (f := fun i => u i (x.val i))
    (g := fun i => v i (x.val i)) rfl (fun i hi => by rw [h i hi])]

def reweight (w : F → K) (i : Fin n) (f : Fin k → K) : F → K :=
  fun x => f (x.val i) * w x

theorem moment_insert (w : F → K) (V : Finset (Fin n)) (v : Tests n k K)
    {i : Fin n} (hi : i ∉ V) :
    moment w (insert i V) v = moment (reweight w i (v i)) V v := by
  unfold moment reweight
  apply sum_congr rfl
  intro x _
  rw [prod_insert hi]
  ring

theorem reweight_zero {d : ℕ} {w : F → K} (h : Low d w)
    (V : Finset (Fin n)) (i : Fin n) (f : Fin k → K) (v : Tests n k K)
    (hd : (insert i V).card < d) : moment (reweight w i f) V v = 0 := by
  by_cases hi : i ∈ V
  · let u : Tests n k K := Function.update v i (fun a => v i a * f a)
    rw [insert_eq_of_mem hi] at hd
    refine Eq.trans ?_ (h V hd u)
    unfold moment reweight
    apply sum_congr rfl
    intro x _
    rw [← prod_erase_mul V (fun j => v j (x.val j)) hi,
        ← prod_erase_mul V (fun j => u j (x.val j)) hi]
    have he : (∏ j ∈ V.erase i, u j (x.val j)) = ∏ j ∈ V.erase i, v j (x.val j) :=
      prod_congr rfl fun j hj => by simp [u, (mem_erase.mp hj).1]
    rw [he]
    simp only [u, Function.update_self]
    ring
  · let u := Function.update v i f
    have he := h _ hd u
    rw [moment_insert _ _ _ hi, show u i = f by simp [u]] at he
    exact (moment_ext _ V (u := v) (v := u) fun j hj => by
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [u, hn]).trans he

theorem Low.reweight {d : ℕ} {w : F → K} (h : Low d w)
    (i : Fin n) (f : Fin k → K) : Low (d - 1) (OneSymbol.reweight w i f) := by
  intro V hv v
  apply reweight_zero h
  have := card_insert_le i V
  omega

theorem low_separates (w : F → K) (h : Low (n+1) w) : w = 0 := by
  funext x
  let v : Tests n k K := fun i a => if x.val i = a then 1 else 0
  have e := h univ (by simp) v
  unfold moment at e
  rw [sum_eq_single_of_mem x (mem_univ _) ] at e
  · simpa [v] using e
  intro y _ hn
  have hex : ∃ i, x.val i ≠ y.val i := by
    by_contra! hall
    exact hn (Subtype.ext (funext hall)).symm
  obtain ⟨i,hi⟩ := hex
  rw [prod_eq_zero (mem_univ i) (by simp [v,hi]), zero_mul]

end OneSymbol
