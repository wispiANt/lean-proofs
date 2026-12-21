module

public import TreeSwitchZero.Flat

@[expose] public section


/-! Wu and Yang §4.2. An order placing all exchanges entering F first
avoids the prime of F. The first exchange uses a basis replacement.
This argument permits repeated pairs and arbitrary factor multiplicities. -/

namespace TreeSwitchZero.Exchange
open MvPolynomial Finset
variable {A K L : Type} [DecidableEq A] [Field K] [CharZero K] [Field L]

def enters (F : Finset A) (p : A × A) : Bool :=
  decide (p.1 ∈ F ∧ p.2 ∉ F)

def shift (F : Finset A) (p : A × A) : ℤ :=
  (if p.1 ∈ F then 1 else 0) - (if p.2 ∈ F then 1 else 0)

/-- Each possible new denominator from Proposition 4.1, after the
denominator-free first step. The first coordinate is h, the second b. -/
def Possible (order : List (A × A)) (q : MvPolynomial A K) : Prop :=
  ∃ (G : Finset A) (pre : List (A × A)) (p : A × A) (post : List (A × A)),
    order = pre ++ p :: post ∧ pre ≠ [] ∧ enters G p ∧
    q = weight K G + C (((pre.map (shift G)).sum : ℤ) : K)

lemma ordered_shift {xs ys pre post : List (A × A)} {p : A × A} {F : Finset A}
    (hx : ∀ a ∈ xs, enters F a) (hy : ∀ a ∈ ys, enters F a = false)
    (split : xs ++ ys = pre ++ p :: post) (hp : enters F p) :
    (pre.map (shift F)).sum = (pre.length : ℤ) := by
  have inside : ∀ a ∈ pre, enters F a := by
    rcases List.append_eq_append_iff.mp split with ⟨zs, rfl, rfl⟩ | ⟨zs, rfl, _⟩
    · have := hy p (by simp)
      simp [hp] at this
    · exact fun a ha => hx a (by simp [ha])
  have eq : pre.map (shift F) = pre.map (fun _ => (1 : ℤ)) := by
    apply List.map_congr_left
    intro a ha
    have h := inside a ha
    simp [enters] at h
    simp [shift, h.1, h.2]
  rw [eq, List.map_const']
  simp

omit [DecidableEq A] [CharZero K] in
private lemma avoids_prod {r : MvPolynomial A K} (hr : Prime r)
    (ps : List (MvPolynomial A K)) (h : ∀ p ∈ ps, ¬r ∣ p) : ¬r ∣ ps.prod := by
  induction ps with
  | nil => exact hr.not_dvd_one
  | cons p ps ih =>
    rw [List.prod_cons]
    intro hd
    exact ih (fun a ha => h a (by simp [ha])) ((hr.dvd_or_dvd hd).resolve_left (h p (by simp)))

/-- Scalar form of Lemma 4.2. Assume that every ordering represents the
same coordinate t with factors allowed by the exchange formula. -/
theorem regular_of_orders (f : MvPolynomial A K →+* L) (hf : Function.Injective f)
    (t : L) (pairs : List (A × A))
    (orders : ∀ order : List (A × A), order.Perm pairs →
      ∃ ps : List (MvPolynomial A K), Clears f t ps.prod ∧ ∀ p ∈ ps, Possible order p) :
    ∃ d, eval (fun _ => (0 : K)) d ≠ 0 ∧ Clears f t d := by
  obtain ⟨ps, start, allowed⟩ := orders pairs (.refl _)
  apply regular_at_zero f _ t hf ps start
  intro q hq hz
  obtain ⟨F, pre, a, post, _, _, ha, rfl⟩ := allowed q hq
  have hn : F.Nonempty := ⟨a.1, (of_decide_eq_true ha).1⟩
  rw [map_add, origin, eval_C, zero_add] at hz
  rw [hz, map_zero, add_zero]
  have pr := prime_weight (K := K) hn
  obtain ⟨ds, hd, factors⟩ := orders _ (List.filter_append_perm (enters F) pairs)
  refine ⟨pr, ds.prod, avoids_prod pr ds ?_, hd⟩
  intro p hp dvd
  obtain ⟨G, u, b, v, split, hu, hb, rfl⟩ := factors p hp
  obtain ⟨hk, hgf⟩ := weight_dvd (G := G) ⟨b.1, (of_decide_eq_true hb).1⟩ _ dvd
  subst G
  have sh := ordered_shift (F := F)
    (fun a ha => (List.mem_filter.mp ha).2)
    (fun a ha => by simpa using (List.mem_filter.mp ha).2) split hb
  rw [sh] at hk
  simp [hu] at hk

/-- One common denominator for all coordinates in a finite basis.
A different exchange order may have been used for each bad factor. -/
theorem common_denominator {I : Type} [Fintype I]
    (f : MvPolynomial A K →+* L) (hf : Function.Injective f)
    (t : I → L) (pairs : List (A × A))
    (orders : ∀ order : List (A × A), order.Perm pairs → ∀ i,
      ∃ ps : List (MvPolynomial A K), Clears f (t i) ps.prod ∧ ∀ p ∈ ps, Possible order p) :
    ∃ d, eval (fun _ => (0 : K)) d ≠ 0 ∧ ∀ i, Clears f (t i) d := by
  classical
  choose d hd hc using fun i => regular_of_orders f hf (t i) pairs
    (fun order h => orders order h i)
  refine ⟨∏ i, d i, ?_, ?_⟩
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hd i
  · intro i
    obtain ⟨p, hp⟩ := hc i
    obtain ⟨q, hq⟩ := dvd_prod_of_mem d (mem_univ i)
    refine ⟨q * p, ?_⟩
    rw [hq, map_mul, map_mul, ← hp]
    ring

end TreeSwitchZero.Exchange
