module

public import Mathlib.Tactic.LinearCombination
public import TraceCost
public import Partition

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ} {C : Clock r} {R : ℝ → ℝ}
    {T : Family V} {w : Finset V → ℝ} {π : Finset V → ℝ}

lemma overlap_bounds (hw : ∀ S ∈ T, 0 ≤ w S)
    (ht : ∀ S ∈ T, S.card < r) (hπ : C.Roots T w π) (Q U : Finset V) :
    overlap r T w Q (π Q) (C.h (π Q)) (C.τ (π Q)) U ∈ Set.Icc (0:ℝ) 1 := by
  have hm (S : Finset V) (hs : S ∈ T) :
      0 ≤ mass r w Q (π Q) (C.h (π Q)) (C.τ (π Q)) S := by
    have hp := (hπ Q).1.1
    have hh := C.hpos (Set.Ioo_subset_Icc_self (hπ Q).1)
    have hτ := (C.budget _ (hπ Q).1).1
    have := hw S hs
    unfold mass
    split <;> positivity
  constructor
  · exact sum_nonneg fun S hs => by split <;> simp [hm S hs]
  · exact le_trans (sum_le_sum fun S hs => by split <;> simp [hm S hs]) (hπ.mass_one ht Q).le

lemma forced_inter (π : Finset V → ℝ) (U : Finset V) (L : List V) (σ : V → ℝ)
    {J : Finset V} (hj : J ⊆ U) : forced π U L σ J ∩ U = J := by
  have sub : ∀ l : List V, (∀ i ∈ l, i ∉ U) → ∀ P : Finset V, run π σ P l ∩ U = P ∩ U := by
    intro l
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a l ih =>
      intro ha P
      rw [run,ih (fun i hi => ha i (List.mem_cons_of_mem _ hi))]
      have := ha a (by simp)
      unfold Greedy.step
      split <;> grind
  unfold forced
  rw [sub,inter_eq_left.mpr hj]
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp ((schedule_mem _ _ _).mp hi)).2

def factor (r k j : ℕ) (p h : ℝ) := 2^r * ((1-p/h)^j * (1-p)^(r-k))

lemma unit_eq {J U Q : Finset V} (h : Q ∩ U = J) :
    unitCost C R T w π U Q =
      factor r U.card J.card (π Q) (C.h (π Q)) *
      (1+R (π Q)*overlap r T w Q (π Q) (C.h (π Q)) (C.τ (π Q)) U) := by
  subst J
  have e : ∏ i ∈ U, blue (provisional Q (π Q) (C.h (π Q))) i =
      (1-π Q/C.h (π Q))^(Q ∩ U).card := by
    rw [← prod_inter_mul_prod_sdiff U Q, inter_comm U Q,← prod_const]
    have he : ∏ i ∈ U \ Q, blue (provisional Q (π Q) (C.h (π Q))) i = 1 :=
      prod_eq_one fun i hi => by simp [blue,provisional,(mem_sdiff.mp hi).2]
    rw [he,mul_one]
    exact prod_congr rfl fun i hi => by simp [blue,provisional,(mem_inter.mp hi).1]
  unfold unitCost
  dsimp only
  rw [term,e,one_mul]
  rfl

def eta (C : Clock r) (p : ℝ) := (C.h p-p)/(1-p)

lemma factor_late {U J : Finset V} (hj : J ⊆ U) (hu : U.card < r)
    {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    factor r U.card J.card p (C.h p) * C.h p^J.card * (1-C.h p)^(U \ J).card =
    2^r*(1-p)^r * (eta C p ^ J.card * (1-eta C p)^(U.card-J.card)) := by
  have hh := C.hpos (Set.Ioo_subset_Icc_self hp)
  have hq := sub_pos.mpr hp.2
  have he : C.h p = p+(1-p)*eta C p := by unfold eta; field_simp; ring
  have h1 : (1-p/C.h p)^J.card*C.h p^J.card = ((1-p)*eta C p)^J.card := by
    rw [← mul_pow,sub_mul,one_mul,div_mul_cancel₀ _ hh.ne',show C.h p-p=(1-p)*eta C p by linarith]
  have h2 : 1-C.h p = (1-p)*(1-eta C p) := by linarith
  rw [factor,card_sdiff_of_subset hj,h2,mul_pow]
  have h3 : (1-p)^r = (1-p)^J.card*(1-p)^(r-U.card)*(1-p)^(U.card-J.card) := by
    rw [← pow_add,← pow_add,show J.card+(r-U.card)+(U.card-J.card) = r by
      have := card_le_card hj; omega]
  rw [h3]
  rw [mul_pow] at h1
  linear_combination 2^r * (1-p)^(r-U.card) * ((1-p)^(U.card-J.card) *
    (1-eta C p)^(U.card-J.card)) * h1

variable [Fintype V]

/-- Condition on all clocks outside one trace U. The coefficient z U is
removed. This holds even for an unpadded trace. -/
theorem trace_run (hw : ∀ S ∈ T, 0 ≤ w S) (ht : ∀ S ∈ T, S.card < r)
    (hπ : C.Roots T w π) (hR : ∀ p ∈ Set.Ioo (0:ℝ) 1, 0 ≤ R p)
    {U : Finset V} (hu : U ∈ T) (L : List V) (cover : ∀ i ∈ U, i ∈ L)
    (σ : V → ℝ) (z : Finset V → ℝ) :
    let Q := forced π U L σ
    let p := fun J => π (Q J)
    let H := fun J => C.h (p J)
    let W := fun J => 2^r*(1-p J)^r
    let I := fun j J => W J * primitive U.card j (eta C (p J))
    let m := fun J => overlap r T w (Q J) (p J) (H J) (C.τ (p J)) U
    let a := fun J => H J ^ J.card
    let g := fun J => factor r U.card J.card (p J) (H J)
    let u := fun J i => 1-C.h (threshold π σ i J (outsideOrder U L σ))
    (∫ t, unitCost C R T w π U (outcome π L (resample U σ t)) ∂iid C.distribution.measure) ≤
      W ∅ + (∑ J ∈ U.powerset, g J*a J*(R (p J)*m J*z J^(U \ J).card)) +
      ∑ J ∈ U.powerset, ∑ i ∈ U \ J,
        (I J.card (insert i J) - I J.card J +
          g J*a J*early (U \ J) (u J) (1-H J) (z J) (R (p J)) i) := by
  intro Q p H W I m a g u
  have anti := hπ.anti hw
  have hp (J) : p J ∈ Set.Ioo (0:ℝ) 1 := (hπ _).1
  have hh (J) : 0 < H J := C.hpos (Set.Ioo_subset_Icc_self (hp J))
  have hn (J) : 0 ≤ g J := by
    have h1 : 0 ≤ 1-p J/H J := sub_nonneg.mpr ((div_le_one (hh J)).mpr (C.above _ (hp J)))
    have h2 := (sub_pos.mpr (hp J).2).le
    change 0 ≤ (2:ℝ)^r * ((1-p J/H J)^J.card * (1-p J)^(r-U.card))
    positivity
  have hu' (J) (i : V) : 0 ≤ u J i := by
    have h1 : 0 < threshold π σ i J (outsideOrder U L σ) :=
      threshold_pos (fun P => (hπ P).1.1) _ _ _
    have h2 : threshold π σ i J (outsideOrder U L σ) ≤ p J :=
      threshold_le_root anti (schedule_ordered _ _) i J
    exact sub_nonneg.mpr ((C.hm ⟨h1.le,h2.trans (hp J).2.le⟩ (by simp)
      (h2.trans (hp J).2.le)).trans_eq C.h1)
  rw [partition π C.distribution.measure anti U L cover]
  refine le_trans (le_of_eq (sum_congr rfl fun J hJ => congrArg
    (chance π C.distribution.measure U L σ J * ·)
    (unit_eq (C := C) (R := R) (T := T) (w := w) (π := π)
      (forced_inter π U L σ (mem_powerset.mp hJ))))) ?_
  exact trace_cost U (chance π C.distribution.measure U L σ) g a (fun J => R (p J)) m
    (fun J => 1-H J) z W (fun J => eta C (p J)) u
    (fun J _ => pow_nonneg (hh J).le _) (fun J _ => hn J) (fun J _ => hR _ (hp J))
    (fun J _ => overlap_bounds hw ht hπ (Q J) U) (fun J _ i _ => hu' J i)
    (fun J _ => conditional_run hπ hw U J σ L cover)
    (fun J hJ => factor_late (C := C) hJ (ht U hu) (hp J))

end TwoColours
