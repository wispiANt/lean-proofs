module

-- Adapted from ThreeWise.{Filtration,Sampling,Layers} (Apache-2.0), including EMC finite-slice averages.
-- Retain disjoint averaging and outside-set sampling only.
public import Many.Cap
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/- Combines extracts from the EMC finite-slice modules with narrower imports. See README.md. -/
open Finset

noncomputable section

namespace EMC

variable {α : Type*}

def avg (A : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

variable [DecidableEq α]

def ind (F : Finset (Finset α)) (X : Finset α) : ℝ := if X ∈ F then 1 else 0

def K (k : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  avg (layer k (s \ X)) f

end EMC
end
namespace EMC
open Finset

variable {α : Type*} [DecidableEq α]

private theorem disj_layer (s A : Finset α) (l : ℕ) :
    layer l (s \ A) = (layer l s).filter (Disjoint A) := by
  ext B
  simp only [layer, mem_powersetCard, mem_filter, Finset.subset_iff, mem_sdiff,
    Finset.disjoint_left]
  grind

private theorem sum_disj_comm (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    ∑ A ∈ layer k s, ∑ B ∈ layer l (s \ A), f A B =
    ∑ B ∈ layer l s, ∑ A ∈ layer k (s \ B), f A B := by
  simp_rw [disj_layer, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun B _ => sum_congr rfl fun A _ => by simp only [disjoint_comm]

private theorem sum_disj_one (s : Finset α) (k l : ℕ) :
    ∑ A ∈ layer k s, ∑ _B ∈ layer l (s \ A), (1 : ℝ) =
      ((s.card - k).choose l : ℝ) * (s.card.choose k : ℝ) := by
  rw [mul_comm]
  refine trans (b := ∑ _A ∈ layer k s, ((s.card - k).choose l : ℝ)) ?_ ?_
  · refine sum_congr rfl fun A hA => ?_
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
    simp [layer, card_sdiff_of_subset hs, hc]
  simp [layer]

private theorem avg_disj_num (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) (f A)) =
      (∑ A ∈ layer k s, ∑ B ∈ layer l (s \ A), f A B) /
        (((s.card - k).choose l : ℝ) * (s.card.choose k : ℝ)) := by
  rw [div_mul_eq_div_div]
  simp only [avg, layer, card_powersetCard]
  congr 1
  rw [Finset.sum_div]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
  rw [card_sdiff_of_subset hs, hc]

/-- Symmetry of the uniform disjoint pair, allowing the two sizes to differ. -/
theorem avg_disj_comm (s : Finset α) (k l : ℕ) (f : Finset α → Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) (f A)) =
    (avg (layer l s) fun B => avg (layer k (s \ B)) fun A => f A B) := by
  rw [avg_disj_num, avg_disj_num s l k (fun B A => f A B), sum_disj_comm,
    ← sum_disj_one s k l, sum_disj_comm s k l (fun _ _ => 1), sum_disj_one]

section
variable {β : Type*} {A : Finset β} {f g : β → ℝ}

theorem avg_const (h : A.Nonempty) (x : ℝ) : avg A (fun _ => x) = x := by
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  simp [avg, ha]

theorem avg_congr (h : ∀ x ∈ A, f x = g x) : avg A f = avg A g := by
  rw [avg, avg, sum_congr rfl h]

theorem avg_mono (h : ∀ x ∈ A, f x ≤ g x) : avg A f ≤ avg A g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_add (A : Finset β) (f g : β → ℝ) :
    (avg A fun x => f x + g x) = avg A f + avg A g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

theorem avg_sub (A : Finset β) (f g : β → ℝ) :
    (avg A fun x => f x - g x) = avg A f - avg A g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

theorem avg_mul_left (A : Finset β) (c : ℝ) (f : β → ℝ) :
    (avg A fun x => c * f x) = c * avg A f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

theorem avg_mul_right (A : Finset β) (c : ℝ) (f : β → ℝ) :
    (avg A fun x => f x * c) = avg A f * c := by
  rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

end

/-- The second row alone is uniform on its layer. -/
theorem avg_disj_marginal (s : Finset α) (k l : ℕ) (h : k+l ≤ s.card) (f : Finset α → ℝ) :
    (avg (layer k s) fun A => avg (layer l (s \ A)) f) = avg (layer l s) f := by
  rw [avg_disj_comm s k l (fun _ => f)]
  refine avg_congr fun B hB => avg_const ?_ _
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
  apply powersetCard_nonempty.mpr
  rw [card_sdiff_of_subset hs, hc]
  omega

end EMC
open Finset EMC
noncomputable section
namespace ThreeWise

variable {α : Type*} [DecidableEq α] {s U : Finset α} {k l : ℕ}

-- Extracted from EMC/SwapAvg.lean for use with the outside-set sampling law.
private theorem sum_as_avg {β : Type*} (S : Finset β) (f : β → ℝ) :
    ∑ b ∈ S, f b = (S.card : ℝ) * avg S f := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  rw [avg, mul_div_cancel₀ _ hc]

/-- Condition on whether a uniform set contains one specified point. -/
theorem avg_insert (s : Finset α) (x : α) (hx : x ∉ s) (k : ℕ) (hk : 1 ≤ k)
    (f : Finset α → ℝ) :
    avg (layer k (insert x s)) f =
      ((k : ℝ) / (s.card + 1)) * avg (layer (k-1) s) (fun A => f (insert x A)) +
      (1 - (k : ℝ) / (s.card + 1)) * avg (layer k s) f := by
  obtain _ | k := k
  · omega
  rw [Nat.succ_sub_one]
  by_cases h : k ≤ s.card
  · have hinj : Set.InjOn (insert x) (s.powersetCard k : Set (Finset α)) := by
      intro a ha b hb he
      have ha' : x ∉ a := fun h => hx ((mem_powersetCard.mp ha).1 h)
      have hb' : x ∉ b := fun h => hx ((mem_powersetCard.mp hb).1 h)
      simpa only [erase_insert ha', erase_insert hb'] using congrArg (fun t : Finset α => t.erase x) he
    have hd : Disjoint (s.powersetCard k.succ) ((s.powersetCard k).image (insert x)) := by
      refine disjoint_left.mpr fun A hA hm => ?_
      obtain ⟨B, _, rfl⟩ := mem_image.mp hm
      exact hx ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
    have hden : (↑((s.card + 1).choose k.succ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (Nat.succ_le_succ h)
    have hp : ((s.card.choose k) : ℝ) =
        ((s.card + 1).choose k.succ : ℝ) * (k.succ : ℝ) / (s.card + 1) := by
      rw [eq_div_iff (by positivity), mul_comm]
      exact_mod_cast Nat.add_one_mul_choose_eq s.card k
    have hq : ((s.card.choose k.succ) : ℝ) =
        ((s.card + 1).choose k.succ : ℝ) - (s.card.choose k : ℝ) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast (Nat.choose_succ_succ s.card k).symm
    unfold layer
    rw [avg, card_powersetCard, card_insert_of_notMem hx, powersetCard_succ_insert hx,
      sum_union hd, sum_image hinj, sum_as_avg, sum_as_avg, card_powersetCard, card_powersetCard,
      hq, hp, div_eq_iff hden]
    ring
  · have h₀ : (insert x s).card < k.succ := by rw [card_insert_of_notMem hx]; omega
    simp [layer, powersetCard_eq_empty.mpr h₀, powersetCard_eq_empty.mpr (show s.card < k by omega),
      powersetCard_eq_empty.mpr (show s.card < k.succ by omega), avg]


/-- A draw from U leaves the next draw uniform on the smaller ground set s. -/
theorem avoid_marginal (hs : s ⊆ U) (h : k+l ≤ s.card) (f : Finset α → ℝ) :
    avg (layer k U) (fun A => avg (layer l (s \ A)) f) = avg (layer l s) f := by
  induction U using Finset.strongInductionOn generalizing k with
  | _ U ih =>
    by_cases he : U ⊆ s
    · rw [Subset.antisymm he hs]
      exact avg_disj_marginal _ _ _ h _
    obtain ⟨x,hx,hxs⟩ := Finset.not_subset.mp he
    have ht : s ⊆ U.erase x := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; exact hxs hy, hs hy⟩
    by_cases hk : k = 0
    · simp [hk,layer,avg]
    have e (A : Finset α) : s \ insert x A = s \ A := by
      ext y
      simp only [mem_sdiff,mem_insert]
      grind
    conv_lhs => rw [← insert_erase hx, avg_insert _ x (notMem_erase _ _) k (by omega)]
    simp_rw [e]
    rw [ih _ (erase_ssubset hx) ht (show k-1+l ≤ s.card by omega),
      ih _ (erase_ssubset hx) ht h]
    ring

private theorem avg_swap {β : Type*} (A : Finset β) (f : β → β → ℝ) :
    avg A (fun X => avg A (f X)) = avg A (fun Y => avg A fun X => f X Y) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

def experiment (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → ℝ) :=
  avg (layer k U) fun X => avg (layer k U) fun Y => avg (layer k U) fun Z =>
    avg (layer l (((U \ X) \ Y) \ Z)) (f X Y Z)

private theorem swap12 (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l f = experiment U k l (fun X Y Z => f Y X Z) := by
  unfold experiment
  rw [avg_swap]
  refine avg_congr fun X _ => avg_congr fun Y _ => avg_congr fun Z _ => ?_
  rw [show (U \ Y) \ X = (U \ X) \ Y by ext; simp [and_assoc,and_left_comm,and_comm]]

private theorem swap23 (U : Finset α) (k l : ℕ)
    (f : Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l f = experiment U k l (fun X Y Z => f X Z Y) := by
  refine avg_congr fun X _ => ?_
  rw [avg_swap]
  refine avg_congr fun Y _ => avg_congr fun Z _ => ?_
  rw [show ((U \ X) \ Z) \ Y = ((U \ X) \ Y) \ Z by ext; simp [and_assoc,and_left_comm,and_comm]]

private theorem remaining (V X : Finset α) : V.card ≤ (V \ X).card + X.card := by
  have := card_le_card (show V ⊆ (V \ X) ∪ X by
    intro x hx
    by_cases h : x ∈ X <;> simp [h,hx])
  exact this.trans (card_union_le _ _)

/-- Joint marginal for the first draw and the final outside draw. -/
theorem experiment_first (h : 3*k+l ≤ U.card) (f : Finset α → Finset α → ℝ) :
    experiment U k l (fun X _ _ H => f X H) =
      avg (layer l U) fun H => avg (layer k (U \ H)) fun X => f X H := by
  rw [← avg_disj_comm U k l f]
  refine avg_congr fun X hx => ?_
  have hc := (mem_powersetCard.mp hx).2
  have hr := remaining U X
  refine Eq.trans ?_ (avoid_marginal (k := k) (l := l)
    (show U \ X ⊆ U from sdiff_subset) (by omega) (f X))
  refine avg_congr fun Y hy => ?_
  have hd := (mem_powersetCard.mp hy).2
  have hr' := remaining (U \ X) Y
  exact avoid_marginal (k := k) (l := l) (U := U) (s := (U \ X) \ Y) (sdiff_subset.trans sdiff_subset) (by omega) (f X)

private theorem exp_sub (U : Finset α) (k l : ℕ)
    (f g : Finset α → Finset α → Finset α → Finset α → ℝ) :
    experiment U k l (fun X Y Z H => f X Y Z H - g X Y Z H) =
    experiment U k l f - experiment U k l g := by
  simp only [experiment, avg_sub]

/-- Finite union bound with a test selecting exactly the extra sets where
the restricted density is below one third. -/
theorem missing_cube (h : 3*k+l ≤ U.card) (F E : Finset (Finset α)) :
    avg (layer l U) (fun H => ind E H * max (1-3*K k U (ind F) H) 0) ≤
      (1 - avg (layer k U) (ind F))^3 := by
  let w := fun H => if 0 < 1-3*K k U (ind F) H then ind E H else 0
  let e := fun (X : Finset α) (H : Finset α) => w H * ind F X
  let c := fun (_ _ _ : Finset α) (H : Finset α) => w H
  let d := fun X => 1 - ind F X
  have ha : (layer k U).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hm (H) (hh : H ∈ layer l U) : (layer k (U \ H)).Nonempty := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hh
    apply powersetCard_nonempty.mpr
    rw [card_sdiff_of_subset hs,hc]
    omega
  have h1 : experiment U k l c = avg (layer l U) w := by
    rw [show c = (fun (_ _ _ : Finset α) H => w H) from rfl,
      experiment_first h (fun _ H => w H)]
    exact avg_congr fun H hh => avg_const (hm _ hh) _
  have h2 : experiment U k l (fun X _ _ => e X) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [experiment_first h e]
    exact avg_congr fun H _ => avg_mul_left _ _ _
  have h3 : experiment U k l (fun _ Y _ => e Y) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [swap12]
    exact h2
  have h4 : experiment U k l (fun _ _ Z => e Z) =
      avg (layer l U) (fun H => w H * K k U (ind F) H) := by
    rw [swap23]
    exact h3
  let g := fun X Y Z H => c X Y Z H - e X H - e Y H - e Z H
  have he : avg (layer l U) (fun H => ind E H * max (1-3*K k U (ind F) H) 0) =
      experiment U k l g := by
    unfold g
    rw [exp_sub _ _ _ _ (fun _ _ Z => e Z), exp_sub _ _ _ _ (fun _ Y _ => e Y),
        exp_sub _ _ _ c (fun X _ _ => e X),h1,h2,h3,h4]
    rw [← avg_sub, ← avg_sub, ← avg_sub]
    refine avg_congr fun H _ => ?_
    unfold w
    split
    · next h => rw [max_eq_left h.le]; ring
    · next h => rw [max_eq_right (le_of_not_gt h)]; ring
  rw [he]
  have hd : avg (layer k U) d = 1 - avg (layer k U) (ind F) := by
    unfold d
    rw [avg_sub,avg_const ha]
  have eq : (avg (layer k U) fun X => avg (layer k U) fun Y =>
      avg (layer k U) fun Z => d X * d Y * d Z) = (1-avg (layer k U) (ind F))^3 := by
    simp only [avg_mul_left,avg_mul_right,hd]
    ring
  rw [← eq]
  refine avg_mono fun X hx => avg_mono fun Y hy => avg_mono fun Z hz => ?_
  have hn : (layer l (((U \ X) \ Y) \ Z)).Nonempty := by
    have := (mem_powersetCard.mp hx).2
    have := (mem_powersetCard.mp hy).2
    have := (mem_powersetCard.mp hz).2
    have := remaining U X
    have := remaining (U \ X) Y
    have := remaining ((U \ X) \ Y) Z
    apply powersetCard_nonempty.mpr
    omega
  refine (avg_mono ?_).trans (avg_const hn (d X * d Y * d Z)).le
  intro H _
  have hw : w H = 0 ∨ w H = 1 := by unfold w ind; split_ifs <;> simp
  unfold g c e d
  rcases hw with hw|hw <;> rw [hw] <;> simp only [ind] <;> split_ifs <;> norm_num

end ThreeWise
namespace ThreeWise
noncomputable section
variable {n : ℕ}
def missing (F : Family n) (k : ℕ) : ℝ := 1 - (count F k : ℝ) / n.choose k

theorem layer_density (F : Family n) (k : ℕ) :
    avg (layer k univ) (ind F) = (count F k : ℝ) / n.choose k := by
  have eq : (layer k univ).filter (fun X => X ∈ F) = layer k univ ∩ F := by ext; simp
  unfold avg ind
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one,card_powersetCard,card_fin]
  rfl

theorem missing_nonneg (F : Family n) (hk : k ≤ n) : 0 ≤ missing F k :=
  sub_nonneg.mpr ((div_le_one (by exact_mod_cast Nat.choose_pos hk :
    (0:ℝ) < n.choose k)).mpr (count_le F k))
end
end ThreeWise
