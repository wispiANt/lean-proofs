module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/- Combines extracts from the EMC finite-slice modules with narrower imports. See README.md. -/
open Finset

noncomputable section

namespace EMC

variable {α : Type*}

def avg (A : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

abbrev layer (k : ℕ) (s : Finset α) := s.powersetCard k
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
open Finset
namespace EMC
noncomputable section

variable {α : Type*} [DecidableEq α]

private theorem card_filter_powersetCard_subset (A s : Finset α) (k : ℕ)
    (ha : A ⊆ s) (hk : A.card ≤ k) :
    ((s.powersetCard k).filter fun X => A ⊆ X).card =
      (s.card - A.card).choose (k - A.card) := by
  rw [← card_sdiff_of_subset ha, ← card_powersetCard]
  apply card_bij' (fun X _ => X \ A) (fun Y _ => Y ∪ A)
  · intro X hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _), by
      rw [card_sdiff_of_subset h,hc]⟩
  · intro Y hy
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
    obtain ⟨hs,hd⟩ := subset_sdiff.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hs ha, by
      rw [card_union_of_disjoint hd,hc,Nat.sub_add_cancel hk]⟩, subset_union_right⟩
  · intro X hx
    exact sdiff_union_of_subset (mem_filter.mp hx).2
  · intro Y hy
    have hd := (subset_sdiff.mp (mem_powersetCard.mp hy).1).2
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,disjoint_left.mp hd h⟩⟩

/-- This includes the zero case when the prescribed set is larger than the layer. -/
theorem avg_subset (k : ℕ) {A s : Finset α} (hAs : A ⊆ s) (hk : k ≤ s.card) :
    avg (layer k s) (fun X => if A ⊆ X then (1:ℝ) else 0) =
      (k.descFactorial A.card : ℝ) / s.card.descFactorial A.card := by
  unfold avg layer
  by_cases h : A.card ≤ k
  · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_filter_powersetCard_subset A s k hAs h,
        card_powersetCard]
    have hp : (s.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    have hq : (s.card.descFactorial A.card : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.descFactorial_pos.mpr (card_le_card hAs)).ne'
    apply (div_eq_div_iff hp hq).2
    norm_cast
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc
      _ = A.card.factorial * (s.card.choose A.card * (s.card - A.card).choose (k - A.card)) := by ring
      _ = _ := by rw [← Nat.choose_mul h]; ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), Nat.cast_zero, zero_div]
    apply div_eq_zero_iff.2
    left
    refine sum_eq_zero fun X hX => if_neg ?_
    intro hAX
    exact h (by simpa [(mem_powersetCard.1 hX).2] using (card_le_card hAX))
end
end EMC
/-! # A finite filtration argument for slice operators

A function has order at least j when all its moments of degree below j vanish.
A symmetric operator that acts by a nonnegative scalar modulo higher order at
each step is positive semidefinite. The proof uses finite orthogonal projection
and works even if some of the scalars coincide. -/

open Finset

noncomputable section
namespace EMC.Spec

variable {α : Type*}

def dot (A : Finset α) (f g : α → ℝ) : ℝ := avg A fun x => f x * g x

section
variable (A : Finset α) (f g h : α → ℝ) (r : ℝ)

theorem comm : dot A f g = dot A g f := by simp [dot, mul_comm]

theorem sub : dot A (fun x => f x - g x) h = dot A f h - dot A g h := by
  simp [dot, avg, sub_mul, sum_sub_distrib, sub_div]

theorem add : dot A (fun x => f x + g x) h = dot A f h + dot A g h := by
  simp [dot, avg, add_mul, sum_add_distrib, add_div]

theorem scale : dot A (fun x => r * f x) h = r * dot A f h := by
  simp [dot, avg, mul_assoc, ← mul_sum, mul_div_assoc]

theorem nonneg : 0 ≤ dot A f f := by
  unfold dot avg
  exact div_nonneg (sum_nonneg fun x _ => mul_self_nonneg _) (by positivity)

theorem dot_zero (hf : dot A f f = 0) : dot A f g = 0 := by
  by_cases h : A.Nonempty
  · have hA : (A.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    have hz := (div_eq_zero_iff.mp hf).resolve_right hA
    have hx := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ A) => mul_self_nonneg (f x))).mp hz
    unfold dot avg
    rw [sum_eq_zero, zero_div]
    intro x h
    rw [mul_self_eq_zero.mp (hx x h), zero_mul]
  · simp [dot, avg, not_nonempty_iff_eq_empty.mp h]

/-- Gram-Schmidt, in a form that also covers degenerate inner products. -/
theorem project {ι : Type*} (m : ι → α → ℝ) (B : Finset ι) :
    ∃ g, (∀ i ∈ B, dot A g (m i) = 0) ∧
      ∀ h, (∀ i ∈ B, dot A h (m i) = 0) → dot A f h = dot A g h := by
  classical
  induction B using Finset.induction_on generalizing f with
  | empty => exact ⟨f, by simp, fun _ _ => rfl⟩
  | @insert i B hi ih =>
    obtain ⟨g, hg, pg⟩ := ih f
    obtain ⟨v, hv, pv⟩ := ih (m i)
    have eq : ∀ h, (∀ j ∈ B, dot A h (m j) = 0) → dot A h (m i) = dot A v h :=
      fun h hh => (comm _ _ _).trans (pv h hh)
    by_cases hz : dot A v v = 0
    · refine ⟨g, ?_, fun h hh => pg h (fun j hj => hh j (mem_insert_of_mem hj))⟩
      rw [forall_mem_insert]
      exact ⟨(eq _ hg).trans (dot_zero _ _ _ hz), hg⟩
    let r := dot A v g / dot A v v
    refine ⟨fun x => g x - r * v x, ?_, ?_⟩
    · simp only [forall_mem_insert, sub, scale]
      rw [eq g hg, eq v hv, show r * dot A v v = _ from div_mul_cancel₀ _ hz]
      exact ⟨sub_self _, fun j hj => by rw [hg j hj, hv j hj, mul_zero, sub_zero]⟩
    intro h hh
    rw [forall_mem_insert] at hh
    rw [sub, scale, ← eq h hh.2, hh.1, mul_zero, sub_zero, pg _ hh.2]

end

variable [DecidableEq α] {s : Finset α} {k j : ℕ}

def inc (B X : Finset α) : ℝ := if B ⊆ X then 1 else 0

def Van (s : Finset α) (k j : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ B ⊆ s, B.card < j → dot (layer k s) f (inc B) = 0

theorem project_van (s : Finset α) (k j : ℕ) (f : Finset α → ℝ) :
    ∃ g, Van s k j g ∧
      ∀ h, Van s k j h → dot (layer k s) f h = dot (layer k s) g h := by
  simpa only [Van, mem_filter, mem_powerset, and_imp] using
    project (layer k s) f inc (s.powerset.filter fun B => B.card < j)

theorem van_top {f : Finset α → ℝ} (hj : k < j) (hf : Van s k j f) (g : Finset α → ℝ) :
    dot (layer k s) f g = 0 := by
  unfold dot avg
  rw [sum_eq_zero, zero_div]
  intro X hX
  obtain ⟨hXs, hXk⟩ := mem_powersetCard.mp hX
  have h := hf X hXs (hXk ▸ hj)
  unfold dot avg at h
  rw [sum_eq_single_of_mem X hX] at h
  · have hn : ((layer k s).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨_,hX⟩).ne'
    have h0 := (div_eq_zero_iff.mp h).resolve_right hn
    simp [inc] at h0
    simp [h0]
  intro Y hY hne
  have hy : ¬ X ⊆ Y := fun hsub =>
    hne (eq_of_subset_of_card_le hsub (by rw [hXk, (mem_powersetCard.mp hY).2])).symm
  simp [inc, hy]

theorem psd (T : (Finset α → ℝ) → Finset α → ℝ)
    (symm : ∀ f g, dot (layer k s) (T f) g = dot (layer k s) (T g) f)
    (lead : ∀ i, j ≤ i → i ≤ k → ∀ f, Van s k i f →
      ∃ r : ℝ, 0 ≤ r ∧ Van s k (i+1) (fun X => T f X - r * f X))
    (f : Finset α → ℝ) (hf : Van s k j f) :
    0 ≤ dot (layer k s) (T f) f := by
  suffices ∀ n i : ℕ, k < i+n → j ≤ i → ∀ g, Van s k i g → 0 ≤ dot (layer k s) (T g) g by
    exact this (k+1) j (by omega) le_rfl f hf
  intro n
  induction n with
  | zero =>
    intro i hn _ g hg
    rw [comm, van_top (by omega) hg]
  | succ n ih =>
    intro i hn hi g hg
    by_cases hik : k < i
    · rw [comm, van_top hik hg]
    obtain ⟨v, hv, pv⟩ := project_van s k (i+1) g
    obtain ⟨r, hr, hT⟩ := lead i hi (by omega) _ hg
    have hv' : Van s k i v := fun B hB h => hv B hB (by omega)
    obtain ⟨t, _, ht⟩ := lead i hi (by omega) _ hv'
    have p := pv _ hT
    have q := pv _ ht
    have e := pv _ hv
    rw [comm _ g _, comm _ v _, sub, sub, scale, scale, symm g v, e] at p
    rw [comm _ g _, comm _ v _, sub, sub, scale, scale, comm _ v g, e] at q
    have u := nonneg (layer k s) (fun X => g X - v X)
    rw [sub, comm _ g _, comm _ v _, sub, sub, comm _ v g, e] at u
    have w := ih (i+1) (by omega) (by omega) v hv
    linarith only [p, q, w, mul_nonneg hr u]

end EMC.Spec
end
/-! # Leading multipliers for disjoint averages -/

open Finset
noncomputable section
namespace EMC.Spec

def ratio (k n j : ℕ) : ℝ := (k.descFactorial j : ℝ) / n.descFactorial j
def signed (k n j : ℕ) : ℝ := (-1:ℝ)^j * ratio k n j

variable {α : Type*} [DecidableEq α] {s B : Finset α} {k l j : ℕ}
    {f : Finset α → ℝ}

theorem dotK (s : Finset α) (k l : ℕ) (f g : Finset α → ℝ) :
    dot (layer l s) (K k s f) g = dot (layer k s) (K l s g) f := by
  have h := avg_disj_comm s l k (fun X Y => f Y * g X)
  simp only [avg_mul_right, avg_mul_left] at h
  simpa only [dot, K, mul_comm] using h

theorem Kinc (hl : l ≤ s.card - k) {X : Finset α} (hX : X ∈ layer k s) :
    K l s (inc B) X = ratio l (s.card - k) B.card * inc B (s \ X) := by
  have he := card_sdiff_of_subset (mem_powersetCard.mp hX).1
  rw [(mem_powersetCard.mp hX).2] at he
  by_cases h : B ⊆ s \ X
  · rw [show inc B (s \ X) = 1 from if_pos h, mul_one, K]
    unfold inc ratio
    simpa only [he] using avg_subset l h (by omega)
  rw [show inc B (s \ X) = 0 from if_neg h, mul_zero]
  unfold K avg
  rw [sum_eq_zero, zero_div]
  exact fun Y hY => if_neg (fun hBY => h (hBY.trans (mem_powersetCard.mp hY).1))

theorem complement_inc (hB : B ⊆ s) (X : Finset α) :
    inc B (s \ X) = ∑ C ∈ B.powerset, (-1:ℝ)^C.card * inc C X := by
  have he : (B.powerset.filter fun C => C ⊆ X) = (B ∩ X).powerset := by
    ext C
    simp [subset_inter_iff]
  have he' : ((B ∩ X : Finset α) = ∅) ↔ B ⊆ s \ X := by
    simp [subset_sdiff, hB, disjoint_iff_inter_eq_empty]
  simp only [inc, mul_ite, mul_one, mul_zero, ← sum_filter, he, ← he']
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := B ∩ X)).symm

theorem dot_sum {ι : Type*} (s : Finset ι) {β : Type*} (A : Finset β)
    (g : ι → β → ℝ) (h : β → ℝ) :
    dot A (fun X => ∑ i ∈ s, g i X) h = ∑ i ∈ s, dot A (g i) h := by
  simp only [dot, avg, sum_mul, ← sum_div]
  rw [sum_comm]

theorem Van.dotK_inc (hf : Van s k j f) (hl : l ≤ s.card-k) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer l s) (K k s f) (inc B) =
      signed l (s.card-k) B.card * dot (layer k s) f (inc B) := by
  rw [dotK]
  have he : dot (layer k s) (K l s (inc B)) f =
      dot (layer k s) (fun X => ratio l (s.card-k) B.card *
        ∑ C ∈ B.powerset, (-1:ℝ)^C.card * inc C X) f := by
    exact avg_congr fun X hX => by rw [Kinc hl hX, complement_inc hB]
  rw [he, scale, dot_sum, sum_eq_single_of_mem B (mem_powerset_self B)]
  · rw [scale, comm _ (inc B), signed]
    ring
  intro C hC hn
  have h := mem_powerset.mp hC
  rw [scale, comm _ (inc C), hf C (h.trans hB) (by
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hn⟩)
    omega), mul_zero]

theorem Van.applyK (hf : Van s k j f) (hl : l ≤ s.card-k) : Van s l j (K k s f) := by
  intro B hB hc
  rw [hf.dotK_inc hl hB hc.le, hf _ hB hc, mul_zero]

theorem Van.centered (h : avg (layer k s) f = 0) : Van s k 1 f := by
  intro B hB hc
  have hb : B = ∅ := card_eq_zero.mp (by omega)
  simpa [dot, inc, hb] using h

theorem Van.lead {g : Finset α → ℝ} (hf : Van s k j f) (r : ℕ → ℝ)
    (h : ∀ B ⊆ s, B.card ≤ j → dot (layer k s) g (inc B) =
      r B.card * dot (layer k s) f (inc B)) : Van s k (j+1) (fun X => g X - r j * f X) := by
  intro B hB hc
  rw [sub, scale, h B hB (by omega)]
  rcases (Nat.le_of_lt_succ hc).eq_or_lt with he | he
  · rw [he, sub_self]
  rw [hf B hB he, mul_zero, mul_zero, sub_self]

end EMC.Spec
end
noncomputable section
namespace EMC.Spec
variable {k n j l : ℕ}

theorem ratio_nonneg (k n j : ℕ) : 0 ≤ ratio k n j := by
  unfold ratio
  positivity

theorem ratio_trans (k n : ℕ) (h : j ≤ l) :
    ratio k l j * ratio l n j = ratio k n j := by
  have hl : (l.descFactorial j : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne'
  unfold ratio
  rw [div_mul_div_cancel₀ hl]

theorem ratio_step (k n j : ℕ) :
    ratio k n (j+1) = ((k-j:ℕ):ℝ) / (n-j:ℕ) * ratio k n j := by
  simp only [ratio, Nat.descFactorial_succ, Nat.cast_mul, div_mul_div_comm]

theorem ratio_antitone (h : k ≤ n) : Antitone (ratio k n) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [ratio_step]
  apply mul_le_of_le_one_left (ratio_nonneg _ _ _)
  by_cases hj : j < n
  · exact (div_le_one (by exact_mod_cast Nat.sub_pos_of_lt hj : (0:ℝ) < (n-j:ℕ))).mpr
      (by exact_mod_cast Nat.sub_le_sub_right h j)
  simp [Nat.sub_eq_zero_of_le (not_lt.mp hj)]

theorem ratio_one (k n : ℕ) : ratio k n 1 = k / (n:ℝ) := by simp [ratio]

theorem abs_signed (k n j : ℕ) : |signed k n j| = ratio k n j := by
  rw [signed, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (ratio_nonneg _ _ _)]

end EMC.Spec
