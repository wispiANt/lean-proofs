module

public import Dow.ColorWindow
public import Dow.TransportMatching
public import Dow.Count

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Charging high labels to boundary strips of smoothed summands.
Taking one step into the interior of each summand simultaneously also takes
one step into each representation fiber. -/
open Finset
namespace Dow

variable {p : ℕ} [Fact p.Prime]

private def inner (S : Finset (ZMod p)) (t : ZMod p) : ℕ → Finset (ZMod p)
  | 0 => S
  | n + 1 => S.filter fun x => x + t ∈ inner S t n

private lemma inner_sub (S : Finset (ZMod p)) (t : ZMod p) (n : ℕ) :
    inner S t n ⊆ S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact filter_subset ..

private lemma inner_count (S : Finset (ZMod p)) (t : ZMod p) (n : ℕ) :
    #(S \ inner S t n) ≤ n * loss S t := by
  induction n with
  | zero => simp [inner]
  | succ n ih =>
    have hs : S \ inner S t (n+1) ⊆ (S.filter fun x => x+t ∉ S) ∪
        ((S \ inner S t n).image (fun x => x - t)) := by
      intro x hx
      obtain ⟨hx,h'⟩ := mem_sdiff.mp hx
      by_cases hxt : x + t ∈ S
      · have hj : x+t ∉ inner S t n := fun he => h' (mem_filter.mpr ⟨hx,he⟩)
        exact mem_union_right _ (mem_image.mpr ⟨x+t,mem_sdiff.mpr ⟨hxt,hj⟩,by simp⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,hxt⟩)
    rw [Nat.succ_mul, add_comm (n * loss S t)]
    exact (card_le_card hs).trans ((card_union_le ..).trans
      (Nat.add_le_add le_rfl (card_image_le.trans ih)))

private lemma inner_step (S : Finset (ZMod p)) (t : ZMod p) (n : ℕ) :
    inner S t (n+1) ⊆ inner S t n := by
  induction n with
  | zero => exact filter_subset ..
  | succ n ih =>
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, ih (mem_filter.mp hx).2⟩

private lemma inner_shrink (S : Finset (ZMod p)) {t : ZMod p} (ht : t ≠ 0)
    (hs : #S < p) (n : ℕ) : #(inner S t n) ≤ #S - n := by
  induction n with
  | zero => simp [inner]
  | succ n ih =>
    have hsub := inner_step S t n
    rcases (inner S t n).eq_empty_or_nonempty with he | hn
    · simp [subset_empty.mp (he ▸ hsub : inner S t (n+1) ⊆ ∅)]
    have hp := prime_loss_pos _ hn ((card_le_card (inner_sub S t n)).trans_lt hs) ht
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hlt := card_lt_card (ssubset_iff_of_subset hsub |>.mpr
      ⟨x, (mem_filter.mp hx).1, fun ha => (mem_filter.mp hx).2 (mem_filter.mp ha).2⟩)
    omega

private lemma inner_fiber (X Y : Finset (ZMod p)) (t f : ZMod p) (n : ℕ) :
    fiber (inner X t n) (inner Y t n) f = inner (fiber X Y f) t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    simp only [inner, mem_filter, ← ih, mem_fiber, show x+t-f = x-f+t by abel]
    tauto

private lemma fiber_count_le (X Y S T : Finset (ZMod p)) (f : ZMod p) :
    #(fiber X Y f) ≤ #(fiber S T f) + #(X \ S) + #(Y \ T) := by
  have hs : fiber X Y f ⊆ fiber S T f ∪ (X \ S) ∪ ((Y \ T).image fun y => y + f) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_fiber.mp hx
    by_cases h : x-f ∈ T
    · simp only [mem_union, mem_fiber, mem_sdiff]
      tauto
    · exact mem_union_right _ (mem_image.mpr ⟨x-f,mem_sdiff.mpr ⟨hy,h⟩,by simp⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))

private lemma charge (X Y S T : Finset (ZMod p)) (f : ZMod p) :
    #(fiber X Y f) ≤ #(fiber S T f) + #(fiber (X \ S) Y f) +
      #((Y \ T).filter fun y => y + f ∈ X) := by
  have hs : fiber X Y f ⊆ fiber S T f ∪ fiber (X \ S) Y f ∪
      (((Y \ T).filter fun y => y + f ∈ X).image fun y => y + f) := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_fiber.mp hx
    by_cases h : x-f ∈ T
    · simp only [mem_union, mem_fiber, mem_sdiff]
      tauto
    · exact mem_union_right _ (mem_image.mpr ⟨x-f,by simp [hy,h,hx],by simp⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))

private lemma strip (X S : Finset (ZMod p)) (t : ZMod p) (n : ℕ) :
    #(X \ inner S t n) ≤ #(X \ S) + n * loss S t := by
  have hs : X \ inner S t n ⊆ (X \ S) ∪ (S \ inner S t n) := by
    intro x hx
    simp only [mem_sdiff, mem_union] at *
    tauto
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add le_rfl (inner_count ..)))

private lemma charge_count {X Y D S T : Finset (ZMod p)} {t : ZMod p} {r W : ℕ}
    (hd : Degree X Y D r) (ht : t ≠ 0) (hp : #S < p)
    (hx : #(X \ S) ≤ 5 * W) (hx' : #(S \ X) ≤ 5 * W)
    (hy : #(Y \ T) ≤ 5 * W) (hy' : #(T \ Y) ≤ 5 * W)
    (he : ∀ f ∈ D, 20 * W + 2 ≤ #(fiber X Y f)) :
    #D ≤ (1 + loss S t + loss T t) * 2 * r := by
  let n := 20 * W + 2
  let A := X \ inner S t n
  let B := Y \ inner T t n
  have hf (f) (h : f ∈ D) :
      10 * W + 1 ≤ #(fiber A Y f) + #(B.filter fun y => y + f ∈ X) := by
    have hc := charge X Y (inner S t n) (inner T t n) f
    rw [inner_fiber] at hc
    have hm := inner_shrink (fiber S T f) ht ((card_filter_le ..).trans_lt hp) n
    have hb := fiber_count_le S T X Y f
    have h' := he f h
    unfold A B
    unfold n at hm hc ⊢
    omega
  have hd' : Degree A Y D r :=
    ⟨fun x h => hd.row x (mem_sdiff.mp h).1, fun y h =>
      (card_le_card (show D.filter (fun i => y + i ∈ A) ⊆ D.filter (fun i => y + i ∈ X) from
        fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_sdiff.mp (mem_filter.mp hi).2).1⟩)).trans (hd.col y h)⟩
  have hcol : ∑ f ∈ D, #(B.filter fun y => y + f ∈ X) ≤ #B * r := by
    simp only [card_filter]
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => r) ?_).trans (by simp)
    intro y hyb
    simpa only [card_filter] using hd.col y (mem_sdiff.mp hyb).1
  have hs := sum_le_sum hf
  rw [sum_const, smul_eq_mul, sum_add_distrib] at hs
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 10 * W + 1 by omega)
  refine hs.trans ((Nat.add_le_add hd'.sum_le hcol).trans ?_)
  rw [← add_mul]
  have hab : #A + #B ≤ (1 + loss S t + loss T t) * 2 * (10 * W + 1) := by
    refine (Nat.add_le_add (strip X S t n) (strip Y T t n)).trans ?_
    unfold n
    nlinarith
  exact (Nat.mul_le_mul_right _ hab).trans_eq (by ring)

/-- A long common shift with cheap shorter shifts limits the number of high labels.
The estimate is uniform in the ambient prime, the degree and the smoothing length. -/
theorem high_smoothed {X Y D : Finset (ZMod p)} {t : ZMod p} {r L K W : ℕ}
    (hd : Degree X Y D r) (ht : t ≠ 0) (hl : 0 < L) (hp : #X + 5*W < p)
    (hx : loss X (L • t) ≤ K) (hy : loss Y (L • t) ≤ K)
    (hx' : ∀ i : ℕ, i < L → loss X (i • t) ≤ W)
    (hy' : ∀ i : ℕ, i < L → loss Y (i • t) ≤ W)
    (he : ∀ f ∈ D, 20 * W + 2 ≤ #(fiber X Y f)) :
    3 * L * #D ≤ (3 * L + 10 * K) * 2 * r := by
  obtain ⟨S,ha,hb,hc⟩ := smooth_level hl hx'
  obtain ⟨T,hdx,hdy,hdz⟩ := smooth_level hl hy'
  have hs : #S < p := by
    have hh := card_le_card (show S ⊆ (S \ X) ∪ X by
      intro x hx
      simp only [mem_union, mem_sdiff]
      tauto)
    have := hh.trans (card_union_le ..)
    omega
  have hd' := charge_count hd ht hs ha hb hdx hdy he
  have hsum : 3*L*(1 + loss S t + loss T t) ≤ 3*L + 10*K := by
    rw [mul_add, mul_add, mul_one]
    omega
  exact (Nat.mul_le_mul_left _ hd').trans (by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum))

end Dow
