module

public import Dow.Basic

@[expose] public section

/-! Exact endpoint examples and the two-span path estimate. -/

open Finset

namespace Dow
variable {p : ℕ}

private lemma initial_inj {b : ℕ} (hb : b ≤ p) :
    Set.InjOn (fun j : ℕ => (j : ZMod p)) ↑(range b) := by
  intro i hi j hj hij
  have he := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hb),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hb)] at he
  exact he

private lemma initial_card {b : ℕ} (hb : b ≤ p) :
    #((range b).image fun j : ℕ => (j : ZMod p)) = b := by
  rw [card_image_of_injOn (initial_inj hb), card_range]

private lemma interval_card {r b : ℕ} (hb : b ≤ p) :
    #((Ico r b).image fun j : ℕ => (j : ZMod p)) = b - r := by
  rw [card_image_of_injOn, Nat.card_Ico]
  exact (initial_inj hb).mono fun i hi => mem_range.mpr (mem_Ico.mp hi).2

private lemma neg_interval_card {r b : ℕ} (hb : b ≤ p) :
    #((Ico r b).image fun j : ℕ => -(j : ZMod p)) = b - r := by
  rw [card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj hij
  exact initial_inj hb (mem_range.mpr (mem_Ico.mp hi).2)
    (mem_range.mpr (mem_Ico.mp hj).2) (neg_injective hij)

/-- Counting the surviving sites is easier than counting the two deleted ends. -/
private lemma deleted_le {G : Type*} [DecidableEq G] {B C D : Finset G} {r : ℕ}
    (f : G → G) (hf : Function.Injective f) (hc : C ⊆ B)
    (hl : ∀ i ∈ D, f i ∉ C) (hs : #B ≤ #C + r) :
    #(D.filter fun i => f i ∈ B) ≤ r := by
  let S := D.filter fun i => f i ∈ B
  have hsub : S.image f ⊆ B \ C := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hd, hb⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hb, hl i hd⟩
  have h := card_le_card hsub
  rw [card_sdiff_of_subset hc, card_image_of_injective _ hf] at h
  exact h.trans (by omega)

/-- Number of live sums in the endpoint examples. -/
def endpointLive (n r : ℕ) : ℕ :=
  if n ≤ 2*r then 0 else if n = 2*r+1 then 1 else n-1-2*r

variable [NeZero p]

/-- Use the interval lengths min(r+1,⌊n/2⌋) and its complement b.
Each row covers the whole live interval [r,b), and a column only needs
one live entry when the shorter length exceeds r. -/

theorem endpoint_example {n r : ℕ} (hn : 2 ≤ n) (hp : n ≤ p) :
    ∃ X Y D : Finset (ZMod p), X.Nonempty ∧ Y.Nonempty ∧ #X + #Y = n ∧
      Degree X Y D r ∧ #D + endpointLive n r = p := by
  let a := min (r+1) (n/2)
  let b := n-a
  have ha : 0 < a := by unfold a; omega
  have har : a ≤ r+1 := min_le_left _ _
  have hab : a ≤ b := by unfold b a; omega
  have hb : b ≤ p := by unfold b; omega
  let X := (range a).image fun i : ℕ => (i : ZMod p)
  let Y := (Ico 0 b).image fun j : ℕ => -(j : ZMod p)
  let S := (Ico r b).image fun j : ℕ => (j : ZMod p)
  have hx : #X = a := initial_card (hab.trans hb)
  have hy : #Y = b := by simpa only [Nat.sub_zero] using neg_interval_card (r := 0) hb
  refine ⟨X, Y, Sᶜ, card_pos.mp (by omega), card_pos.mp (by omega),
    by unfold b at *; omega, ⟨?_, ?_⟩, ?_⟩
  · intro x h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have hi' := mem_range.mp hi
    let C := (Ico (r-i) (b-i)).image fun j : ℕ => -(j : ZMod p)
    apply deleted_le (C := C) (fun t => (i : ZMod p) - t) (by
      intro s t he; exact sub_right_inj.mp he)
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
      obtain ⟨_, hu⟩ := mem_Ico.mp hj
      exact mem_image.mpr ⟨j, mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · intro t ht hc
      obtain ⟨j, hj, he⟩ := mem_image.mp hc
      obtain ⟨hl, hu⟩ := mem_Ico.mp hj
      apply mem_compl.mp ht
      refine mem_image.mpr ⟨i+j, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_add]
      linear_combination -he
    · have hc : #C = b-i-(r-i) := neg_interval_card (by omega)
      omega
  · intro y h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    obtain ⟨_, hj'⟩ := mem_Ico.mp hj
    let C := (Ico (r-j) (min a (b-j))).image fun i : ℕ => (i : ZMod p)
    apply deleted_le (C := C) (fun t => -(j : ZMod p) + t) (by
      intro s t he; exact add_left_cancel he)
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      obtain ⟨_, hu⟩ := mem_Ico.mp hi
      exact mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
    · intro t ht hc
      obtain ⟨i, hi, he⟩ := mem_image.mp hc
      obtain ⟨hl, hu⟩ := mem_Ico.mp hi
      apply mem_compl.mp ht
      refine mem_image.mpr ⟨i+j, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_add]
      linear_combination he
    · have hc : #C = min a (b-j) - (r-j) := interval_card (by omega)
      omega
  · have hs : #S = b-r := interval_card hb
    rw [card_compl, ZMod.card, hs]
    unfold endpointLive b a
    split_ifs <;> omega

variable {X Y D : Finset (ZMod p)} {r : ℕ}

omit [NeZero p] in
private lemma row_inter (hd : Degree X Y D r) {x : ZMod p} (hx : x ∈ X) :
    #(D ∩ Y.image (fun y => x-y)) ≤ r := by
  apply le_trans _ (hd.row x hx)
  apply card_le_card
  intro i hi
  obtain ⟨hi, hs⟩ := mem_inter.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
  exact mem_filter.mpr ⟨hi, by simpa using hy⟩

omit [NeZero p] in
private lemma col_inter (hd : Degree X Y D r) {y : ZMod p} (hy : y ∈ Y) :
    #(D ∩ X.image (fun x => x-y)) ≤ r := by
  apply le_trans _ (hd.col y hy)
  apply card_le_card
  intro i hi
  obtain ⟨hi, hs⟩ := mem_inter.mp hi
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  exact mem_filter.mpr ⟨hi, by simpa using hx⟩

theorem boundary_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hn : #X + #Y ≤ 2*r+1) : #D + endpointLive (#X + #Y) r ≤ p := by
  have ht := card_le_univ D
  rw [ZMod.card] at ht
  unfold endpointLive
  split_ifs <;> try omega
  by_contra! hc
  have he : D = univ := eq_of_subset_of_card_le (subset_univ D) (by
    rw [card_univ, ZMod.card]; omega)
  obtain ⟨x, hxx⟩ := hx
  obtain ⟨y, hyy⟩ := hy
  have h1 := row_inter hd hxx
  have h2 := col_inter hd hyy
  rw [he, univ_inter, card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)] at h1
  rw [he, univ_inter, card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at h2
  omega

/-- The row at x and column at y only meet at their corner. -/
theorem path_upper (hd : Degree X Y D r) {x y : ZMod p} (hx : x ∈ X) (hy : y ∈ Y)
    (corner : ∀ a ∈ X, ∀ b ∈ Y, x-b = a-y → a = x) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  let A := Y.image (fun b => x-b)
  let B := X.image (fun a => a-y)
  have ha : #A = #Y := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have hb : #B = #X := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have hi : #(A ∩ B) ≤ 1 := by
    rw [← card_singleton (x-y)]
    apply card_le_card
    intro i h
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    obtain ⟨b, hbb, rfl⟩ := mem_image.mp h₁
    obtain ⟨a, haa, he⟩ := mem_image.mp h₂
    rw [mem_singleton, ← he, corner a haa b hbb he.symm]
  have hm : #(D ∩ (A ∪ B)) ≤ r+r := by
    rw [inter_union_distrib_left]
    exact (card_union_le _ _).trans (Nat.add_le_add (row_inter hd hx) (col_inter hd hy))
  have ht := card_le_univ (D ∪ (A ∪ B))
  rw [ZMod.card] at ht
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter D (A ∪ B)
  omega

/-- Independent shifts and a common dilation put the two sets in arcs
whose spans have sum strictly less than the modulus. -/
theorem two_span_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (f : ZMod p →+ ZMod p) (hf : Function.Injective f) (u v : ZMod p)
    {m n : ℕ} (h : m+n < p)
    (hu : ∀ a ∈ X, (f a + u).val ≤ m) (hv : ∀ b ∈ Y, (f b + v).val ≤ n) :
    #D + #X + #Y ≤ p + 1 + 2*r := by
  obtain ⟨x, hxx, hx'⟩ := X.exists_min_image (fun a => (f a + u).val) hx
  obtain ⟨y, hyy, hy'⟩ := Y.exists_min_image (fun b => (f b + v).val) hy
  apply path_upper hd hxx hyy
  intro a ha b hb he
  have hsum : f x + u + (f y + v) = f a + u + (f b + v) := by
    have hh := congrArg f he
    rw [map_sub, map_sub] at hh
    linear_combination hh
  have he' : (f x + u).val + (f y + v).val = (f a + u).val + (f b + v).val := by
    have hh := congrArg ZMod.val hsum
    rw [ZMod.val_add_of_lt ((Nat.add_le_add (hu x hxx) (hv y hyy)).trans_lt h),
        ZMod.val_add_of_lt ((Nat.add_le_add (hu a ha) (hv b hb)).trans_lt h)] at hh
    exact hh
  have hax := hx' a ha
  have hby := hy' b hb
  apply hf
  apply add_right_cancel (b := u)
  exact ZMod.val_injective _ (by omega)

end Dow
