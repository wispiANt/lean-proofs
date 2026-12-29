module

public import Myers.PaymentMixed

@[expose] public section

/-! A qualifying pair touching the initial segment buys
one unit of the mixed slack. All counts are on the full point set V. -/
namespace Myers.Payment
open Finset

private theorem P_strict {f g : ℕ → ℕ} {n : ℕ} (h : ∀ x, f x ≤ g x)
    (hn : f n < g n) (s : ℕ) : P^[s] f n < P^[s] g n := by
  induction s with
  | zero => exact hn
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sum_lt_sum (fun x _ => Pit_mono h s x) ⟨n, mem_range.mpr (Nat.lt_succ_self _), ih⟩

theorem G_strict {s x y i : ℕ} (hx : x < y) (hy : y ≤ R s i) :
    G s y i < G s x i :=
  P_strict (f := fun j => R s j - y) (g := fun j => R s j - x)
    (fun j => by omega) (by omega) s

variable {α : Type*} [LinearOrder α] (red blue : α → α → Prop) [DecidableRel red]
  [DecidableRel blue] [IsTrans α blue] [Std.Irrefl blue]

theorem pair_loss {U V : Finset α} (hs : U ⊆ V) {v y z : α}
    (hy : y ∈ V) (hz : z ∈ V) (hzy : red z y) (hyv : red y v) (hzu : z ∉ U) :
    ch red 2 U v < ch red 2 V v := by
  have hlt : ch red 1 U y < ch red 1 V y := by
    rw [ch_one, ch_one]
    refine card_lt_card ⟨filter_subset_filter _ hs, fun hh => ?_⟩
    exact hzu (mem_filter.mp (hh (mem_filter.mpr ⟨hz,hzy⟩))).1
  conv_lhs => rw [ch]
  conv_rhs => rw [ch]
  apply lt_of_le_of_lt (sum_le_sum_of_subset (filter_subset_filter _ hs))
  exact sum_lt_sum (fun x _ => ch_mono red hs 1 x) ⟨y, mem_filter.mpr ⟨hy,hyv⟩, hlt⟩

theorem quota {V : Finset α} {v : α} (hv : v ∈ V) {i : ℕ} (hi : i < deg blue V v) :
    ch blue 2 (up blue V i) v ≤ min (ch blue 2 V v) (ch blue 3 V v / (i+1)) := by
  refine le_min (ch_mono blue (filter_subset _ _) _ _) ?_
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hc : (∑ _ ∈ range (i+1), ch blue 2 (up blue V i) v) = ch blue 2 (up blue V i) v * (i+1) := by simp [Nat.mul_comm]
  rw [ch_succ blue (le_max_left (#V) (i+1)) 2 hv, ← hc]
  apply le_trans _ (sum_le_sum_of_subset (range_mono (le_max_right _ _)))
  refine sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hv' : v ∈ up blue V j := mem_filter.mpr ⟨hv,hj'.trans_lt hi⟩
  rw [ite_eq_left hv']
  apply ch_mono blue
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hj'.trans_lt (mem_filter.mp hx).2⟩

theorem gain_unit {V : Finset α} {v y z : α} (hv : v ∈ V)
    (hy : y ∈ V) (hz : z ∈ V) (hzy : red z y) (hyv : red y v)
    {h i : ℕ} (hi : i ≤ h) (hz' : deg blue V z ≤ i) (hv' : i < deg blue V v)
    (hlim : ch red 2 V v + min (ch blue 2 V v) (ch blue 3 V v / (i+1)) ≤
      (h+2+1-(i+1)).choose 2) :
    1 ≤ gain red blue V 2 h v := by
  have he : v ∈ up blue V i := mem_filter.mpr ⟨hv,hv'⟩
  have hne : z ∉ up blue V i := fun hs => hz'.not_gt (mem_filter.mp hs).2
  have hl := pair_loss red (filter_subset _ _) hy hz hzy hyv hne
  have ht : ch red 2 V v + ch blue 2 (up blue V i) v ≤ R 2 (h-i) := by
    rw [R, w_choose, show h-i+2 = h+2+1-(i+1) by omega]
    exact le_trans (Nat.add_le_add_left (quota blue hv hv') _) hlim
  apply le_trans _ (single_le_sum (f := diff red blue V 2 h v) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hg := G_strict (Nat.add_lt_add_right hl _) ht
  simp only [diff, he, ↓reduceIte]
  exact Nat.sub_pos_of_lt hg

end Myers.Payment
