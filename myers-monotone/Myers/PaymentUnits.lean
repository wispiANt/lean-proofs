module

public import Myers.PaymentAlign
public import Myers.PaymentUnit
public import Myers.PaymentEarly
public import Myers.PaymentDirection

@[expose] public section

/-! Lift the mixed slack into the combinatorial payment inequality. -/
namespace Myers.Payment
open Finset
variable {α : Type*} [LinearOrder α] [Fintype α]
variable (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
  [IsTrans α red] [IsTrans α blue] [Std.Irrefl red] [Std.Irrefl blue]

omit [IsTrans α red] [Std.Irrefl red] in
theorem direct_unit (r : α → α → Bool) (x : α) (l : List α) (k : α → Bool)
    {h : ℕ} (hh : 1 ≤ h) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2)
    (ha : ∀ c y a, x :: l = c ++ y :: a → ∀ z ∈ a, r y z → red z y)
    (hb : ∀ c y a, x :: l = c ++ y :: a → deg blue univ y ≤ a.length)
    (hs : Word.Selected ((h+2).choose 2) k l)
    (hw : witness r x j (l.filter k) = true) (hd : j ≤ deg blue univ x)
    (hn : ch red 2 univ x + min (ch blue 2 univ x) (ch blue 3 univ x / j) ≤
      (h+2+1-j).choose 2) :
    1 ≤ gain red blue univ 2 h x := by
  obtain ⟨c,y,b,z,a,he,ha',hy,hz⟩ := selected_witness r x hj' hs hw
  have hyx := ha [] x l rfl y (by simp [he]) hy
  have hzy := ha (x::c) y (b++z::a) (by simp [he]) z (by simp) hz
  have hzp := hb (x :: (c ++ [y] ++ b)) z a (by simp [he])
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact gain_unit red blue (mem_univ _) (mem_univ _) (mem_univ _)
    hzy hyx (by omega : i ≤ h) (by omega) hd hn

theorem unitAt_le (x : α) (l : List α) (k : α → Bool)
    {h : ℕ} (hh : 1 ≤ h) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2)
    (ha : Aligned red blue (x::l)) (hd : (x::l).Nodup)
    (hs : Word.Selected ((h+2).choose 2) k l)
    (hu : unitAt (h+2) j x (l.filter k) (profile x l) = true) :
    1 ≤ gain red blue univ 2 h x + gain blue red univ 2 h x := by
  have hb (c : List α) (y : α) (a : List α) (he : x :: l = c ++ y :: a)
      (s : α → α → Prop) [DecidableRel s] (hp : ∀ z, s z y → z ∈ a) :
      deg s univ y ≤ a.length := by
    apply le_trans _ (List.toFinset_card_le a)
    exact card_le_card fun z hz => List.mem_toFinset.mpr (hp z (mem_filter.mp hz).2)
  rw [aligned_profile red blue ha hd] at hu
  obtain ⟨hx,hl⟩ := List.nodup_cons.mp hd
  obtain ⟨he₁,he₂⟩ := aligned_deg red blue ha hl
  simp only [unitAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with ⟨⟨hd,hn⟩,hw⟩|⟨⟨hd,hn⟩,hw⟩
  · apply Nat.le_add_right_of_le
    refine direct_unit red blue below x l k hh hj hj' ?_ ?_ hs hw ?_ hn
    · exact fun c y a he z hz hr => (ha c y a he z).1.mpr ⟨hz,of_decide_eq_true hr⟩
    · exact fun c y a he => hb c y a he blue (fun z hz => ((ha c y a he z).2.mp hz).1)
    · rw [← he₂, ← right_eq hx]
      exact hd.trans (((List.filter_sublist (p := k) (l := l)).filter _).length_le)
  · apply Nat.le_add_left_of_le
    refine direct_unit blue red above x l k hh hj hj' ?_ ?_ hs hw ?_ hn
    · exact fun c y a he z hz hr => (ha c y a he z).2.mpr ⟨hz,of_decide_eq_true hr⟩
    · exact fun c y a he => hb c y a he red (fun z hz => ((ha c y a he z).1.mp hz).1)
    · rw [← he₁]
      exact hd.trans (((List.filter_sublist (p := k) (l := l)).filter _).length_le)

theorem units_le (l : List α) (k : α → Bool)
    {h : ℕ} (hh : 1 ≤ h) (ha : Aligned red blue l) (hd : l.Nodup)
    (hs : Word.Selected ((h+2).choose 2) k l) :
    units (h+2) k l ≤
      ∑ x ∈ l.toFinset, (gain red blue univ 2 h x + gain blue red univ 2 h x) := by
  induction l with
  | nil => simp [units]
  | cons x l ih =>
    have hx := (List.nodup_cons.mp hd).1
    have ht := selected_suffix hs (List.suffix_cons x l)
    rw [units, List.toFinset_cons, sum_insert (by simpa using hx)]
    refine Nat.add_le_add ?_ (ih (aligned_tail red blue ha) (List.nodup_cons.mp hd).2 ht)
    split
    · unfold unit
      split
      · rename_i he
        simp only [Bool.or_eq_true] at he
        rcases he with he|he
        · exact unitAt_le red blue x l k hh le_rfl (by decide) ha hd ht he
        · exact unitAt_le red blue x l k hh (by decide) le_rfl ha hd ht he
      · exact Nat.zero_le _
    · exact Nat.zero_le _

end Myers.Payment
