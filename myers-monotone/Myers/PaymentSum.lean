module

public import Myers.PaymentUnits
public import Myers.PaymentCredit
public import Myers.PaymentCertificate

@[expose] public section

/-! Final statement for one direction, expressed entirely using the
mixed chain sums. -/
namespace Myers.Payment
open Finset
variable {α : Type*} [LinearOrder α] [Fintype α]
variable (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
  [IsTrans α red] [IsTrans α blue]

theorem scan_sum (h : ℕ) (l : List α) (hd : l.Nodup) (ha : Aligned red blue l) :
    (Word.stats (Word.credit h (h+2)) l).2 =
      ∑ x ∈ l.toFinset, Hodd 2 (ch red 2 univ x + ch blue 2 univ x) 0 h := by
  induction l with
  | nil => simp [Word.stats]
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    rw [Word.stats, List.toFinset_cons, sum_insert (by simpa using hx)]
    dsimp only
    rw [ih ht (aligned_tail red blue ha), credit_eq, ← profile_m hx,
        aligned_profile red blue ha hd, add_comm]
    rfl

def counts (x : α) : Profile :=
  ⟨ch red 2 univ x, ch blue 2 univ x, ch red 3 univ x, ch blue 3 univ x⟩

variable [Std.Irrefl red] [Std.Irrefl blue]

theorem direction {h B : ℕ} (hcase : (h,B) ∈ Word.cases5) (hh : 1 ≤ h)
    (check : Word.search h B (Word.maxSize h) h (terminal h) = true)
    (l : List α) (hd : l.Nodup) (ha : Aligned red blue l) (he : l.toFinset = univ)
    (c : α → ℕ)
    (hc : ∀ x, c x = 0 ∨ Covered (table h) (counts red blue x, c x)) :
    (∑ x, c x) + (∑ x, Hodd 2 (ch red 2 univ x + ch blue 2 univ x) 0 h) ≤
      4 * w 7 h + ∑ x, (gain red blue univ 2 h x + gain blue red univ 2 h x) := by
  have hl : Local (table h) c l := by
    intro b x a hsplit
    have hd' : (x::a).Nodup := (List.nodup_append.mp (hsplit ▸ hd)).2.1
    have ha' : Aligned red blue (x::a) :=
      fun d y t ht => ha (b++d) y t (by simp [hsplit,ht])
    rw [aligned_profile red blue ha' hd']
    exact hc x
  obtain ⟨k,hk⟩ := Word.exists_selected ((h+2).choose 2) l hd
  have hu := units_le red blue l k hh ha hd hk
  rw [he] at hu
  have hp := pay_direction hcase check c l.reverse (List.nodup_reverse.mpr hd)
    (by simpa using hl) k (by simpa using hk)
  have hm : (l.map c).sum = ∑ x ∈ l.toFinset, c x := by
    clear ha he hc hl hk hu hp
    induction l with
    | nil => simp
    | cons x l ih =>
      obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, sum_insert (by simpa using hx), ih hd]
  rw [List.map_reverse, List.sum_reverse, List.reverse_reverse, hm, scan_sum red blue h l hd ha,
    he, target_eq] at hp
  exact hp.trans (Nat.add_le_add_left hu _)

end Myers.Payment
