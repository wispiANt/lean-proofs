module

public import Myers.PaymentCheck
public import Myers.WordThreshold

@[expose] public section

/-! Reduction of an entire direction to the profile caps, terminal check,
and the unit contribution from mixed slacks. -/
namespace Myers.Payment
variable {α : Type*} [LinearOrder α]
open Word (Selected stats credit target)

def Local (opts : Table) (c : α → ℕ) (l : List α) :=
  ∀ b x a, l = b ++ x :: a → c x = 0 ∨ Covered opts (profile x a, c x)

/-- Input is reversed; output is in chronological order. -/
def entries (c : α → ℕ) : List α → Table
  | [] => []
  | x :: a =>
    if c x = 0 then entries c a else entries c a ++ [(profile x a, c x)]

theorem entries_sum (c : α → ℕ) (l : List α) :
    ((entries c l).map Prod.snd).sum = (l.map c).sum := by
  induction l with
  | nil => rfl
  | cons x a ih =>
    by_cases hx : c x = 0 <;> simp [entries, hx, ih, Nat.add_comm]

theorem entries_mem (c : α → ℕ) (l : List α) (e : Entry) (he : e ∈ entries c l) :
    ∃ b x a, l = b ++ x :: a ∧ c x ≠ 0 ∧ e = (profile x a,c x) := by
  induction l with
  | nil => simp [entries] at he
  | cons x a ih =>
    have ht : e ∈ entries c a ∨ (c x ≠ 0 ∧ e = (profile x a,c x)) := by
      by_cases hx : c x = 0 <;> simpa [entries, hx] using he
    rcases ht with hm | ⟨hn,hm⟩
    · obtain ⟨b,y,d,hb,hc,he⟩ := ih hm
      exact ⟨x::b,y,d,by simp [hb],hc,he⟩
    · exact ⟨[],x,a,rfl,hn,hm⟩

theorem direction_budget {h B : ℕ} (hcase : (h,B) ∈ Word.cases5)
    (c : α → ℕ) (l : List α) (hl : l.Nodup) (hc : Local (table h) c l) :
    (l.map c).sum ≤ B := by
  rw [← entries_sum]
  refine charge_budget hcase _ ?_ ?_
  · intro e he
    obtain ⟨b,x,a,hb,hx,rfl⟩ := entries_mem _ _ _ he
    exact (hc b x a hb).resolve_left hx
  · clear hc
    induction l with
    | nil => simp [entries]
    | cons x a ih =>
      obtain ⟨hx,ha⟩ := List.nodup_cons.mp hl
      rw [entries]
      split
      · exact ih ha
      rw [List.pairwise_append]
      refine ⟨ih ha, by simp, ?_⟩
      intro e he d hd
      obtain ⟨b,y,l,hb,_,rfl⟩ := entries_mem _ _ _ he
      rw [List.mem_singleton.mp hd]
      subst a
      simp only [List.mem_append, List.mem_cons, not_or] at hx
      have hy := (List.nodup_cons.mp (List.nodup_append.mp ha).2.1).1
      exact after_pair y x l b (Ne.symm hx.2.1) hy hx.2.2

/-- Total units requested from the two mixed slacks. -/
def units (T : ℕ) (k : α → Bool) : List α → ℕ
  | [] => 0
  | x :: a => (if k x then unit T x (a.filter k) (profile x a) else 0) + units T k a

theorem pay_aux (h : ℕ) (c : α → ℕ) (k : α → Bool) (l : List α)
    (hl : l.Nodup) (hc : Local (table h) c l) (hk : Selected ((h+2).choose 2) k l)
    (he : ∀ a : List α, a.IsSuffix (l.filter k) → ∀ x : α, (h+2).choose 2 < (profile x a).m →
      ∀ p, Compatible (profile x a) p → ∀ z, Covered (table h) (p,z) → False) :
    (l.map c).sum + (stats (credit h (h+2)) l).2 ≤
      scores h (table h) (l.filter k) + units (h+2) k l := by
  induction l with
  | nil => simp [stats, scores, units]
  | cons x a ih =>
    obtain ⟨hx,ha⟩ := List.nodup_cons.mp hl
    have hs : (a.filter k).IsSuffix ((x::a).filter k) := by
      cases h' : k x <;> simp [h']
    have hi := ih ha (fun b y d hd => hc (x::b) y d (by simp [hd]))
      (fun b y d hd => hk (x::b) y d (by simp [hd])) (fun b hb => he b (hb.trans hs))
    have hcov := hc [] x a rfl
    have hcomp := compatible_mono x (List.filter_sublist (p := k) (l := a))
    simp only [List.map_cons, List.sum_cons, stats, units]
    cases hxk : k x with
    | true =>
      have hn := net_bound _ (Word.credit_anti h (h+2)) (unit (h+2) x (a.filter k))
        _ _ hcomp (c x) _ hcov
      rw [profile_m hx] at hn
      simp only [List.filter_cons_of_pos hxk, ↓reduceIte, scores]
      omega
    | false =>
      have ht : (h+2).choose 2 < Word.triples x (a.filter k) := by
        have hh := hk [] x a rfl
        simp [hxk] at hh
        exact hh
      have hz := Word.credit_zero h (h+2) _ (ht.le.trans (Word.triples_mono x List.filter_sublist))
      have hna : x ∉ a.filter k := fun hm => hx (List.mem_filter.mp hm).1
      have he' := he _ hs x (by rwa [profile_m hna]) _ hcomp (c x)
      have hc' := hcov.resolve_right he'
      simp [hxk, hz, hc', hi]


/-- One direction's charges are covered by the first slack
and the units. Input w is in chronological order. -/
theorem pay_direction {h B : ℕ} (hcase : (h,B) ∈ Word.cases5)
    (check : Word.search h B (Word.maxSize h) h (terminal h) = true)
    (c : α → ℕ) (w : List α) (hw : w.Nodup) (hc : Local (table h) c w.reverse)
    (k : α → Bool) (hk : Selected ((h+2).choose 2) k w.reverse) :
    (w.map c).sum + (stats (credit h (h+2)) w.reverse).2 ≤
      target h (h+2) + units (h+2) k w.reverse := by
  have hd := List.nodup_reverse.mpr hw
  have ht := Word.total_le Word.threshold _ hd h (h+2)
  rcases lt_or_ge (target h (h+2) - (stats (credit h (h+2)) w.reverse).2) B with hs | hs
  · have hterm := Word.coverage h B hcase _ check w hw hs k hk
    obtain ⟨hm,he⟩ := terminal_sound h _ hterm
    rw [← List.filter_reverse] at hm
    simp only [← List.filter_reverse] at he
    have hb := pay_aux h c k w.reverse hd hc hk he
    rw [List.map_reverse, List.sum_reverse] at hb
    omega
  · have hb := direction_budget hcase c _ hd hc
    rw [List.map_reverse, List.sum_reverse] at hb
    omega

end Myers.Payment
