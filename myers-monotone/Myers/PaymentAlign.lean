module

public import Myers.PaymentProfile
public import Myers.Mixed

@[expose] public section

/-! Interpret the list profiles on a directed scan. Aligned says exactly
which earlier letters belong to each incoming quadrant. -/
namespace Myers.Payment
open Finset
variable {α : Type*} [LinearOrder α]
variable (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]

def Aligned (l : List α) : Prop :=
  ∀ c x a, l = c ++ x :: a → ∀ y, (red y x ↔ y ∈ a ∧ y < x) ∧
    (blue y x ↔ y ∈ a ∧ x < y)

omit [DecidableRel red] [DecidableRel blue] in
theorem aligned_tail {x : α} {l : List α} (ha : Aligned red blue (x::l)) :
    Aligned red blue l := fun c y a he => ha (x::c) y a (by simp [he])

variable [Fintype α]

theorem aligned_deg {x : α} {l : List α} (ha : Aligned red blue (x::l)) (hl : l.Nodup) :
    (left x l).length = deg red univ x ∧ (l.filter (above x)).length = deg blue univ x := by
  have he := ha [] x l rfl
  unfold left deg
  rw [← List.toFinset_card_of_nodup (hl.filter _), ← List.toFinset_card_of_nodup (hl.filter _)]
  constructor
  · congr 1
    ext z
    simp [below, (he z).1]
  · congr 1
    ext z
    simp [above, (he z).2]

section
variable (r : α → α → Bool) [IsTrans α red]

private theorem counts (l : List α) (hl : l.Nodup)
    (ha : ∀ c x a, l = c ++ x :: a → ∀ y, red y x ↔ y ∈ a ∧ r x y)
    (v : α) (hv : ∀ x ∈ l, red x v ↔ r v x) :
    edges r (l.filter (r v)) =
      (∑ i ∈ l.toFinset with red i v, ch red 1 univ i) ∧
    triangles r (l.filter (r v)) =
      (∑ i ∈ l.toFinset with red i v, ch red 2 univ i) := by
  induction l generalizing v with
  | nil => simp [edges, triangles]
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hl
    have htail := ih hl (fun c x a he => ha (y::c) x a (by simp [he]))
    have hi := htail v (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    have he := ha [] y l rfl
    have hne : y ∉ l.toFinset := by simpa using hy
    by_cases h : red y v
    · have hr : r v y = true := (hv _ (by simp)).mp h
      have hfil : (l.filter (r v)).filter (r y) = l.filter (r y) := by
        rw [List.filter_filter]
        refine List.filter_congr fun z hz => ?_
        by_cases hzy : r y z
        · have hzv := (hv z (List.mem_cons_of_mem _ hz)).mp
            (_root_.trans ((he z).mpr ⟨hz,hzy⟩) h)
          simp [hzy, hzv]
        · simp [hzy]
      have hj := htail y (fun x hx => by simp [he x, hx])
      have hset : {i ∈ l.toFinset | red i y} = {i ∈ (univ : Finset α) | red i y} := by
        ext z
        simp [he z]
      have hlen : (l.filter (r y)).length = ch red 1 univ y := by
        rw [ch_one, deg, ← List.toFinset_card_of_nodup (hl.filter _)]
        congr 1
        ext z
        simp [he z]
      have hed : edges r (l.filter (r y)) = ch red 2 univ y := by
        rw [hj.1, hset]; rfl
      rw [List.filter_cons_of_pos hr, edges, triangles, hfil, hi.1, hi.2, hlen, hed,
        List.toFinset_cons, filter_insert, ite_eq_left h]
      simp only [sum_insert (show y ∉ {i ∈ l.toFinset | red i v} by simp [hy])]
      constructor <;> exact Nat.add_comm _ _
    · have hr := (hv _ (by simp)).not.mp h
      rw [List.filter_cons_of_neg hr, List.toFinset_cons, filter_insert, ite_eq_right h]
      exact hi

theorem chains_eq (l : List α) (hl : l.Nodup)
    (ha : ∀ c x a, l = c ++ x :: a → ∀ y, red y x ↔ y ∈ a ∧ r x y)
    (v : α) (hv : ∀ x, red x v ↔ x ∈ l ∧ r v x) :
    edges r (l.filter (r v)) = ch red 2 univ v ∧
    triangles r (l.filter (r v)) = ch red 3 univ v := by
  have hi := counts red r l hl ha v (fun x hx => by simp [hv x, hx])
  have hset : {i ∈ l.toFinset | red i v} = {i ∈ (univ : Finset α) | red i v} := by
    ext z
    simp [hv z]
  rw [hset] at hi
  exact hi

end

variable [IsTrans α red] [IsTrans α blue]

theorem aligned_profile {x : α} {l : List α} (ha : Aligned red blue (x::l))
    (hl : (x::l).Nodup) :
    profile x l = ⟨ch red 2 univ x, ch blue 2 univ x, ch red 3 univ x, ch blue 3 univ x⟩ := by
  obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
  have ht := aligned_tail red blue ha
  have h₁ := chains_eq red below l hl
    (fun c y a e z => by simpa [below] using (ht c y a e z).1)
    x (fun z => by simpa [below] using (ha [] x l rfl z).1)
  have h₂ := chains_eq blue above l hl
    (fun c y a e z => by simpa [above] using (ht c y a e z).2)
    x (fun z => by simpa [above] using (ha [] x l rfl z).2)
  unfold profile left
  rw [right_eq hx, h₁.1, h₁.2, h₂.1, h₂.2]

end Myers.Payment
