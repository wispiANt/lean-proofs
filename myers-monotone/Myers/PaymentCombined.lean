module

public import Myers.PaymentOrder
public import Myers.PaymentSum

@[expose] public section

/-! A directional estimate in mixed-sum notation.
The ambient order gives the values; ord is the scan order. -/
namespace Myers.Payment
open Finset
variable {α : Type*} [LinearOrder α] [Fintype α]
variable (red blue : α → α → Prop) [DecidableRel red] [DecidableRel blue]
  [IsTrans α red] [IsTrans α blue] [Std.Irrefl red] [Std.Irrefl blue]
variable (ord : ScanOrder α)
  (hr : ∀ x y, red x y ↔ @LT.lt α ord.order.toLT x y ∧ x < y)
  (hb : ∀ x y, blue x y ↔ @LT.lt α ord.order.toLT x y ∧ y < x)
include hr hb

omit [Std.Irrefl red] [Std.Irrefl blue] in
theorem counts_admissible (x : α) : Admissible (counts red blue x) := by
  obtain ⟨l,hd,ha,he⟩ := scan_exists red blue ord hr hb
  have hx : x ∈ l := by rw [← List.mem_toFinset, he]; exact mem_univ _
  obtain ⟨b,a,hb⟩ := List.append_of_mem hx
  subst l
  have ha' : Aligned red blue (x::a) := fun d y t ht => ha (b++d) y t (by simp [ht])
  have hp := profile_admissible x a
  rw [aligned_profile red blue ha' (List.nodup_append.mp hd).2.1] at hp
  exact hp

theorem combined (hL : Lines red blue 2) {h B : ℕ} (hcase : (h,B) ∈ Word.cases5)
    (hh : 1 ≤ h) (check : Word.search h B (Word.maxSize h) h (terminal h) = true)
    (c : α → ℕ) (hc : ∀ x, c x = 0 ∨ Covered (table h) (counts red blue x, c x)) :
    (∑ x, c x) + (∑ x, Hodd 2 (ch red 2 univ x + ch blue 2 univ x) 0 h) +
    (∑ x, Hodd 2 (ch red 2 univ x) (ch blue 3 univ x) h) +
    (∑ x, Hodd 2 (ch blue 2 univ x) (ch red 3 univ x) h) ≤ 16 * w 7 h := by
  obtain ⟨l,hd,ha,he⟩ := scan_exists red blue ord hr hb
  have h₁ := direction red blue hcase hh check l hd ha he c hc
  have h₂ := gains_le red blue ord hr hb hL h
  omega

theorem combined_zero (hL : Lines red blue 2) (h : ℕ) :
    (∑ x, Hodd 2 (ch red 2 univ x + ch blue 2 univ x) 0 h) +
    (∑ x, Hodd 2 (ch red 2 univ x) (ch blue 3 univ x) h) +
    (∑ x, Hodd 2 (ch blue 2 univ x) (ch red 3 univ x) h) ≤ 16 * w 7 h := by
  obtain ⟨l,hd,ha,he⟩ := scan_exists red blue ord hr hb
  have h₁ := Word.total_le Word.threshold l hd h (h+2)
  rw [scan_sum red blue h l hd ha, he, target_eq] at h₁
  have h₂ := gains_le red blue ord hr hb hL h
  omega

end Myers.Payment
