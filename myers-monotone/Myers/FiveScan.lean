module

public import Myers.FiveBalance
public import Myers.PaymentLocalTwo
public import Myers.PaymentOne

@[expose] public section

namespace Myers.Payment
open Finset

def Searched (h : ℕ) : Prop :=
  table h = [] ∨ ∃ B, (h,B) ∈ Word.cases5 ∧
    Word.search h B (Word.maxSize h) h (terminal h) = true

theorem searched_of_cases (h : ℕ) (hh : 1 ≤ h ∧ h ≤ 12)
    (checks : ∀ B, (h,B) ∈ Word.cases5 → h ≠ 1 →
      Word.search h B (Word.maxSize h) h (terminal h) = true) : Searched h := by
  by_cases he : h = 1
  · subst h; exact .inr ⟨1, by decide, check_one⟩
  by_cases hb : ∃ B, (h,B) ∈ Word.cases5
  · obtain ⟨B,hB⟩ := hb
    exact .inr ⟨B,hB,checks B hB he⟩
  left
  obtain ⟨h1,h2⟩ := hh
  interval_cases h <;> first
    | rfl
    | exact False.elim (hb ⟨1, by decide⟩)
    | exact False.elim (hb ⟨2, by decide⟩)
    | exact False.elim (hb ⟨8, by decide⟩)
    | exact False.elim (hb ⟨14, by decide⟩)
    | exact False.elim (hb ⟨3, by decide⟩)
    | exact False.elim (hb ⟨11, by decide⟩)

def LocalBound (h : ℕ) : Prop :=
  ∀ v u, Admissible v → Admissible u →
    due h v u = 0 ∨ Covered (table h) (v,due h v u)

theorem local_of_cert {h : ℕ} (hh : h ≤ 12) (hc : Certificate h) : LocalBound h := by
  have hM : R 2 h ≤ 91 := (R_mono 2 hh).trans (by decide)
  exact fun v u hv hu => cert_sound hM hc v u hv hu

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem cert_one : Certificate 1 := by
  unfold Certificate Limits estimate clipped charge defect raw
  decide +kernel

def Scan {n : ℕ} (r b : Fin n → Fin n → Prop) : Prop :=
  ∃ X Y : Equiv.Perm (Fin n), (∀ x y, r x y ↔ X x < X y ∧ Y x < Y y) ∧
    (∀ x y, b x y ↔ X x < X y ∧ Y y < Y x)

theorem Scan.rotate {n : ℕ} {r b : Fin n → Fin n → Prop}
    (h : Scan r b) : Scan b (fl r) := by
  obtain ⟨X,Y,hr,hb⟩ := h
  refine ⟨Y.trans Fin.revPerm, X, ?_, ?_⟩
  · intro x y; simp [hb,Fin.rev_lt_rev,and_comm]
  · intro x y; simp [fl,hr,Fin.rev_lt_rev,and_comm]

end Myers.Payment
