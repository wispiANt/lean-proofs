module

public import EH26.LawsBatches

/-! The threshold estimate is propagated along the actual list of
retained slots. A slot already below its threshold need not contain
a nontrivial dense test. -/

@[expose] public section
namespace EH26.Laws
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers
variable {X : Type} {k d : Nat}

def paid (fees : Nat → Rat) : Nat → Rat
  | 0 => 1
  | n+1 => paid fees n * fees n

namespace Source
variable (s : Source X k d)

structure Schedule (D : Nat → X → Rat) where
  canonical : s.slots = List.range s.slots.length
  post : X → Nat → Rat
  fees : X → Nat → Rat
  rest : X → Rat
  g : X → Nat
  target : Nat → Rat
  threshold : Nat → Rat
  close : ∀ t ≤ s.slots.length, Box (threshold t) (target t) 2
  increasing : ∀ t < s.slots.length, threshold t ≤ threshold (t+1)
  start : ∀ x, Occurs s.L x → post x 0 = threshold 0
  valid : ∀ x, Occurs s.L x → ∀ t ≤ s.slots.length,
    0 < post x t ∧ post x t ≤ 1 ∧ threshold t ≤ post x t
  runs : ∀ x, Occurs s.L x → ∀ t < s.slots.length,
    Batches (fun i => D i x) (threshold (t+1)) (s.inst t)
      (post x t) (post x (t+1)) (fees x t)
  charged : ∀ x, Occurs s.L x → rest x ≤ paid (fees x) s.slots.length
  cost : ∀ x, Occurs s.L x → Box (rest x) (g x) 2

namespace Schedule
variable {s} {D : Nat → X → Rat} (a : s.Schedule D)

include a in
theorem mem (t : Nat) : t ∈ s.slots ↔ t < s.slots.length := by
  conv => lhs; rw [a.canonical]
  exact List.mem_range

theorem range {x : X} (hx : Occurs s.L x) {t : Nat} (ht : t ≤ s.slots.length) :
    0 < paid (a.fees x) t ∧ paid (a.fees x) t ≤ 1 := by
  induction t with
  | zero => exact ⟨show (0:Rat) < 1 by decide,Rat.le_refl⟩
  | succ t ih =>
    obtain ⟨p,u⟩ := ih (by omega)
    obtain ⟨_,r,v⟩ := (a.runs x hx t ht).balance
    exact ⟨Rat.mul_pos p r,by simpa using! mul_le u v (Rat.le_of_lt r) (by decide)⟩

theorem rest_le {x : X} (hx : Occurs s.L x) {t : Nat} (ht : t ≤ s.slots.length) :
    a.rest x ≤ paid (a.fees x) t := by
  apply Rat.le_trans (a.charged x hx)
  suffices ∀ n ≤ s.slots.length, t ≤ n → paid (a.fees x) n ≤ paid (a.fees x) t from
    this _ (Nat.le_refl _) ht
  intro n hn h
  induction n with
  | zero => have : t = 0 := by omega
            rw [this]; exact Rat.le_refl
  | succ n ih =>
    by_cases e : t = n+1
    · rw [e]; exact Rat.le_refl
    have p := (a.range hx (show n ≤ s.slots.length by omega)).1
    have u := (a.runs x hx n hn).balance.2.2
    exact Rat.le_trans (by simpa using! Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt p))
      (ih (by omega) (by omega))

theorem fee {x : X} (hx : Occurs s.L x) {t : Nat} (ht : t < s.slots.length) :
    a.rest x ≤ a.fees x t := by
  have u := (a.range hx (show t ≤ s.slots.length by omega)).2
  have p := (a.runs x hx t ht).balance.2.1
  exact Rat.le_trans (a.rest_le hx (t:=t+1) ht)
    (by simpa using! Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt p))

theorem over (w : s.Sample) (c : s.Calibrated D) {x : Path X} (hx : x ∈ w.xs)
    {t : Nat} (ht : t ≤ s.slots.length) :
    a.post x.1 t * s.bandPrice D (s.peak D x.1) x.1 * paid (a.fees x.1) t ≤ a.threshold t := by
  have h := (w.support _ hx).1
  obtain ⟨p,u⟩ := s.band_range w c hx (s.peak D x.1)
  induction t with
  | zero =>
    have := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt (a.valid _ h 0 (Nat.zero_le _)).1)
    rw [paid,Rat.mul_one]
    rw [← a.start _ h]
    simpa using this
  | succ t ih =>
    have l : t ≤ s.slots.length := by omega
    obtain ⟨r,v⟩ := a.range h l
    rw [paid]
    exact (a.runs _ h _ ht).over p
      (fun _ hi => s.peak_le w c hx (s.instant ((a.mem t).mpr ht) hi))
      r v (Rat.le_trans (ih l) (a.increasing t ht)) (a.valid _ h t l).1

end Schedule
end Source
end EH26.Laws
