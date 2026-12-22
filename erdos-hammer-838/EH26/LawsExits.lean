module

public import EH26.LawsThreshold

/-! The register overshoot and mean gain obligations reduce to
ordinary batch tests and a single expectation on the ordinary law. -/

@[expose] public section
namespace EH26.Laws.Source.Schedule
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
variable {X : Type} {k d : Nat} {s : Source X k d} (w : s.Sample)
  {D : Nat → X → Rat} (c : s.Calibrated D) (a : s.Schedule D)

include c in
theorem twice {x : Path X} (hx : x ∈ w.xs) {t : Nat} (ht : t ≤ s.slots.length) :
    a.post x.1 t * odds (s.fixedTests w (s.peak D x.1)) w.xs w.pos x *
      odds (s.fixedTests w (s.peak D x.1)) w.xs w.pos x * a.rest x.1 ≤ a.threshold t := by
  have h := (w.support _ hx).1
  rw [s.old_band w c (s.peak_spec D x.1).1 hx]
  obtain ⟨p,u⟩ := s.band_range w c hx (s.peak D x.1)
  obtain ⟨_,r,_⟩ := a.cost _ h
  have b := mul_le u (a.rest_le h ht) (Rat.le_of_lt r.lo) (by decide)
  rw [Rat.one_mul] at b
  rw [Rat.mul_assoc _ (s.bandPrice D (s.peak D x.1) x.1) (a.rest x.1)]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left b
    (Rat.le_of_lt (Rat.mul_pos (a.valid _ h _ ht).1 p))) (a.over w c hx ht)

noncomputable def peakBits (D : Nat → X → Rat) (z : Path X) : Nat :=
  if p : 0 < s.bandPrice D (s.peak D z.1) z.1 ∧ s.bandPrice D (s.peak D z.1) z.1 ≤ 1
  then (Box.bin p.1 p.2).choose else 0

variable (length : s.Class w → Nat → Rat)
    (measured : ∀ i, ∀ t ∈ s.slots, a.target t - a.target (t+1) = d*length i t)

noncomputable def exits (c : s.Calibrated D)
    (measured : ∀ i, ∀ t ∈ s.slots, a.target t - a.target (t+1) = d*length i t) :
    Exits (s.ledger w) s.F.q (EH25.Opt.cap k) d length where
  tests := s.fixedTests w
  few := s.fixed_few w
  j x := s.peak D x.1
  mem x _ := (s.peak_spec D x.1).1
  c := peakBits (s:=s) D
  peak := by
    intro z hz
    change Box (odds _ w.xs w.pos z) _ _
    rw [s.old_band w c (s.peak_spec D z.1).1 hz,peakBits,dif_pos (s.band_range w c hz _)]
    have p := s.band_range w c hz (s.peak D z.1)
    exact (Box.bin p.1 p.2).choose_spec
  rest z := a.rest z.1
  g z := a.g z.1
  cost z hz := a.cost _ (w.support z hz).1
  target _ := a.target
  measured := measured
  post z := a.post z.1
  exit := by
    intro z hz t ht u hu
    have l := (a.mem _).mp ht
    have v : u ≤ s.slots.length := by omega
    obtain ⟨p,r,b⟩ := a.valid _ (w.support _ hz).1 u v
    exact ⟨p,r,_,a.close u v,b,a.twice w c hz v⟩
  balance := by
    intro z hz t ht
    have h := (w.support z hz).1
    have l := (a.mem t).mp ht
    obtain ⟨e,_,b⟩ := (a.runs _ h t l).balance
    exact ⟨_,a.fee h l,b,by rw [s.old_product w c ht hz]; exact e⟩

theorem costs {b : Rat} (budget : s.L.mean (fun x => (a.g x:Rat)) ≤ b) :
    total (s.ledger w).xs (fun z => ((a.exits w length c measured).g z:Rat)) ≤
      ((s.ledger w).xs.length:Rat)*b := by
  rw [← w.marginal] at budget
  have h := Rat.mul_le_mul_of_nonneg_left budget (Rat.natCast_nonneg (a:=w.xs.length))
  rw [empirical_mean,← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr w.pos)),Rat.one_mul] at h
  exact h

end EH26.Laws.Source.Schedule
