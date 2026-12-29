module

public import Myers.FiveScan
public import Myers.PaymentCombined

@[expose] public section

namespace Myers.Payment
open Finset
variable {n : ℕ}
private abbrev scanOrder (X : Equiv.Perm (Fin n)) : LinearOrder (Fin n) :=
  LinearOrder.lift' X X.injective

section
variable (r b : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel b]
    [IsTrans (Fin n) r] [IsTrans (Fin n) b] [Std.Irrefl r] [Std.Irrefl b]

omit [Std.Irrefl r] [Std.Irrefl b] in
theorem scan_admissible (hs : Scan r b) (v : Fin n) : Admissible (pairCounts r b v) := by
  obtain ⟨X,Y,hr,hb⟩ := hs
  let ord : ScanOrder (Fin n) := ⟨scanOrder X⟩
  let valOrd : LinearOrder (Fin n) := scanOrder Y
  exact @counts_admissible (Fin n) valOrd _ r b _ _ _ _ ord hr hb v

theorem scan_paid {h : ℕ} (hh : 1 ≤ h) (hs : Scan r b) (h2 : Lines r b 2) (h3 : Lines r b 3)
    (loc : LocalBound h) (search : Searched h)
    (opp : ∀ v, Admissible (pairCounts (fl r) (fl b) v)) : Paid h r b := by
  let c := fun v => due h (pairCounts r b v) (pairCounts (fl r) (fl b) v)
  have hc (v) : c v = 0 ∨ Covered (table h) (pairCounts r b v,c v) :=
    loc _ _ (scan_admissible r b hs v) (opp v)
  have hg := last_term h r b h3
  obtain ⟨X,Y,hr,hb⟩ := hs
  let ord : ScanOrder (Fin n) := ⟨scanOrder X⟩
  let valOrd : LinearOrder (Fin n) := scanOrder Y
  have e : (∑ v, c v) + (∑ v, Hodd 2 (ch r 2 univ v + ch b 2 univ v) 0 h) +
      (∑ v, Hodd 2 (ch r 2 univ v) (ch b 3 univ v) h) +
      (∑ v, Hodd 2 (ch b 2 univ v) (ch r 3 univ v) h) ≤ 16*w 7 h := by
    rcases search with he|⟨B,hB,hcheck⟩
    · have hz (v) : c v = 0 := (hc v).resolve_right (by simp [Covered,he])
      simpa only [hz,sum_const_zero,zero_add] using @combined_zero (Fin n) valOrd _ r b _ _ _ _ _ _ ord hr hb h2 h
    · exact @combined (Fin n) valOrd _ r b _ _ _ _ _ _ ord hr hb h2 h B hB hh hcheck c hc
  change (∑ v, (c v + costAt h (pairCounts r b v))) ≤ _
  simp only [costAt,pairCounts,sum_add_distrib]
  omega
end

theorem exception {h : ℕ} (hh : 1 ≤ h) (loc : LocalBound h)
    (search : Searched h) (three : Lower 3) : AtLine 5 h := by
  intro n π _
  have ha : Scan (Red π) (Blue π) := ⟨1,π,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  have hb := ha.rotate
  have hc := hb.rotate
  have hd := hc.rotate
  have l2 := lower_two.lines (by decide) π
  have l3 := three.lines (by decide) π
  obtain ⟨c2,d2,b2⟩ := l2.dirs
  obtain ⟨c3,d3,b3⟩ := l3.dirs
  have swap (k) (h : Lines (Red π) (fl (Blue π)) k) :
      Lines (fl (Blue π)) (Red π) k := by
    intro W r
    rw [add_comm (tot _ _ _) (tot _ _ _)]
    exact h W r
  apply balance h π
  · exact scan_paid _ _ hh ha l2 l3 loc search (scan_admissible _ _ hc)
  · exact scan_paid _ _ hh hb b2 b3 loc search (scan_admissible _ _ hd)
  · exact scan_paid _ _ hh hc c2 c3 loc search (scan_admissible _ _ ha)
  · exact scan_paid _ _ hh hd (swap _ d2) (swap _ d3) loc search (scan_admissible _ _ hb)

end Myers.Payment
