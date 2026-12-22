module

public import EH26.PruningPaths

/-! One test at the last row of each ordinary instant also protects
earlier rows in that instant, because ordinary histories agree and
the visible cells only increase. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open EH26.Dense (charge Album.paths Frequent history restricted visible indices)
open Observe (beginAt)
open EH25.Opt (cap)
open Cells.Grid (largest)
open scoped Classical
variable {k d C m K i : Nat} (S : Band.Source k d) (g : Slack.Provider S.F C)
  (v : Nat → Rat) (l : Tape Observe.Trace k d K m)

abbrev tagged := source S g v m (labels S g v l)

def lastRow (q u : Nat) := (u+1)*q-1

def thin (x : Grid Observe.Trace) :=
  decide (∃ u < 2*beginAt d m, ¬Frequent (tagged S g v l) (lastRow S.F.q u) x)

theorem last_ok {u} (hu : u < 2*beginAt d m) :
    lastRow S.F.q u ∈ (tagged S g v l).times := by
  change _ ∈ ((List.range m).map (inst S.F)).flatten
  rw [all_times]
  apply List.mem_range.mpr
  have h : (u+1)*S.F.q ≤ 2*beginAt d m*S.F.q := Nat.mul_le_mul_right S.F.q hu
  have p : 0 < (u+1)*S.F.q := Nat.mul_pos (Nat.succ_pos u) S.F.many
  unfold lastRow
  omega

theorem thin_bound (w : (tagged S g v l).Sample) :
    charge (EH26.Dense.Album.paths w) (thin S g v l) ≤
      ((2*beginAt d m:Nat):Rat)*Noise.Run.rate d (2*beginAt d m) (largest (cap k) d) := by
  let s := tagged S g v l
  let f (u) (x : Grid Observe.Trace) := decide (¬Frequent s (lastRow S.F.q u) x)
  let R := Noise.Prepared.run (clock S g v) (Noise.Prepared.valid S g v)
    (Observe.start S.F) _ (calendar S.F m) (labels S g v l) w
  have a (u) (hu : u ∈ List.range (2*beginAt d m)) :
      charge (EH26.Dense.Album.paths w) (f u) ≤ Noise.Run.rate d R.n (largest (cap k) d) :=
    R.frequency (Observe.hd S) (l.full (Observe.hd S))
      (last_ok S g v l (List.mem_range.mp hu))
  have h := union_mean (EH26.Dense.Album.paths w) _ f (thin S g v l)
    (by
      intro x _ e
      obtain ⟨u,hu,fail⟩ := of_decide_eq_true e
      exact ⟨u,List.mem_range.mpr hu,decide_eq_true fail⟩)
    (fun _ => Noise.Run.rate d R.n (largest (cap k) d)) a
  rw [total_const,List.length_range] at h
  exact h

private theorem earlier_rows {X : Type} (s : Laws.Source X k d) {i j : Nat} (hi : i ∈ s.times)
    (le : i ≤ j) (b : Nat) : indices s i b ⊆ indices s j b := by
  have mem (r : Nat) (hr : r ∈ s.times) (t : Nat) :
      t ∈ indices s r b ↔ t ∈ s.times ∧ t ≤ r ∧ s.band t = b := by
    simp only [indices,List.mem_append,Source.prev_mem,one,decide_eq_true_eq]
    split <;> simp only [List.mem_singleton,List.not_mem_nil] <;> grind
  by_cases h : j ∈ s.times
  · intro t ht
    obtain ⟨a,w,e⟩ := (mem i hi t).mp ht
    exact (mem j h t).mpr ⟨a,Nat.le_trans w le,e⟩
  intro t ht
  obtain ⟨a,w,e⟩ := (mem i hi t).mp ht
  have ne : t ≠ j := fun q => h (q ▸ a)
  exact List.mem_append_left _ (s.prev_mem.mpr ⟨a,by omega,decide_eq_true e⟩)

theorem frequent_row (hi : i ∈ (tagged S g v l).times) {x : Grid Observe.Trace}
    (ok : thin S g v l x = false) : Frequent (tagged S g v l) i x := by
  let s := tagged S g v l
  let u := i/S.F.q
  let j := lastRow S.F.q u
  have hu : u < 2*beginAt d m := (calendar S.F m).bound i hi
  have f : Frequent s j x := Classical.byContradiction fun e =>
    (of_decide_eq_false ok) ⟨u,hu,e⟩
  have p := S.F.many
  have h : j/S.F.q = u ∧ i ≤ j := by
    have a : i < (u+1)*S.F.q := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
    have c : (u+1)*S.F.q = u*S.F.q + S.F.q := Nat.succ_mul u _
    unfold j lastRow
    refine ⟨Nat.le_antisymm (Nat.le_of_lt_succ ?_) ?_,by omega⟩
    · rw [Nat.div_lt_iff_lt_mul p,Nat.succ_eq_add_one]; omega
    rw [Nat.le_div_iff_mul_le p]; omega
  have eq : s.hist j = s.hist i := by
    change (M S g v).history (initial S.F) _ j = (M S g v).history (initial S.F) _ i
    rw [Observe.Machine.history,Observe.Machine.history,h.1]
  unfold Frequent history at f ⊢
  rw [eq] at f
  apply Rat.le_trans f
  apply Rat.mul_le_mul_of_nonneg_right _ Rat.natCast_nonneg
  apply mono
  intro y _
  have e : visible s j x.2 y = visible s j x.2 x.1.1 →
      visible s i x.2 y = visible s i x.2 x.1.1 := by
    simp only [visible,eq,Prod.mk.injEq,List.map_inj_left]
    have r : index S j = index S i := by
      rw [index,index,Nat.mul_comm (len d),← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul,h.1]
    have a : s.reg j = s.reg i := congrArg (fun t => l.word (t+1)) r
    rintro ⟨b,c,d⟩
    rw [a] at c
    exact ⟨b,c,fun t ht => d t (earlier_rows s hi h.2 _ ht)⟩
  change (if visible s j _ _ = visible s j _ _ then (1:Rat) else 0) ≤
    (if visible s i _ _ = visible s i _ _ then (1:Rat) else 0)
  split <;> split <;> grind

end EH26.Slack.Slots
