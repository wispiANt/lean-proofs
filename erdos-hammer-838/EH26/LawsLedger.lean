module

public import EH26.LawsNames
public import EH26.ParamWitness

/-! Build the extraction ledger. Every possible heavy split gets a
slot, before geometric pruning. The sparse bound applies to this
larger list as well. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core Erdos838.Extraction EH25.Geo Registers Registers.Process
open EH25.Opt (cap)
open Extract (Slot Ledger)
variable {X : Type} {k d K S C G : Nat} {ρ : Rat} {s : Source X k d} {w : s.Sample}
  (z : s.Cohort w) (i : s.Class w)

structure Setup (G S : Nat) (ρ : Rat) : Prop where
  clock : s.slots = List.range S
  many : 0 < S
  pos : 0 < ρ
  groups : 0 < G
  fit : G ≤ s.F.q
  balance : ∀ i j, j < s.F.q →
    (s.F.q:Rat)*freq (z.u.trees i) (z.band i) j = (z.u.trees i).length

variable {z}

theorem setup (l : Tape X k d K S) (b : s.Checks w K S C) (p : 0 < ρ)
    (clock : s.slots = List.range S) (many : 0 < S) (g : 0 < G) (fit : G ≤ s.F.q) :
    z.Setup G S ρ := ⟨clock,many,p,g,fit,z.balanced l p b⟩

namespace Setup
variable (h : z.Setup G S ρ)

def idx (n : Nat) (a : Nat) := if a < n then a else 0
include h in
theorem index (a : Nat) : idx S a < S := by unfold idx; have := h.many; split <;> omega

def cutoff := (Param.threshold (z.pos i) h.pos).choose

theorem threshold : Param.Threshold ρ (z.N i) (h.cutoff i) :=
  (Param.threshold (z.pos i) h.pos).choose_spec

def slot (a : Nat) :
    Slot (z.u.trees i) (z.rows i) (z.name i (idx S a)) (z.name i (idx S a+1)) (z.N i) where
  as := List.range (cap k)
  bs := List.range (cap k)
  first := List.nodup_range
  last := List.nodup_range
  many := z.pos i
  count t _ := z.count i t
  old t _ x hx := List.mem_range.mpr (z.small i _ t x hx)
  new t _ x hx := List.mem_range.mpr (z.small i _ t x hx)
  refine t _ := z.refines h.clock i _ (h.index _) t

def book : Ledger (z.u.T i) (Grid X) where
  trees := z.u.trees i
  nt := z.u.positive i
  supported := z.u.support i
  rows := z.rows i
  N := z.N i
  history a := z.name i (idx S a)
  branch a := z.name i (idx S a+1)
  slots t := Laws.active (z.rows i t) (fun a => z.name i a t) (h.cutoff i) S
  group t := Param.group s.F.q G (z.band i t)
  width := cap k
  sparse := z.active_bound h.clock i _
  cutoff := h.cutoff i
  positive := (h.threshold i).positive
  split := by
    intro t a ha
    obtain ⟨u,v⟩ := active_mem.mp ha
    simpa only [idx,if_pos u] using v
  slot := h.slot i
  clock := List.range S
  ne := List.ne_nil_of_length_pos (by rw [List.length_range]; exact h.many)
  cover := by
    intro a m
    refine ⟨idx S a,List.mem_range.mpr (h.index a),?_⟩
    have eq : idx S (idx S a) = idx S a := if_pos (h.index a)
    have u : (h.slot i a).units m = (h.slot i (idx S a)).units m := by
      funext t
      simp only [Slot.units,slot,eq]
    rw [Slot.forecast,Slot.forecast,u]
    exact Rat.le_refl
  groups := 2/(G:Rat)
  nn := div_nn (by decide) (Rat.natCast_pos.mpr h.groups)
  balance := Param.group_balance _ _ h.groups h.fit (fun t _ => z.inside i t) (h.balance i)

theorem letters (a : Nat) : ((h.book i).slot a).as.length + ((h.book i).slot a).bs.length ≤
    2*cap k := by simp [book,slot]; omega

theorem inlet (a : Nat) (ha : a ∈ s.slots) (t : z.u.T i) :
    Names (s.pre w a) ((h.book i).rows t) id ((h.book i).history a t) := by
  rw [h.clock,List.mem_range] at ha
  change Names _ _ _ (z.name i (idx S a) t)
  rw [idx,if_pos ha]
  exact z.inlet i a t

theorem outlet (a : Nat) (ha : a ∈ s.slots) (t : z.u.T i) :
    Names (s.pre w a ++ s.mid w a) ((h.book i).rows t) id ((h.book i).branch a t) := by
  rw [h.clock,List.mem_range] at ha
  change Names _ _ _ (z.name i (idx S a+1) t)
  rw [idx,if_pos ha]
  exact z.outlet h.clock i a ha t

end Setup
end EH26.Laws.Source.Cohort
