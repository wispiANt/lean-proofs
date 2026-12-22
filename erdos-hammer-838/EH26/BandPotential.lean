module

public import EH26.BandCodes

/-! Maximum monochromatic sizes on the current support. The
potential decreases after a bin observation whenever an exterior
point can extend every monochromatic subset in the chosen cell. -/

@[expose] public section
namespace EH26.Band.Frame
open Erdos838.Geometry
open Erdos838.Core (total)
open EH25.Opt (cap)

variable {k d : Nat} (F : Frame k d) {xs ys : List Point} {i : Nat}

def Limit (xs : List Point) (i b : Nat) :=
  ∀ us : List Point, us.Sublist xs → InBand F.edge i us → us.length ≤ b

open Classical in
noncomputable def maximum (xs : List Point) (i : Nat) :=
  if h : ∃ n, F.Limit xs i n ∧ ∀ m, F.Limit xs i m → n ≤ m then h.choose else 0

theorem limit (xs : List Point) (i : Nat) : F.Limit xs i (F.maximum xs i) ∧
    ∀ b, F.Limit xs i b → F.maximum xs i ≤ b := by
  have h := Geo.least (P:=F.Limit xs i) ⟨xs.length,fun _ s _ => s.length_le⟩
  rw [maximum,dif_pos h]
  exact h.choose_spec

theorem attained (xs : List Point) (i : Nat) :
    ∃ us, us.Sublist xs ∧ InBand F.edge i us ∧ us.length = F.maximum xs i := by
  by_cases e : F.maximum xs i = 0
  · exact ⟨[],List.nil_sublist _,by simp [InBand],e.symm⟩
  apply Classical.byContradiction
  intro no
  have l : F.Limit xs i (F.maximum xs i - 1) := by
    intro us sub same
    have u := (F.limit xs i).1 us sub same
    have ne : us.length ≠ F.maximum xs i := fun b => no ⟨us,sub,same,b⟩
    omega
  have := (F.limit xs i).2 _ l
  omega

theorem bounded_max (s : xs.Sublist F.pts) (hi : i < F.q) : F.maximum xs i ≤ cap k :=
  (F.limit xs i).2 _ (fun _ h same => F.bounded (h.trans s) hi same)

theorem restricting (sub : ys.Sublist xs) (i : Nat) : F.maximum ys i ≤ F.maximum xs i :=
  (F.limit ys i).2 _ (fun _ h => (F.limit xs i).1 _ (h.trans sub))

theorem extend (s : xs.Sublist F.pts) (sub : ys.Sublist xs) {z : Point} (hz : z ∈ xs)
    (ext : ∀ y ∈ ys, y ≠ z ∧ F.edge y z = i) : F.maximum ys i < F.maximum xs i := by
  classical
  obtain ⟨us,su,h,e⟩ := F.attained ys i
  let vs := xs.filter fun x => decide (x = z ∨ x ∈ us)
  have same : InBand F.edge i vs := by
    intro a ha b hb lt
    simp only [vs,List.mem_filter,decide_eq_true_eq] at ha hb
    rcases ha.2 with rfl|ha' <;> rcases hb.2 with rfl|hb'
    · grind
    · rw [F.symm]; exact (ext b (su.subset hb')).2
    · exact (ext a (su.subset ha')).2
    · exact h a ha' b hb' lt
  have up := (F.limit xs i).1 vs List.filter_sublist same
  have nd : (z::us).Nodup := List.nodup_cons.mpr
    ⟨fun hz => (ext z (su.subset hz)).1 rfl,(F.valid.sub ((su.trans sub).trans s)).order.nd⟩
  have low : (z::us) ⊆ vs := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact List.mem_filter.mpr ⟨hz,decide_eq_true (.inl rfl)⟩
    · exact List.mem_filter.mpr ⟨sub.subset (su.subset hy),decide_eq_true (.inr hy)⟩
  have b := Geo.cover nd low
  rw [List.length_cons,e] at b
  exact Nat.le_trans b up

noncomputable def potential (xs : List Point) : Rat :=
  Erdos838.Core.total (List.range F.q) (fun i => (F.maximum xs i:Rat))

theorem potential_le (s : xs.Sublist F.pts) :
    F.potential xs ≤ (F.q:Rat)*cap k := by
  have e := Erdos838.Core.total_le (List.range F.q) (fun i => (F.maximum xs i:Rat))
    (fun _ => (cap k:Rat)) (fun _ hi => Rat.natCast_le_natCast.mpr (F.bounded_max s (List.mem_range.mp hi)))
  rwa [Erdos838.Core.total_const,List.length_range] at e

end EH26.Band.Frame
