module

public import EH26.SlackProtect

/-! Stop before padding. At this prefix all ordinary conditional
estimates can be used without revealing the marker. -/

@[expose] public section
noncomputable section
namespace EH26.Dense.Early
open Erdos838.Core Erdos838.Extraction Registers Registers.Process Laws Laws.Source EH25.Geo
open Geo.Words.Game.Marker
open scoped Classical
variable {X P : Type} {k d N a i : Nat} {s : Laws.Source X k d}

def End (s : Laws.Source X k d) (i : Nat) := ∃ js, s.times = List.range i ++ i::js
def pre (s : Laws.Source X k d) (w : s.Sample) (i : Nat) :=
  (s.fresh w).pre (List.range (i+1))

variable (s) (w : s.Sample)
theorem last_key {i : Nat} (endAt : End s i) {x y : Grid X}
    (hx : x ∈ (s.mixed w).ys) (hy : y ∈ (s.mixed w).ys) :
    Process.agrees (pre s w i) x y = true ↔ y.2 = x.2 ∧
      visible s i x.2 y.1.1 = visible s i x.2 x.1.1 ∧
      (indices s i x.2).map y.1.2 = (indices s i x.2).map x.1.2 := by
  obtain ⟨js,e⟩ := endAt
  have h := (s.fresh w).inlet (is:=List.range i) (js:=js) (i:=i) e hx hy
  have f : pre s w i = ((s.fresh w).pre (List.range i) ++ (s.fresh w).ask i) ++
      (s.fresh w).split i := by
    rw [pre,List.range_succ,Script.pre_append]
    simp [Script.run,Script.step]
  rw [f,agree_append,h,Script.split,reads (s.fresh w).xs true ((s.fresh w).cell i) hx hy]
  change (s.name w (s.mixed w) true i y = s.name w (s.mixed w) true i x ∧
    s.answer i y.2 y.1 = s.answer i x.2 x.1) ↔ _
  rw [s.names w _ _ _ hy hx]
  have h₁ : y.1 ∈ w.xs := ((s.mixed w).valid _ hy).1
  have h₂ : x.1 ∈ w.xs := ((s.mixed w).valid _ hx).1
  change ((y.2 = x.2 ∧ s.record w true i x.2 y.1 = s.record w true i x.2 x.1) ∧ _) ↔ _
  rw [s.record_eq w _ _ _ h₁ h₂]
  by_cases b : s.band i = x.2 <;>
    simp only [visible,indices,List.map_inj_left,List.mem_append,List.mem_singleton,
      List.not_mem_nil,Prod.mk.injEq,Seen,reveal,answer,b,if_true,if_false] <;> grind

variable {s} {w : s.Sample} (e : End s i) {x : Grid X} (hx : x ∈ (s.mixed w).ys)
include e hx in
theorem count (f : X → Rat) :
    total (pool (pre s w i) (s.mixed w).ys x) (fun y => f y.1.1) =
      (w.xs.length:Rat)*factor s i x.2 x.1 * restricted s i x.2 x.1.1 f := by
  let js := indices s i x.2
  let v := visible s i x.2
  let g (y : X) := if v y = v x.1.1 then f y else 0
  let u (y : Laws.Path X) := g y.1 * Laws.agrees js y.2 x.1.2
  have h : total (pool (pre s w i) (s.mixed w).ys x) (fun y => f y.1.1) =
      total w.xs u := by
    rw [← (s.mixed w).count x hx]
    rw [pool,conditional_total]
    apply total_eq
    intro y hy
    change _ = if y.2 = x.2 then u y.1 else 0
    simp only [last_key s w e hx hy,u,g,Laws.agrees,v,js]
    split <;> split <;> grind
  have hi : i ∈ s.times := by obtain ⟨_,q⟩ := e; simp [q]
  have k : (empirical w.xs w.pos).mean u = factor s i x.2 x.1 * restricted s i x.2 x.1.1 f := by
    rw [w.mean,restricted,← Law.scale]
    apply congr_mean
    intro y hy
    change (draws (s.m y) s.times).mean (fun t => g y * Laws.agrees js t x.1.2) =
      _ * g y
    rw [Law.scale,draws_mean _ _ s.nd (indices_sub s hi x.2),Rat.mul_comm]
    by_cases a : v y = v x.1.1
    · congr 1
      exact prod_eq _ _ _ fun j hj => by
        rw [visible_kernel s hi (w.support _ ((s.mixed w).valid x hx).1).1 hy a hj]
        rfl
    · rw [show g y = 0 from if_neg a,Rat.mul_zero,Rat.mul_zero]
  rw [h,Rat.mul_assoc,← k,empirical_mean,← Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr w.pos)),Rat.one_mul]

include e hx in
theorem conditional (f : X → Rat) :
    restricted s i x.2 x.1.1 (fun _ => 1) *
      (empirical (pool (pre s w i) (s.mixed w).ys x) (pool_pos _ hx)).mean
        (fun y => f y.1.1) = restricted s i x.2 x.1.1 f := by
  apply mul_cancel_p _ (Rat.natCast_pos.mpr (pool_pos (pre s w i) hx))
  have h := count e hx (fun _ => 1)
  rw [total_const,Rat.mul_one] at h
  rw [empirical_mean,Rat.mul_assoc, Rat.mul_comm (_⁻¹ * _),← Rat.mul_assoc _ _ (total _ _),
    Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (pool_pos _ hx))),Rat.one_mul,
    count e hx f,h]
  grind

variable (A : Album s N P) (p : Pruning (Grid X))
theorem fixed_estimate (w : s.Sample) (e : End s i) (safe : A.Protected a i)
    (nn : 0 ≤ Geo.Words.Game.Marker.error d) (ok : ∀ x ∈ (s.mixed w).ys, p.erase x = false → Frequent s i x) :
    A.Fixed p w (pre s w i) a (((d^5:Nat):Rat)*Geo.Words.Game.Marker.error d) := by
  intro x hx f
  let q := pool (pre s w i) (s.mixed w).ys x
  let E := empirical q (pool_pos _ hx)
  by_cases ex : ∃ y ∈ q, p.erase y = false
  · obtain ⟨y,hy,hg⟩ := ex
    obtain ⟨m,g⟩ := List.mem_filter.mp hy
    have r := ((last_key s w e hx m).mp g)
    have z : s.hist i y.1.1 = s.hist i x.1.1 := congrArg Prod.fst r.2.1
    have l := ok y m hg
    have v : Frequent s i x := by
      unfold Frequent history restricted at l ⊢
      rwa [r.1,r.2.1,z] at l
    have u : charge E (A.touches p a f) ≤ E.mean (fun t => A.strikes a f t.1.1) := by
      apply mono
      intro t _
      simp only [Album.touches,Album.strikes,flag,decide_eq_true_eq]
      split <;> split <;> grind
    apply Rat.le_trans u
    have hx' : Occurs s.L x.1.1 := (w.support _ ((s.mixed w).valid x hx).1).1
    apply Rat.le_of_mul_le_mul_left _ (visible_pos i x.2 hx')
    rw [conditional e hx (A.strikes a f),← Rat.mul_assoc]
    apply Rat.le_trans _ (Rat.le_trans (safe _ hx' f) (Rat.mul_le_mul_of_nonneg_right v nn))
    apply mono
    intro y _
    have h : visible s i x.2 y = visible s i x.2 x.1.1 → s.hist i y = s.hist i x.1.1 :=
      fun k => congrArg Prod.fst k
    have n : 0 ≤ A.strikes a f y := flag_nonneg _
    split <;> split <;> grind
  · apply Rat.le_trans _ (Rat.mul_nonneg Rat.natCast_nonneg nn)
    rw [← E.constant 0]
    apply mono
    intro y hy
    have h : p.erase y ≠ false := fun he => ex ⟨y,path_mem [] _ _ hy,he⟩
    simp [Album.touches,h,flag,Rat.le_refl]

end EH26.Dense.Early
