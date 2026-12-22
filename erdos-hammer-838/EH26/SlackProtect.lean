module

public import EH26.DenseRisk
public import EH26.SlackGeometry

/-! The ordinary cylinder and its conditional planar estimate at
the right instant, with the register and the auxiliary draws absent. -/

@[expose] public section
noncomputable section
namespace EH26.Slack.Slots
open EH26.Dense (instant earlier history ray ray_bound)
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry Registers Laws EH25.Geo
open Geo.Words.Game.Marker Observe
open scoped Classical
variable {k d N a C : Nat} (S : Band.Source k d) (g : Provider S.F C)
    (v : Nat → Rat) (tag : Slots.tag S g v N)

def finishTime (q d a : Nat) := (2*instant d a+1)*q-1

theorem quotient (q : Nat) (p : 0 < q) (d a : Nat) :
    finishTime q d a / q = 2*instant d a := by
  unfold finishTime
  rw [Nat.succ_mul (2*instant d a) q]
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul p,Nat.succ_mul (2*instant d a) q]
    omega
  · rw [Nat.le_div_iff_mul_le p]; omega

theorem protected_at (ha : a < N) :
    (album S g v tag).Protected a (finishTime S.F.q d a) := by
  intro x hx f
  let M := Slots.M S g v
  let n := 2*beginAt d N
  let s := Slots.source S g v N tag
  let t := finishTime S.F.q d a
  let l := x.1.take (2*instant d a)
  let P := (M.follow (initial S.F) l).1
  have b : 2*instant d a < n := by have := earlier (d:=d) ha; unfold n; omega
  have len : l.length = 2*instant d a := by
    have u : Occurs (M.run (initial S.F) n) x := hx
    unfold l
    rw [List.length_take,(M.valid u).1,
      Nat.min_eq_left (Nat.le_of_lt b)]
  have eq (y) (hy : Occurs s.L y) :
      s.hist t y = s.hist t x ↔ y.1.take (2*instant d a) = l := by
    have h := M.agreement (initial S.F) n (i:=t) hy hx
    rw [quotient _ S.F.many] at h
    exact h
  have a₁ : history s t x (fun _ => 1) = s.L.mean (Machine.cylinder l) := by
    apply congr_mean
    intro y hy
    simp only [eq y hy,Machine.cylinder,len,Band.bit]
  have a₂ : history s t x ((album S g v tag).strikes a f) =
      s.L.mean (Machine.cylinder l) * P.avg (ray S P f) := by
    apply Eq.trans _ (M.posterior (initial S.F) n l (by rw [len]; exact Nat.le_of_lt b) (ray S P f))
    apply congr_mean
    intro y hy
    simp only [eq y hy,Machine.cylinder,len,Band.bit]
    split
    · rename_i e
      have u : (Slots.path S g v y (2*instant d a)).1 = P := by
        rw [Slots.path,Machine.atTime,e]
      rw [Rat.one_mul]
      change flag (decide (Cutting.touches
        ((marker S (Slots.path S g v y (2*instant d a)).1).see y.2) f)) = _
      rw [u]
      rfl
    · rw [Rat.zero_mul]
  have nn : 0 ≤ s.L.mean (Machine.cylinder l) := by
    rw [← s.L.constant 0]
    apply mono
    intro y _
    unfold Machine.cylinder Band.bit
    split <;> grind
  rw [a₁,a₂]
  exact Rat.mul_le_mul_of_nonneg_left (ray_bound S P f) nn

end EH26.Slack.Slots
