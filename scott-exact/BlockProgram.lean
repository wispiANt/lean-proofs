module

public import BlockTransfer

@[expose] public section

/-! The numerical part of a block certificate uses the lower and upper
trial counts L,H. None of its tests depend on a choice of rank inside
that interval. -/
open Set
namespace TwoColours.Cells
open Reduced

structure Program (n : ℕ) where
  L : ℕ
  H : ℕ
  prec : ℕ
  scale : ℕ
  cap : Fr
  X : Fr
  Y : Fr
  budget : Budget
  many : Fin (n+1) → Entry
  bands : Fin (n+1) → Band
  x : ℕ → Fr
  cells : ℕ → TransferCell
  count : ℕ
  Q : ℕ
  ref : ℕ
  initial : ℕ
  last : ℕ
  tiles : List Zero.Tile

namespace Program

variable {n r : ℕ} (a : Program n)

/-- Each cell is verified once, each endpoint is verified once, and one pass
scans for all endpoints. The diagonal costs belong to `positive`. -/
def short (j : ℕ) :=
  Nat.ble 1 a.scale && (Nat.ble a.L a.H && (Nat.ble (Nat.succ j) a.L &&
  ((List.range a.count).all (fun i => (a.cells i).massOK a.L a.H j a.scale (a.budget.A j)
      ((a.x (i+1)).sub (a.x i)) && (a.cells i).endOK a.L j a.prec) &&
  Scan.all a.scale a.count (fun i => (a.cells i).K a.H j) (fun i => (a.cells i).Z a.H j)
    (fun i => (a.cells i).unit a.H j a.prec) (fun i => (a.cells i).mass j)
    (fun i => (a.cells i).grid j))))

/-- Keep tests separate so each may be checked in chunks. -/
structure Checked : Prop where
  lower : 3 ≤ a.L
  scale : 0 < a.Q
  many : accept (Fr.nat (a.H+1)) a.cap a.X a.Y a.many = true
  positive : Cells.positive a.bands a.L a.H a.prec a.budget = true
  first : a.short 1 = true
  second : a.short 2 = true
  zero : Zero.Tile.check a.Q a.ref a.initial a.tiles = true
  tail : Zero.Tile.run a.Q a.ref a.initial a.last (fun _ => 0) 0 0 0 a.tiles = true

/-- Interpretation of one numerical program on a clock at rank r. -/
structure Models (C : Clock r) (R dh dy m : ℝ → ℝ) (u : Prices)
    (E : ℝ) (index : ℝ → Fin (n+1)) (startAt : ℝ) : Prop where
  smooth : SmoothClock C dh dy m
  strict : StrictMonoOn C.h (Icc 0 1)
  anti : AntitoneOn (eta C) (Ico 0 1)
  nn : ∀ v ∈ Ioo (0:ℝ) 1, 0 ≤ R v
  prop : Proposals u
  budget : ∀ v ∈ Ioo (0:ℝ) 1, (4*v*(1-v))^r ≤ C.τ v
  price : ∀ v ∈ Ioo (0:ℝ) 1, v < E → Price (r-1) (v/(1-v)) (C.τ v) (R v)
  cap : a.cap.val < 1
  below : ∀ v ∈ Ioo (0:ℝ) 1, eta C v ≤ a.cap.val
  stop : ∀ v ∈ Ioo (0:ℝ) 1, E ≤ v → C.h v = v ∧ R v = 0
  inc : MonotoneOn index (Ioo 0 E)
  many : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (a.many (index v)).row.Covers C R dh m v
  band : ∀ v ∈ Ioo (0:ℝ) 1, v < E → (a.bands (index v)).Covers C R dh m u v
  high : High C R m a.budget.Y.val a.budget.M.val a.budget.P.val a.budget.F.val
  knots : Monotone fun i => (a.x i).val
  locate : ∀ p ∈ Ioo (0:ℝ) 1, (a.x 0).val ≤ p → p < E → ∃ i < a.count,
    p ∈ Icc (a.x i).val (a.x (i+1)).val ∧ (a.cells i).Covers C R dh m u p
  cover : ∀ i < a.count, ∀ v ∈ Ioo (a.x i).val (a.x (i+1)).val,
    (a.cells i).Covers C R dh m u v
  tiny : ∀ j ∈ Icc (1:ℕ) 2, ∀ p ∈ Ioo (0:ℝ) 1, p < E →
    ∀ v ∈ Ioo 0 (a.x 0).val, v < p →
    singleM C m j v + R p * singleW C j p * singleT C dh m j v ≤ (a.budget.A j).val
  start : Zero.Start C R (cuts C u) m a.budget.B.val (a.ref/a.Q) (a.initial/a.Q) startAt
  grid : Zero.Grid C R dh m (cuts C u) a.budget.B.val (a.ref/a.Q) startAt (a.last/a.Q)
    ((a.tiles.map Zero.Tile.row).map (Zero.ZRow.val a.Q))
  right : ∀ v ∈ Ioo ((a.last:ℝ)/a.Q) 1, singleM C m 0 v ≤ (a.ref:ℝ)/a.Q

variable {a} {C : Clock r} {R dh dy m : ℝ → ℝ} {u : Prices}
    {E startAt : ℝ} {index : ℝ → Fin (n+1)}
    (ok : a.Checked) (lo : a.L ≤ r-1) (hi : r-1 ≤ a.H)
    (h : a.Models C R dh dy m u E index startAt)
include ok lo hi h

lemma early {j : ℕ} (hj : j ∈ Icc (1:ℕ) 2) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    EarlyTest C R (cuts C u) dh m j p (a.budget.A j).val := by
  obtain ⟨hj1,hj2⟩ := hj
  have hl := ok.lower
  have hs : a.short j = true := by
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact ok.first
    · exact ok.second
  simp only [short,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.ble_eq] at hs
  obtain ⟨hs0,hLH,hjL,cells,scan⟩ := hs
  have hJ := positive_J ok.positive
  have fact k := positive_fact ok.positive k hj1 (by omega : j < min a.budget.J a.H)
  have hm (v) (hv : v ∈ Ioo (0:ℝ) 1) : singleM C m j v ≤ (a.budget.A j).val := by
    rcases lt_or_ge v E with he|he
    · exact (fact _).diag (h.band v hv he).cell h.smooth hv (by omega) lo hi (by omega : j < r-1)
    have h0 : eta C v = 0 := by simp [eta,(h.stop v hv he).1]
    have ht : Binomial.tail (r-1) j 0 = 0 := by
      unfold Binomial.tail
      rw [Finset.sum_eq_single 0]
      · simp [Binomial.prob]
      · intro k _ hk
        simp [Binomial.prob,zero_pow hk]
      · simp
    simpa [singleM,h0,ht,Binomial.prob,zero_pow (show j ≠ 0 by omega)] using (a.budget.A j).nn
  rcases lt_or_ge p E with he|he
  · have ht := h.tiny j ⟨hj1,hj2⟩ p hp he
    rcases lt_or_ge p (a.x 0).val with h0|h0
    · exact Or.inl (fun v hv => ht v ⟨hv.1,hv.2.trans h0⟩ hv.2)
    obtain ⟨i,hi',hx,ec⟩ := h.locate p hp h0 he
    obtain ⟨K',hK,hacc⟩ := Scan.all_ok scan i hi'
    exact TransferCell.sound hl lo hi ⟨hj1,hj2⟩ (by omega) h.prop h.smooth h.strict hp hm
      h.anti h.nn h.knots hx ec (fun v hv => ht v hv (hv.2.trans_le h0))
      (fun k hk v hv _ => h.cover k (by omega) v hv) hs0 hLH
      (fun k hk => (cells k (by omega)).1) (cells i hi').2 hK hacc
  left
  intro v hv
  simpa [(h.stop p hp he).2] using hm v ⟨hv.1,hv.2.trans hp.2⟩

theorem sound (hr : 5 ≤ r) : Weighted r := by
  have sh := shape h.prop h.anti h.nn
  have zero := Zero.ZRow.sound ok.scale
    (show Zero.Context C R (cuts C u) dh dy m from
      ⟨by omega,h.smooth,sh,fun _ _ => by simp [cuts]⟩)
    h.start h.grid h.right (Zero.Tile.accept ok.zero ok.tail)
  obtain ⟨α,D,one⟩ := single hr (le_trans (by decide : 1 ≤ 3) ok.lower) lo hi
    h.smooth h.strict h.anti h.nn h.prop h.stop h.inc h.band h.high zero
    (fun _ hj => early ok lo hi h hj) ok.positive
  have hu : (r:ℝ) ≤ (Fr.nat (a.H+1)).val := by
    rw [Fr.vnat]
    exact_mod_cast (show r ≤ a.H+1 by omega)
  refine weighted_of_two_tests hr sh h.smooth h.budget ?_
    (accepted hr hu sh h.smooth h.cap h.below h.stop index h.inc h.many
      (fun _ hv _ _ hj _ => cut_cap h.prop C hv hj) ok.many) one
  intro p hp hlt
  have he : p < E := lt_of_not_ge fun he => hlt.ne (h.stop p hp he).1.symm
  exact (h.price p hp he).sound (by omega) (div_pos hp.1 (sub_pos.mpr hp.2))
    (C.budget p hp).1

end Program
end TwoColours.Cells
