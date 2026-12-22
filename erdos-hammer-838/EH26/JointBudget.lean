module

public import EH26.JointLedger

/-! Choose one combined exceptional budget before seeing the constants
in the observation process. The tiny old leaves and register stopping
cost are treated separately. -/

@[expose] public section
namespace EH26.Joint
open EH25.Opt Erdos838.Core Cells.Grid Extract

variable {X : Type} {k B b H K W C q d n A : Nat} {ρ ε δ : Rat}

theorem delete_bound {p : Registers.Pruning X} (a : Param.Cheap p B H W K q d ρ)
    (loss : p.paths.budget + p.discard.budget ≤ δ) :
    (p.B:Rat)*p.ρ + p.extra ≤ (B:Rat)*ρ + Param.cutError B H 0 K d + δ := by
  have h := Rat.natCast_le_natCast.mpr a.leaves
  have y := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h p.new_nn)
    (Rat.mul_le_mul_of_nonneg_left a.threshold Rat.natCast_nonneg)
  have u := Rat.mul_le_mul_of_nonneg_left a.old (Rat.natCast_nonneg (a:=p.B))
  have L := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_nonneg (a:=Param.multiplier B))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Param.lpos d)))
  have w : (p.B:Rat)*p.δ ≤ (B:Rat)/logL d := by
    apply Rat.le_of_mul_le_mul_right _ (Param.lpos d)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt (Param.lpos d))]
    grind
  have v := a.stopped
  simp only [Param.cutError,Registers.Pruning.extra,Rat.div_def] at w ⊢
  grind

theorem tolerance (hk : 8 ≤ k) (b : Nat) :
    ∃ δ : Rat, 0 < δ ∧ 2*penalty b*δ ≤ tol k/4 := by
  have p : 0 < 2*penalty b := by
    have := Rat.natCast_nonneg (a:=b)
    unfold penalty
    grind
  have q := Param.quotient_pos (tol_pos hk) (by decide : (0:Rat) < 4)
  refine ⟨_,Param.quotient_pos q p,?_⟩
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  exact Rat.le_refl

theorem prune (hρ : Param.Keeps k b B ρ)
    (small : 2*penalty b*δ ≤ tol k/4) (err : Param.cutError B H 0 K d ≤ δ)
    {p : Registers.Pruning X} (a : Param.Cheap p B H W K q d ρ)
    (loss : p.paths.budget + p.discard.budget ≤ δ) :
    2*penalty b*((p.B:Rat)*p.ρ+p.extra) ≤ tol k := by
  have u := Rat.mul_le_mul_of_nonneg_left (delete_bound a loss)
    (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) (penalty_pos b))
  have v := Rat.mul_le_mul_of_nonneg_left err
    (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) (penalty_pos b))
  have e := Rat.div_mul_cancel (a:=tol k) (b:=4) (by decide)
  have f := Tail.half (tol k)
  unfold Param.Keeps at hρ
  grind

theorem free_ready (hk : 8 ≤ k) (pe : 0 < ε) (pδ : 0 < δ)
    (hρ : Param.Keeps k b (cap k) ρ) (small : 2*penalty b*δ ≤ tol k/4)
    (n H A C K : Nat) :
    Param.Eventually fun d => ∀ m W, 0 < m → Param.Accurate H A m ε →
      ∀ w : Param.Raw k n m d H A W K ε ρ,
        (letI := w.eq
         total w.a.xs (fun x => (w.exits.g x:Rat)) ≤
           (w.a.xs.length:Rat)*Param.gain (cap k) C w.q d) →
        w.p.paths.budget + w.p.discard.budget ≤ δ →
        Nonempty (Registers.Ready k n m d b ε) := by
  have v := (Param.exposure_small (cap k) H C).small
    (Param.quotient_pos pe (by decide : (0:Rat) < 2))
  apply (((Param.grid_ready (cap k)).and v).and (Param.cheap_limit (cap k) H 0 K pδ)).map
  intro d e m W hm acc w fees loss
  letI := w.eq
  obtain ⟨⟨⟨hd,g⟩,h⟩,l⟩ := e
  have q := w.band_count hk hd
  exact ⟨⟨w.X,w.I,w.eq,w.a,w.p,w.q,w.R,w.data,w.r,w.sampled.bits,hd,hm,w.used,
    w.sampled.selection,cap k,A,Param.peak (cap k) d,Param.peak_bound _ q,w.exits,w.few,
    Param.slack w.exits w.sampled w.clock hd q g fees h acc,
    prune hρ small l w.cuts loss⟩⟩

end EH26.Joint
