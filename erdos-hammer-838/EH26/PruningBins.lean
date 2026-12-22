module

public import EH26.SlackRisk

/-! Compress the cell vector on one fixed band at one ordinary prefix.
The two orders agree across time. Thus a sum determines all its terms
on each order. No cutoff on the number of previous active tests is used. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open EH26.Dense (indices visible)
open scoped Classical

private theorem sum_max (js : List Nat) (f : Nat → Nat) {m : Nat} (small : ∀ j, f j ≤ m) :
    (js.map f).sum ≤ js.length*m := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := small j
    omega

private theorem rigid (js : List Nat) (f g : Nat → Nat) (ord : ∀ j ∈ js, f j ≤ g j) :
    (js.map f).sum ≤ (js.map g).sum ∧
    ((js.map f).sum = (js.map g).sum → ∀ j ∈ js, f j = g j) := by
  induction js with
  | nil => simp
  | cons j js ih =>
    obtain ⟨le,eq⟩ := ih fun u h => ord u (List.mem_cons_of_mem j h)
    have := ord _ List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,fun e u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl|h
    · omega
    exact eq (by omega) u h

variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

def entry (b a : Nat) (x : Trace) (u : Nat) :=
  let s := R.M.atTime R.s x u
  if (R.M.turn s).active = b then (R.book s).bin a x.2 else 0

def tally (i b a : Nat) (x : Trace) :=
  ((List.range (i/F.q+1)).map (R.entry b a x)).sum

def token (i b : Nat) (x : Trace) := (R.S.full x, R.tally i b 0 x, R.tally i b 1 x)

theorem tally_limit {i} (hi : i ∈ R.S.times) (b : Nat) {a} (ha : a < 2)
    {x} (hx : Occurs R.S.L x) : R.tally i b a x ≤ R.n*T := by
  apply Nat.le_trans (sum_max _ _ (m:=T) ?_)
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ (R.time hi)
  intro u
  dsimp only [entry]
  split
  · exact (R.book _).bound _ ha _ (R.M.label hx u)
  omega

variable {R} {i b a : Nat} {x y : Trace}

private theorem fixed_at (hx : Occurs R.S.L x) (hy : Occurs R.S.L y)
    (h : R.S.hist i x = R.S.hist i y) {u} (hu : u ≤ i/F.q) :
    R.M.atTime R.s x u = R.M.atTime R.s y u :=
  congrArg (R.M.follow R.s) (Machine.shrink (z:=x) (w:=y) hu
    ((R.M.agreement R.s R.n (i:=i) hx hy).mp h))

private theorem monotonic (hx : Occurs R.S.L x) (hy : Occurs R.S.L y)
    (h : R.S.hist i x = R.S.hist i y) (ha : a < 2)
    (o : x.2 = y.2 ∨ F.Precedes (b+a) x.2 y.2) (u) (hu : u ∈ List.range (i/F.q+1)) :
    R.entry b a x u ≤ R.entry b a y u := by
  have e := fixed_at hx hy h (Nat.le_of_lt_succ (List.mem_range.mp hu))
  have c := R.M.label hx u
  dsimp only [entry]
  rw [e] at c ⊢
  split
  · rename_i eq
    rcases o with q|q
    · rw [q]; exact Nat.le_refl _
    exact (R.book _).ordered _ ha _ c _ (R.M.label hy u) (by rw [eq]; exact q)
  exact Nat.le_refl _

theorem tally_read (hx : Occurs R.S.L x) (hy : Occurs R.S.L y)
    (h : R.S.hist i x = R.S.hist i y) (ha : a < 2)
    (t : R.tally i b a x = R.tally i b a y) {u} (hu : u ≤ i/F.q) :
    R.entry b a x u = R.entry b a y u := by
  have m := List.mem_range.mpr (Nat.lt_succ_of_le hu)
  by_cases o : x.2 = y.2 ∨ F.Precedes (b+a) x.2 y.2
  · exact (rigid _ _ _ (monotonic hx hy h ha o)).2 t _ m
  have v := (F.total (R.S.legal _ hx) (R.S.legal _ hy) (fun w => o (.inl w)) (b+a)).resolve_left
    (fun w => o (.inr w))
  exact ((rigid _ _ _ (monotonic hy hx h.symm ha (.inr v))).2 t.symm _ m).symm

theorem decode (hi : i ∈ R.S.times) (hx : Occurs R.S.L x) (hy : Occurs R.S.L y)
    (h : R.S.hist i x = R.S.hist i y) (t : R.token i b x = R.token i b y) :
    visible R.S i b x = visible R.S i b y := by
  obtain ⟨e,r,c⟩ := (show R.S.full x = R.S.full y ∧ R.tally i b 0 x = R.tally i b 0 y ∧
      R.tally i b 1 x = R.tally i b 1 y by simpa only [token,Prod.mk.injEq] using t)
  simp only [visible,Prod.mk.injEq,List.map_inj_left]
  refine ⟨h,R.S.reads i hi _ hx _ hy e,?_⟩
  intro j hj
  have m : j ≤ i ∧ j%F.q = b := by
    rcases List.mem_append.mp hj with v|v
    · obtain ⟨_,lt,q⟩ := R.S.prev_mem.mp v
      exact ⟨Nat.le_of_lt lt,of_decide_eq_true q⟩
    split at v
    · rename_i q
      exact ⟨Nat.le_of_eq (List.mem_singleton.mp v),by rw [List.mem_singleton.mp v]; exact q⟩
    contradiction
  have u : j/F.q ≤ i/F.q := Nat.div_le_div_right m.1
  have j₀ := tally_read hx hy h (by decide : 0 < 2) r u
  have j₁ := tally_read hx hy h (by decide : 1 < 2) c u
  have q := fixed_at hx hy h u
  dsimp only [entry] at j₀ j₁
  change (R.M.turn (R.M.atTime R.s x (j/F.q))).cell (j%F.q) x.2 =
    (R.M.turn (R.M.atTime R.s y (j/F.q))).cell (j%F.q) y.2
  rw [q] at j₀ j₁ ⊢
  rw [m.2]
  let s := R.M.atTime R.s y (j/F.q)
  by_cases l : (R.M.turn s).active = b
  · rw [← l]
    rw [if_pos l,if_pos l] at j₀ j₁
    exact (R.book s).read _ _ j₀ j₁
  exact ((R.book s).inactive b (Ne.symm l) _).trans
    ((R.book s).inactive b (Ne.symm l) _).symm

end EH26.Noise.Run
