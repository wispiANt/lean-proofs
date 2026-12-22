module

public import EH26.NoiseRun

/-! The one-step moment identity on the actual path census. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

def Readable (u : Nat) (g : Row → Rat) := ∀ x ∈ R.xs, ∃ f : Point → Rat,
  ∀ y ∈ R.xs, y.1.1.take u = x.1.1.take u → g y = f y.1.2

def Past (u : Nat) (g : Row → Rat) := ∀ x ∈ R.xs, ∀ y ∈ R.xs,
  x.1.1.take u = y.1.1.take u → g x = g y

theorem signal_past (i : Nat) : R.Past (i/F.q+1) (R.signal i) := by
  intro x _ y _ h
  have e := R.fixed (Nat.le_succ _) h
  have t := congrArg (fun l : List Nat => (l.drop (i/F.q)).headD 0) h
  simp only [List.drop_take,Nat.add_sub_cancel_left] at t
  have m (l : List Nat) : (l.take 1).headD 0 = l.headD 0 := by cases l <;> rfl
  simp only [m] at t
  unfold signal page
  rw [e,t]

theorem projection {u : Nat} {x} (hx : x ∈ R.xs) (hu : u < R.n) (g : Row → Rat)
    (f : Nat → Point → Rat)
    (agrees : ∀ y ∈ R.xs, y.1.1.take u = x.1.1.take u →
      g y = f ((y.1.1.drop u).headD 0) y.1.2) :
    (R.xs.length:Rat)⁻¹ * total R.xs (fun y => if R.hist u y = R.hist u x then g y else 0) =
    (R.M.run R.s R.n).mean (Machine.cylinder (x.1.1.take u)) *
      (R.stage u x).law.mean (fun a => ((R.stage u x).after a).avg (f a)) := by
  let l := x.1.1.take u
  have e : l.length = u := by
    rw [List.length_take,(R.M.valid (R.w.support _ hx).1).1,Nat.min_eq_left (Nat.le_of_lt hu)]
  have a := R.M.one_step R.s R.n l (by omega) f
  rw [e] at a
  have b := R.w.marginal (fun z => Machine.cylinder l z * f ((z.1.drop u).headD 0) z.2)
  rw [empirical_mean] at b
  refine Eq.trans ?_ (b.trans a)
  congr 1
  apply total_eq
  intro y hy
  simp only [hist,Laws.code_eq _ _ hy hx,Machine.cylinder,e]
  by_cases h : y.1.1.take u = x.1.1.take u
  · rw [if_pos h,agrees y hy h,bit_yes (show y.1.1.take u = l from h),Rat.one_mul]
  rw [if_neg h,bit_no (show y.1.1.take u ≠ l from h),Rat.zero_mul]

theorem transfer (a : List Nat) {i : Nat} (hi : i ∈ R.S.times) {g : Row → Rat}
    (read : R.Readable (i/F.q) g) :
    total R.xs (fun x => g x * rank R.xs (R.event a i) x) =
    total R.xs (fun x => g x * R.signal i x) := by
  let u := i/F.q
  let r := i%F.q
  rw [← Param.posterior_total R.xs (R.hist u),← Param.posterior_total R.xs (R.hist u)
    (fun x => g x * R.signal i x)]
  apply total_eq
  intro x hx
  obtain ⟨f,h⟩ := read x hx
  let b := R.state u x
  let j := fun z => f z * (2*(R.book b).left r z + (R.M.turn b).price r z - 1)
  have p := R.projection hx (R.time hi) (fun y => g y * rank R.xs (R.event a i) y)
    (fun _ => j) (by
      intro y hy e
      rw [h y hy e,R.rank_eq a hi hy]
      have w := R.fixed (Nat.le_refl u) e
      change _ * (2*(R.book (R.state u y)).left r y.1.2 +
        (R.M.turn (R.state u y)).price r y.1.2 - 1) = _
      rw [w])
  have q := R.projection hx (R.time hi) (fun y => g y * R.signal i y)
    (fun m z => f z * (R.book b).stat r m) (by
      intro y hy e
      rw [h y hy e]
      have w := R.fixed (Nat.le_refl u) e
      unfold signal page
      rw [w])
  rw [Stage.marginal] at p
  have v := q.trans (congrArg ((R.M.run R.s R.n).mean (Machine.cylinder (x.1.1.take u)) * ·)
    ((R.book b).moment r (Nat.mod_lt _ F.many) f))
  unfold posterior
  congr 1
  apply mul_cancel_p _ (Rat.inv_pos.mpr (Rat.natCast_pos.mpr R.w.pos))
  rw [Rat.mul_comm,Rat.mul_comm _ (_:Rat)⁻¹]
  exact p.trans v.symm

end EH26.Noise.Run
