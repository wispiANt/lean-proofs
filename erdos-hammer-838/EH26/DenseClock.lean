module

public import EH26.DenseCensus

/-! Match the first separating decision with its decreasing stage.
The entry to a stage has seen precisely the slots of greater level. -/

@[expose] public section
namespace EH26.Dense
open EH25.Opt Geo.Words.Game.Marker

def schedule (k Z : Nat) (hz : 0 < Z) : Schedule k where
  slots := (k-1)*Z
  width := cap k
  pos := cap_pos k
  level a := ((k-1)*Z-1-a)/Z + 1
  order _ _ le _ := Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_left le _))
  range := by
    intro a ha
    have h : ((k-1)*Z-1-a)/Z < k-1 := (Nat.div_lt_iff_lt_mul hz).mpr (by omega)
    have kp : 0 < k := by cases k <;> simp_all
    exact ⟨Nat.succ_pos _,Nat.lt_of_le_of_lt h (by omega)⟩

variable {k Z : Nat} {hz : 0 < Z}
    {B : Blocks (schedule k Z hz)} {a x y j : Nat}

theorem level (ha : a < (k-1)*Z) :
    j < (schedule k Z hz).level a ↔ a < (k-1)*Z - j*Z := by
  change j < ((k-1)*Z-1-a)/Z + 1 ↔ _
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le hz]
  have := Nat.mul_comm j Z
  omega

theorem stage (hx : x ≤ B.last) (hy : y ≤ B.last) (j : Nat) :
    B.code.block j x = B.code.block j y ↔
      B.block ((k-1)*Z-j*Z) x = B.block ((k-1)*Z-j*Z) y := by
  have e : B.code.block j x = B.code.block j y ↔
      ∀ t, j < (schedule k Z hz).clock.level t → B.answers t x = B.answers t y := by
    rcases Nat.le_total x y with h|h
    · exact Blocks.partition h hy j
    · rw [eq_comm,Blocks.partition h hx j]
      exact ⟨fun p t e => (p t e).symm,fun p t e => (p t e).symm⟩
  rw [e,Blocks.recorded hx hy (s:=(k-1)*Z-j*Z) (Nat.sub_le _ _)]
  constructor
  · intro p t ht
    exact p t ((level (hz:=hz) (Nat.lt_of_lt_of_le ht (Nat.sub_le ..))).mpr ht)
  · intro p t ht
    by_cases u : (schedule k Z hz).clock.slot t < (k-1)*Z
    · exact p t ((level (hz:=hz) u).mp ht)
    · have off (i : Nat) : B.answers t i = 0 :=
        Nat.eq_zero_of_not_pos (fun v => u (Blocks.reached.mp v).1)
      rw [off,off]

theorem first_level (xy : x < y) (hy : y ≤ B.last) (ha : a < (k-1)*Z)
    (same : B.block a x = B.block a y)
    (diff : B.block (a+1) x ≠ B.block (a+1) y) :
    B.code.edge x y = (schedule k Z hz).level a := by
  have hx : x ≤ B.last := by omega
  let j := (schedule k Z hz).level a
  have hj : 1 ≤ j := ((schedule k Z hz).range a ha).1
  rw [B.code.first_separation (Nat.le_of_lt xy) j hj,stage hx hy,Ne,stage hx hy]
  have u : (k-1)*Z-j*Z ≤ a :=
    Nat.le_of_not_gt (fun e => Nat.lt_irrefl j ((level (hz:=hz) ha).mpr e))
  have v : a < (k-1)*Z-(j-1)*Z := (level (hz:=hz) ha).mp (show j-1 < j by omega)
  exact ⟨B.refines _ _ u (Nat.le_of_lt ha) x hx y hy same,
    fun e => diff (B.refines _ _ v (Nat.sub_le ..) x hx y hy e)⟩

end EH26.Dense
