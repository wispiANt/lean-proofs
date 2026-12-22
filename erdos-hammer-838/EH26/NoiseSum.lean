module

public import EH26.NoiseSeparate

/-! Each selected row incurs at most one charge at the padded positions
of any given ordinary observation. -/

@[expose] public section
noncomputable section
namespace EH26.Noise.Run
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe Param
open scoped Classical
variable {X : Type} {k d T : Nat} {F : Frame k d} (R : Run F X T)

def tick (a : List Nat) (j u : Nat) (x : Row) :=
  if Bits.both F.q (R.active (src T j) x) (R.active u x) a then
    change R.xs R.hist (R.val j) u x else 0

theorem tick_nn (a : List Nat) (j u : Nat) (x : Row) : 0 ≤ R.tick a j u x := by
  unfold tick
  split
  · exact change_nn ..
  exact Rat.le_refl

theorem once (a : List Nat) (j : Nat) (x : Row) :
    total (R.S.chosen a) (fun i => R.debit a i j x) ≤
    total (List.range R.n) (fun u => R.tick a j u x) := by
  rw [← merge_total (R.S.chosen a) (List.range R.n) (fun i => i/F.q) _ List.nodup_range
    (fun i hi => List.mem_range.mpr (R.time (i:=i) (List.mem_filter.mp hi).1))]
  apply total_le
  intro u _
  let p := fun i => i/F.q = u ∧ i%F.q = R.active u x
  have uniq : ∀ i ∈ R.S.chosen a, ∀ t ∈ R.S.chosen a, p i → p t → i = t := by
    intro i _ t _ hi ht
    have e := Nat.mod_add_div i F.q
    have f := Nat.mod_add_div t F.q
    rw [hi.1,hi.2] at e
    rw [ht.1,ht.2] at f
    exact e.symm.trans f
  have b : total (R.S.chosen a) (fun i => bit (p i)) ≤ 1 := by
    by_cases e : ∃ i ∈ R.S.chosen a, p i
    · obtain ⟨i,hi,h⟩ := e
      rw [← single (l:=R.S.chosen a) (R.S.nd.filter _) hi]
      apply total_le
      intro t ht
      by_cases v : p t
      · rw [bit_yes (uniq i hi t ht h v)]; exact bit_le _
      rw [bit_no v]; exact bit_nn _
    have z : total (R.S.chosen a) (fun i => bit (p i)) = total (R.S.chosen a) (fun _ => 0) :=
      total_eq _ _ _ fun i hi => bit_no fun h => e ⟨i,hi,h⟩
    rw [z,total_const,Rat.mul_zero]
    decide
  have h := Rat.mul_le_mul_of_nonneg_right b (R.tick_nn a j u x)
  rw [Rat.one_mul,← total_right] at h
  apply Rat.le_trans _ h
  apply total_le
  intro i _
  dsimp only
  by_cases e : i/F.q = u
  · by_cases m : i%F.q = R.active u x
    · rw [bit_yes (show p i from ⟨e,m⟩),Rat.one_mul,if_pos e]
      simp [debit,pay,tick,e,m,Rat.le_refl]
    rw [bit_no (show ¬p i from fun t => m t.2),Rat.zero_mul,if_pos e]
    simp [debit,pay,e,m,Rat.le_refl]
  rw [bit_no (show ¬p i from fun t => e t.1),Rat.zero_mul,if_neg e]
  exact Rat.le_refl

theorem selected (a : List Nat) :
    R.bits.selected F.q a =
      total (List.range R.bits.count) (fun j => total (List.range R.n)
        (fun u => total R.xs (R.tick a j u))) := by
  rw [Bits.selected,Bits.rows,grid_sum]
  apply total_eq
  intro j _
  rw [grid_sum]
  rfl

theorem estimate (a : List Nat) (size : T+1 ≤ d) :
    distance R.xs (R.S.listing R.w a) d ≤ 6 * R.bits.selected F.q a := by
  unfold distance Laws.Source.listing
  rw [mapped]
  have b := total_le (R.S.chosen a) _ _ (fun _ hi => R.local_bound hi (Nat.pow_le_pow_left size 2))
  apply Rat.le_trans b
  rw [total_mul,R.selected,total_swap (R.S.chosen a)]
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
  apply total_le
  intro j _
  rw [total_swap,total_swap (List.range R.n)]
  exact total_le _ _ _ (fun x _ => R.once a j x)

theorem selected_nn (a : List Nat) : 0 ≤ R.bits.selected F.q a := by
  rw [R.selected]
  exact total_nonneg _ _ (fun _ _ => total_nonneg _ _ (fun _ _ => total_nonneg _ _
    (fun _ _ => R.tick_nn ..)))

def comparison {B C : Nat} (size : T+1 ≤ d) (mesh : T ≤ Cells.Grid.largest B d)
    (room : 6 ≤ C) (short : 2*R.n ≤ C*cutoff d) :
    Comparison R.S R.w B C where
  l := R.bits
  few := by
    change R.n*2*T ≤ _
    rw [Nat.mul_comm R.n,Nat.mul_right_comm C]
    exact Nat.mul_le_mul short mesh
  short := by change R.n ≤ _; omega
  estimate := by
    intro a _
    apply Rat.le_trans (R.estimate a size)
    have g := Rat.natCast_le_natCast.mpr room
    rw [Rat.natCast_ofNat] at g
    exact Rat.mul_le_mul_of_nonneg_right g (R.selected_nn a)

end EH26.Noise.Run
