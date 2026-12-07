module

public import Diamond6.LinkCertificate
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Diamond6

/-- The single hypothesis of the modulo-table build; proved by `checkMasks` in `LinkTable.lean`. -/
def MaskTableChecked : Prop := ∀ m : ℕ, m < 32768 → maskCertificate m

private def packBit (b : Bool) (m : ℕ) : ℕ := 2 * m + (if b then 1 else 0)

@[simp] private theorem testBit_pack_zero (b : Bool) (m : ℕ) : (packBit b m).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp only [packBit, Bool.false_eq_true, ite_false, ite_true] <;>
    first | exact decide_eq_false (by omega) | exact decide_eq_true (by omega)

@[simp] private theorem testBit_pack_succ (b : Bool) (m i : ℕ) :
    (packBit b m).testBit (i + 1) = m.testBit i := by
  rw [Nat.testBit_succ]
  congr 1
  cases b <;> simp only [packBit, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem mod_pack_zero (b : Bool) (m : ℕ) : decide (packBit b m % 2 = 1) = b := by
  simpa only [Nat.testBit_zero] using testBit_pack_zero b m

private theorem testBit_pack (b : Bool) (m i : ℕ) :
    (packBit b m).testBit i = if i = 0 then b else m.testBit (i - 1) := by
  cases i <;> simp [mod_pack_zero]

private theorem packBit_lt (b : Bool) {m k : ℕ} (h : m < k) : packBit b m < 2 * k := by
  cases b <;> simp only [packBit, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def packMask (L : Link) : ℕ :=
  packBit (L 0 1) (packBit (L 0 2) (packBit (L 1 2) (packBit (L 0 3) (packBit (L 1 3)
  (packBit (L 2 3) (packBit (L 0 4) (packBit (L 1 4) (packBit (L 2 4) (packBit (L 3 4)
  (packBit (L 0 5) (packBit (L 1 5) (packBit (L 2 5) (packBit (L 3 5) (packBit (L 4 5) 0))))))))))))))

private theorem packMask_lt (L : Link) : packMask L < 32768 := by
  unfold packMask
  exact packBit_lt (k := 16384) _ (packBit_lt (k := 8192) _ (packBit_lt (k := 4096) _
    (packBit_lt (k := 2048) _ (packBit_lt (k := 1024) _ (packBit_lt (k := 512) _
    (packBit_lt (k := 256) _ (packBit_lt (k := 128) _ (packBit_lt (k := 64) _
    (packBit_lt (k := 32) _ (packBit_lt (k := 16) _ (packBit_lt (k := 8) _
    (packBit_lt (k := 4) _ (packBit_lt (k := 2) _ (packBit_lt (k := 1) _ (by decide)))))))))))))))

set_option maxHeartbeats 3000000 in
private theorem maskLink_packMask (L : Link) (hs : ∀ i j, L i j = L j i)
    (hd : ∀ i, L i i = false) : maskLink (packMask L) = L := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [maskLink, hd]
  rw [maskLink, if_neg h]
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | (norm_num [linkBit, min_def, max_def, packMask, testBit_pack, mod_pack_zero] <;> first | rfl | exact hs _ _)

/-- Among six-vertex links with at least five vertices of degree three or four,
the ceiling test leaves only the four types in 'The possible neighbourhoods of a bad vertex' in `informal-proof.md`. This checks all labelled links. -/
theorem classifyLink (checkMasks : MaskTableChecked) (L : Link) (hs : ∀ i j, L i j = L j i)
    (hd : ∀ i, L i i = false) (he : eligible L) (hb : ceilingTest L) :
    ∃ (k : Fin 4) (p : Fin 6 → Fin 6), ReLabels L k p := by
  let m := packMask L
  have h : maskLink m = L := maskLink_packMask L hs hd
  have hc := checkMasks m (packMask_lt L)
  unfold maskCertificate at hc
  rw [h] at hc
  exact ⟨_, _, hc he ((fastTest_iff L).mpr hb)⟩

end Diamond6
