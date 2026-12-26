module

public import FranklWangUniform.Shifts
public import FranklWangUniform.Pivots
public import PaperLib.Combinatorics.SetFamily.Shifting

@[expose] public section

namespace FranklWangUniform.Shifts
open Finset
variable {n t : ℕ} {Q A B : Finset (Fin n)} {F : Family n} {x y : Fin n}

theorem compress_coord (x y : Fin n) (F : Family n) : compress x y F = coordShift y x F := by
  ext A
  rw [compress_mem,mem_coordShift]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · simp [hx,hy,sw_fixed (iff_of_true hx hy)]
  · simp [hx,hy,sw_eq hx hy]; tauto
  · rw [show sw x y A = sw y x A by rw [sw,sw,Equiv.swap_comm],sw_eq hy hx]
    simp only [hx,hy]
    tauto
  · simp [hx,hy,sw_fixed (iff_of_false hx hy)]

theorem compress_pair (h : PairwiseIntersecting t F) (hne : y ≠ x) :
    PairwiseIntersecting t (compress x y F) := by
  have hf : (F : Set (Finset (Fin n))).IsTIntersecting t := fun A ha B hb => h A ha B hb
  rw [compress_coord]
  exact fun _ ha _ hb => hf.coordShift hne ha hb

theorem sw_sub (hx : x ∈ Q) (hy : y ∈ Q) (hs : A ⊆ Q) : sw x y A ⊆ Q := by
  have h := sw_mono x y hs
  rwa [sw_fixed (iff_of_true hx hy)] at h

theorem compress_sub (hx : x ∈ Q) (hy : y ∈ Q) (hs : F ⊆ Q.powerset) :
    compress x y F ⊆ Q.powerset := by
  intro A ha
  obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
  apply mem_powerset.mpr
  unfold move
  split
  · exact sw_sub hx hy (mem_powerset.mp (hs hb))
  · exact mem_powerset.mp (hs hb)

theorem compress_increasing (hx : x ∈ Q) (hy : y ∈ Q) (h : IncreasingOn Q F) :
    IncreasingOn Q (compress x y F) := by
  intro A ha B hb sub
  obtain ⟨ha,hxA,hyA⟩ := compress_mem.mp ha
  have hb' := sw_sub hx hy hb
  have hs := sw_mono x y sub
  have hu : B ∈ F ∨ sw x y B ∈ F :=
    ha.imp (fun hm => h _ hm _ hb sub) (fun hm => h _ hm _ hb' hs)
  refine compress_mem.mpr ⟨hu,?_,fun hn => h _ (hyA (fun e => hn (sub e))) _ hb sub⟩
  intro hxb
  by_cases hyb : y ∈ B
  · rw [sw_fixed (iff_of_true hxb hyb)] at hu ⊢
    exact ⟨hu.elim id id,hu.elim id id⟩
  have ha' := hyA (fun e => hyb (sub e))
  refine ⟨h _ ha' _ hb sub,?_⟩
  by_cases hxa : x ∈ A
  · exact h _ (hxA hxa).2 _ hb' hs
  rw [sw_fixed (iff_of_false hxa (fun e => hyb (sub e)))] at hs
  exact h _ ha' _ hb' hs

theorem sum_rank_compress (x y : Fin n) (F : Family n) (w : ℕ → ℕ) :
    (∑ A ∈ compress x y F, w A.card) = ∑ A ∈ F, w A.card := by
  rw [compress,sum_image (move_inj _ _ _)]
  apply sum_congr rfl
  intro A _
  unfold move
  split <;> simp

def leftWeight (F : Family n) := ∑ A ∈ F, ∑ v ∈ A, v.val

theorem leftWeight_lt (hyx : y < x) (hne : compress x y F ≠ F) :
    leftWeight (compress x y F) < leftWeight F := by
  have h (A : Finset (Fin n)) : move F x y A = A ∨
      (∑ v ∈ move F x y A, v.val) < ∑ v ∈ A, v.val := by
    unfold move
    split
    · next h =>
      right
      rw [sw_eq h.1 h.2.1,sum_insert (by simp [h.2.1]),← add_sum_erase _ _ h.1]
      exact Nat.add_lt_add_right hyx _
    exact Or.inl rfl
  rw [leftWeight,leftWeight,compress,sum_image (move_inj _ _ _)]
  apply sum_lt_sum
  · intro A _
    rcases h A with he|he
    · rw [he]
    · exact he.le
  by_contra! he
  apply hne
  exact (image_congr (show ∀ A ∈ F, move F x y A = id A from
    fun A ha => (h A).resolve_right (not_lt.mpr (he A ha)))).trans (by simp)

theorem reshift {F : Family n} (hf : F ⊆ Q.powerset) (hi : PairwiseIntersecting t F)
    (hm : IncreasingOn Q F) :
    ∃ G : Family n, G ⊆ Q.powerset ∧ PairwiseIntersecting t G ∧ IncreasingOn Q G ∧
      ShiftedIn Q G ∧ ∀ w : ℕ → ℕ, (∑ A ∈ G, w A.card) = ∑ A ∈ F, w A.card := by
  by_cases h : ShiftedIn Q F
  · exact ⟨F,hf,hi,hm,h,fun _ => rfl⟩
  unfold ShiftedIn at h
  push Not at h
  obtain ⟨A,ha,y,hy,x,hx,lt,hn,he⟩ := h
  have hxq := mem_powerset.mp (hf ha) hx
  have ne : compress x y F ≠ F := by
    intro e
    have hsw := (compress_mem.mp (e.symm ▸ ha : A ∈ compress x y F)).2.1 hx
    rw [sw_eq hx hn] at hsw
    exact he hsw.2
  obtain ⟨G,hg,hg',hg'',hs,hw⟩ := reshift (compress_sub hxq hy hf)
    (compress_pair hi lt.ne) (compress_increasing hxq hy hm)
  exact ⟨G,hg,hg',hg'',hs,fun w => (hw w).trans (sum_rank_compress _ _ _ _)⟩
termination_by leftWeight F
decreasing_by exact leftWeight_lt lt ne

end FranklWangUniform.Shifts
