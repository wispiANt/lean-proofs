module

public import Chains.Plane

/-! The deformation lemma. Corners move by multiples of one vector. If the polygon was strictly convex at
the start, then its signed area at the end is at most that of a strictly convex polygon on some of its corners. -/

@[expose] public section

noncomputable section
namespace Chains
open List
variable {α : Type*} {p : α → Point} {f : α → ℝ} {w : Point}

/-- Moving corners by multiples of one vector changes every triple affinely, as `det w w = 0`. -/
theorem turn_affine (s : ℝ) (a b c : α) :
    turn (p a + (s * f a) • w) (p b + (s * f b) • w) (p c + (s * f c) • w) =
      (1 - s) * turn (p a) (p b) (p c) +
      s * turn (p a + f a • w) (p b + f b • w) (p c + f c • w) := by
  simp only [turn, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

theorem deform {M : ℝ} (hM : 0 ≤ M) (L : List α)
    (start : ∀ a b c, [a,b,c] <+ L → 0 ≤ turn (p a) (p b) (p c) ∧
      (turn (p a) (p b) (p c) = 0 → 0 < turn (p a + f a • w) (p b + f b • w) (p c + f c • w)))
    (bound : ∀ K, K <+ L → 3 ≤ K.length →
      (∀ a b c, [a,b,c] <+ K → 0 < turn (p a + f a • w) (p b + f b • w) (p c + f c • w)) →
      area2 (K.map fun a => p a + f a • w) ≤ M) :
    area2 (L.map fun a => p a + f a • w) ≤ M := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, L.length = n := ⟨_, rfl⟩
  induction n generalizing L with
  | zero => rw [area2_short (by simp [hn])]; exact hM
  | succ n ih =>
    by_cases h2 : L.length ≤ 2
    · rw [area2_short (by simpa using h2)]; exact hM
    set T0 := fun a b c => turn (p a) (p b) (p c) with hT0
    set T1 := fun a b c => turn (p a + f a • w) (p b + f b • w) (p c + f c • w) with hT1
    by_cases conv : ∀ a b c, [a,b,c] <+ L → 0 < T1 a b c
    · exact bound L (Sublist.refl L) (by omega) conv
    push Not at conv
    -- the first time at which some triple is flat
    let B := (L.toFinset ×ˢ L.toFinset ×ˢ L.toFinset).filter
      (fun x => [x.1, x.2.1, x.2.2] <+ L ∧ T1 x.1 x.2.1 x.2.2 ≤ 0)
    have memB : ∀ a b c, [a,b,c] <+ L → T1 a b c ≤ 0 → (a,b,c) ∈ B := by
      intro a b c hs ht
      have := hs.subset
      simp only [B, Finset.mem_filter, Finset.mem_product, mem_toFinset]
      exact ⟨⟨this (by simp), this (by simp), this (by simp)⟩, hs, ht⟩
    obtain ⟨a0, b0, c0, hs0, ht0⟩ := conv
    obtain ⟨⟨a, b, c⟩, hx, hmin⟩ := B.exists_min_image
      (fun x => T0 x.1 x.2.1 x.2.2 / (T0 x.1 x.2.1 x.2.2 - T1 x.1 x.2.1 x.2.2)) ⟨_, memB _ _ _ hs0 ht0⟩
    obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp hx).2
    simp only at hs ht hmin
    have pos0 : ∀ a b c, [a,b,c] <+ L → T1 a b c ≤ 0 → 0 < T0 a b c := fun a b c hs ht =>
      lt_of_le_of_ne (start a b c hs).1 fun h => absurd ((start a b c hs).2 h.symm) (not_lt.mpr ht)
    set s := T0 a b c / (T0 a b c - T1 a b c) with hsdef
    have h0 := pos0 a b c hs ht
    have hs0 : 0 < s := div_pos h0 (by linarith)
    have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hflat : (1 - s) * T0 a b c + s * T1 a b c = 0 := by
      have : T0 a b c - T1 a b c ≠ 0 := by linarith
      rw [hsdef]; field_simp; ring
    have weak : ∀ a b c, [a,b,c] <+ L → 0 ≤ (1 - s) * T0 a b c + s * T1 a b c := by
      intro x y z hxyz
      rcases lt_or_ge 0 (T1 x y z) with h | h
      · exact add_nonneg (mul_nonneg (by linarith) (start x y z hxyz).1) (mul_pos hs0 h).le
      · have hp := pos0 x y z hxyz h
        have := (le_div_iff₀ (by linarith)).mp (hmin (x,y,z) (memB _ _ _ hxyz h))
        simp only at this
        linarith
    -- some corner is flat between its neighbours
    obtain ⟨x, y, z, l, hr, hle⟩ : ∃ x y z l, L ~r x :: y :: z :: l ∧ T1 x y z ≤ 0 := by
      by_contra hne
      push Not at hne
      have key := strict_of_consecutive (p := fun a => p a + (s * f a) • w) (L := L)
        (fun a b c h => by rw [turn_affine]; exact weak a b c h) (by
          intro x y z l hr
          rw [turn_affine]
          have hK := triple_rotated (R := fun a b c => 0 ≤ T0 a b c)
            (fun a b c h => by simpa only [hT0, ← turn_cyc] using h) hr
            (fun a b c h => (start a b c h).1) x y z (by simp)
          exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hK) (mul_pos hs0 (hne x y z l hr)))
        a b c hs
      rw [turn_affine] at key
      exact key.ne' hflat
    -- drop it
    obtain ⟨K, hK, hKr⟩ := sublist_rotated hr (show x :: z :: l <+ x :: y :: z :: l by simp)
    have e1 := area2_rotated (hr.map fun a => p a + f a • w)
    have e2 := area2_rotated (hKr.map fun a => p a + f a • w)
    simp only [map_cons] at e1 e2
    rw [e1, area2_drop, ← e2]
    have := ih K (fun a b c h => start a b c (h.trans hK)) (fun K' h => bound K' (h.trans hK)) (by
      have h1 := hr.perm.length_eq
      have h2 := hKr.perm.length_eq
      simp only [length_cons] at h1 h2
      omega)
    have : turn (p x + f x • w) (p y + f y • w) (p z + f z • w) ≤ 0 := hle
    linarith

/-- A convex polygon has nonnegative area. -/
theorem area2_nonneg {L : List Point} (h : ∀ a b c, [a,b,c] <+ L → 0 ≤ turn a b c) : 0 ≤ area2 L := by
  match L, h with
  | [], _ => simp [area2]
  | [a], _ => rw [area2_short (by simp)]
  | [a, b], _ => rw [area2_short (by simp)]
  | a :: b :: c :: l, h =>
    rw [area2_drop]
    exact add_nonneg (area2_nonneg fun x y z hs => h x y z (hs.trans (by simp))) (h a b c (by simp))
  termination_by L.length

end Chains
