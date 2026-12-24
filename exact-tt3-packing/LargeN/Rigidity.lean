module
public import LargeN.Theorem11
public import LargeN.Statement

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace LargeN
variable {V : Type} {adj : V → V → Prop}

/-- An imbalance of two gives squared difference sum at least six. -/
lemma sizes_close (x y z : ℤ)
    (h : 3 * (x * (x-1) + y * (y-1) + z * (z-1)) <
      (x+y+z) * (x+y+z-3) + 6) : x ≤ y+1 := by
  by_contra! hx
  have h2 : 2 ≤ x-y := by omega
  nlinarith [sq_nonneg (x+y-2*z)]

lemma strict_unbalanced (A : Finset V) (c : V → Fin 3) (h : 3 ≤ #A) (hu : ¬ Balanced A c) :
    exc A c (fun _ _ => False) + 6 * yus #A + 6 ≤ 2 * (#A).choose 2 := by
  have hs := near_sum A c
  have hch : 2 * ((#A).choose 2 : ℤ) = #A * (#A - 1) := by
    have : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    zify [show 1 ≤ #A by omega] at this; exact this
  have hy : 6 * (yus #A : ℤ) ≤ #A * (#A - 3) + 5 := by
    have : 6 * yus #A ≤ #A * (#A - 3) + 5 := Nat.mul_div_le _ _
    zify [h] at this; exact this
  rw [near_exc, hch]
  by_contra! hn
  apply hu
  have build : ∀ x y z : ℕ, #{v ∈ A | c v = 0} = x → #{v ∈ A | c v = 1} = y →
      #{v ∈ A | c v = 2} = z → (x ≤ y+1 ∧ y ≤ x+1 ∧ x ≤ z+1 ∧ z ≤ x+1 ∧
      y ≤ z+1 ∧ z ≤ y+1) → Balanced A c := by
    intro x y z a b d hab i j
    have all : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases all i with rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl <;> omega
  apply build _ _ _ rfl rfl rfl
  generalize #{v ∈ A | c v = 0} = x at *
  generalize #{v ∈ A | c v = 1} = y at *
  generalize #{v ∈ A | c v = 2} = z at *
  have hs' : (#A : ℤ) = x + y + z := by rw [← hs]; push_cast; ring
  have ev : ∀ t : ℕ, ∃ q : ℤ, (t : ℤ) * (t - 1) = 2 * q := fun t => by
    obtain ⟨q, hq⟩ := Int.even_mul_pred_self (t : ℤ)
    exact ⟨q, by rw [hq]; ring⟩
  obtain ⟨p, hp⟩ := ev x
  obtain ⟨q, hq⟩ := ev y
  obtain ⟨r, hr⟩ := ev z
  have cv : 3 * ((x : ℤ) * (x-1) + y * (y-1) + z * (z-1)) <
      ((x : ℤ)+y+z) * (x+y+z-3) + 6 := by
    rw [← hs', hp, hq, hr]
    rw [hp, hq, hr] at hn
    omega
  have a := sizes_close x y z cv
  have b := sizes_close x z y (by linarith)
  have d := sizes_close y x z (by linarith)
  have e := sizes_close y z x (by linarith)
  have f := sizes_close z x y (by linarith)
  have g := sizes_close z y x (by linarith)
  omega

/-- A single reversed arc in the balanced core can be used in a transversal. -/
lemma seed {A : Finset V} {c : V → Fin 3} {η : ℝ} (h : IsTour adj)
    (hc : CoreOK η adj A c) (small : η * #A ≤ #A / 10 ^ 9)
    (hs : η ^ 2 ≤ 1) (large : 1000 ≤ η * #A) (hd : (defects adj A c).Nonempty) :
    ∃ D, IsPack adj A D ∧ (∀ v ∈ A, degIn A (Cov D) v ≤ 2) ∧
      exc A c (fun _ _ => False) = exc A c (Cov D) + 6 := by
  obtain ⟨⟨x,y⟩,hp⟩ := hd
  simp only [defects, mem_filter, mem_product] at hp
  obtain ⟨⟨hx, hy⟩, cx, xy⟩ := hp
  have nx : c x ≠ c y + 2 := by rw [cx]; generalize c y = j; revert j; decide
  have ny : c y ≠ c y + 2 := by generalize c y = j; revert j; decide
  obtain ⟨z,hz,cz,_,_,_,o1,o2⟩ := third (adj := adj) (A := A) (c := c)
    (W := fun _ _ => False) (t := fun _ => 0) (a := 1) (c y + 2) nx ny (by
      norm_num [degIn]
      have cl := (abs_le.1 (hc.1 (c y + 2))).1
      nlinarith [hc.2.2 x hx, hc.2.2 y hy, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (#A) : (0 : ℝ) ≤ #A)])
  have nxz : c x ≠ c z := cz.symm ▸ nx
  have nyz : c y ≠ c z := cz.symm ▸ ny
  have nxy : c x ≠ c y := by rw [cx]; generalize c y = j; revert j; decide
  have e1 : c z = c x + 1 := by rw [cx, cz]; generalize c y = j; revert j; decide
  have e2 : c y = c z + 1 := by rw [cz]; generalize c y = j; revert j; decide
  have xz : adj x z := h.of_not (fun e => nxz (e ▸ rfl)) fun e => o1 ⟨e1, e⟩
  have zy : adj z y := h.of_not (fun e => nyz (e ▸ rfl)) fun e => o2 ⟨e2, e⟩
  have hT : Tr adj {x,z,y} := ⟨x,z,y,xz,zy,xy,rfl⟩
  have hT3 := h.card_tr hT
  have hTA : ({x,z,y} : Finset V) ⊆ A := by simp [insert_subset_iff,singleton_subset_iff,hx,hy,hz]
  have hc' : ∀ u ∈ ({x,z,y} : Finset V), ∀ v ∈ ({x,z,y} : Finset V), u ≠ v → c u ≠ c v := by
    intro u a v b n
    simp only [mem_insert, mem_singleton] at a b
    rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
      first | exact absurd rfl n | assumption | exact Ne.symm (by assumption)
  refine ⟨{{x,z,y}}, ⟨?_,?_⟩, ?_, ?_⟩
  · intro T ht; rw [mem_singleton.1 ht]; exact ⟨hTA,hT⟩
  · simp
  · intro v _
    have a := add_deg (A := A) hT3 ∅ v
    simp [degIn,Cov] at a ⊢
    split_ifs at a <;> omega
  · simpa [show Cov (∅ : Finset (Finset V)) = (fun _ _ => False) from by funext u v; simp [Cov]]
      using add_exc_cross (U := fun _ _ => False) (D := ∅) c hTA hT3 (by simp [Cov]) hc'

end LargeN
