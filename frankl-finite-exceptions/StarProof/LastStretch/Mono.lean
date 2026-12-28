module

public import StarProof.LastStretch.Linear

@[expose] public section

open Finset
namespace StarProofLastStretch
variable {V : Finset ℕ} {a m : ℕ} {f g : Finset ℕ → ℝ}

/-- `f` does not decrease when an element is replaced by a larger one -/
def Inc (V : Finset ℕ) (f : Finset ℕ → ℝ) : Prop :=
  ∀ A ⊆ V, ∀ x ∈ A, ∀ y ∈ V, y ∉ A → x < y → f A ≤ f (insert y (A.erase x))

theorem Inc.mono {W : Finset ℕ} (h : Inc V f) (hW : W ⊆ V) : Inc W f :=
  fun A hA x hx y hy hyA hxy => h A (hA.trans hW) x hx y (hW hy) hyA hxy

theorem Inc.ins {z : ℕ} (h : Inc V f) (hz : z ∈ V) :
    Inc (V.erase z) (fun A => f (insert z A)) := by
  intro A hA x hx y hy hyA hxy
  have hzA : z ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
  have hyz : y ≠ z := (mem_erase.mp hy).1
  have hxz : x ≠ z := fun e => hzA (e ▸ hx)
  have := h (insert z A) (insert_subset hz (hA.trans (erase_subset _ _))) x (mem_insert_of_mem hx) y
    (mem_of_mem_erase hy) (by rw [mem_insert]; exact fun h => h.elim hyz hyA) hxy
  rwa [erase_insert_of_ne hxz.symm, insert_comm] at this

/-- **(1.1)**, for the last point -/
theorem inc_last (hm : ∀ x ∈ V, x < m) (hmV : m ∉ V) (hf : Inc (insert m V) f) (h : a + 1 ≤ V.card) :
    avg V (a+1) f ≤ avg V a (fun A => f (insert m A)) := by
  have h1 := avg_pair h (fun A _ => f (insert m A))
  have h2 : (0:ℝ) < V.card - a := by
    have : (a:ℝ) + 1 ≤ V.card := by exact_mod_cast h
    linarith
  have h3 : avg V a (fun A => ∑ x ∈ V \ A, f (insert m A)) =
      (V.card - a) * avg V a (fun A => f (insert m A)) := by
    rw [← avg_mul_left]
    refine avg_congr fun A hA hAc => ?_
    rw [sum_const, card_sdiff_of_subset hA, hAc, nsmul_eq_mul, Nat.cast_sub (by omega)]
  have h4 : (a+1) * avg V (a+1) f ≤ avg V (a+1) (fun S => ∑ x ∈ S, f (insert m (S.erase x))) := by
    rw [← avg_mul_left]
    refine avg_mono fun S hS hSc => ?_
    have : ∑ x ∈ S, f S ≤ ∑ x ∈ S, f (insert m (S.erase x)) := sum_le_sum fun x hx =>
      hf S (hS.trans (subset_insert _ _)) x hx m (mem_insert_self _ _) (fun h => hmV (hS h)) (hm x (hS hx))
    rw [sum_const, hSc, nsmul_eq_mul] at this
    push_cast at this; exact this
  rw [h3] at h1
  have ha : (0:ℝ) < a + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ (mul_pos ha h2)
  calc ((a:ℝ)+1) * (V.card - a) * avg V (a+1) f = (a+1) * avg V (a+1) f * (V.card - a) := by ring
    _ ≤ avg V (a+1) (fun S => ∑ x ∈ S, f (insert m (S.erase x))) * (V.card - a) := by gcongr
    _ = _ := by rw [h1]; ring

/-- the degree is nondecreasing in the point -/
theorem deg_mono (hf : Inc V f) {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i < j) (h : a < V.card) :
    avg (V.erase i) a (fun A => f (insert i A)) ≤ avg (V.erase j) a (fun A => f (insert j A)) := by
  have hj' : j ∈ V.erase i := mem_erase.mpr ⟨hij.ne', hj⟩
  have hi' : i ∈ V.erase j := mem_erase.mpr ⟨hij.ne, hi⟩
  have hci : (V.erase i).card = V.card - 1 := card_erase_of_mem hi
  have hcj : (V.erase j).card = V.card - 1 := card_erase_of_mem hj
  have key : ∀ A ⊆ (V.erase i).erase j, f (insert i A) ≤ f (insert j A) := by
    intro A hA
    have h1 : i ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase (hA h))).1 rfl
    have h2 : j ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
    have h3 : A ⊆ V := hA.trans ((erase_subset _ _).trans (erase_subset _ _))
    have := hf (insert i A) (insert_subset hi h3) i (mem_insert_self _ _) j hj
      (by rw [mem_insert]; exact fun h => h.elim hij.ne' h2) hij
    rwa [erase_insert h1] at this
  rcases a with _ | a
  · simpa [avg_zero] using key ∅ (empty_subset _)
  · rw [avg_split hj' (by omega), avg_split hi' (by omega), hci, hcj, erase_right_comm]
    have e : avg ((V.erase j).erase i) a (fun A => f (insert i (insert j A))) =
        avg ((V.erase j).erase i) a (fun A => f (insert j (insert i A))) :=
      avg_congr fun A _ _ => by rw [insert_comm]
    rw [e]
    have h1 : ((a:ℝ)+1) / ((V.card - 1 : ℕ):ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < V.card - 1))]
      exact_mod_cast (by omega : a + 1 ≤ V.card - 1)
    have h2 : avg ((V.erase j).erase i) (a+1) (fun A => f (insert i A)) ≤
        avg ((V.erase j).erase i) (a+1) (fun A => f (insert j A)) :=
      avg_mono fun A hA _ => key A (by rwa [erase_right_comm])
    have h3 : 0 ≤ 1 - ((a:ℝ)+1) / ((V.card - 1 : ℕ):ℝ) := by linarith
    gcongr

/-- **(1.2)**: increasing functions are positively correlated -/
theorem association : ∀ (n : ℕ) (V : Finset ℕ), V.card = n → ∀ (a : ℕ) (f g : Finset ℕ → ℝ), a ≤ V.card →
    Inc V f → Inc V g → avg V a f * avg V a g ≤ avg V a (fun A => f A * g A) := by
  intro n
  induction n with
  | zero =>
    intro V hV a f g ha _ _
    have : a = V.card := by omega
    subst this; simp [avg_self]
  | succ n ih =>
    intro V hV a f g ha hf hg
    rcases a with _ | a
    · simp [avg_zero]
    rcases ha.eq_or_lt with h | h
    · rw [h]; simp [avg_self]
    have hne : V.Nonempty := card_pos.mp (by omega)
    set m := V.max' hne
    have hm : m ∈ V := max'_mem _ _
    have hm2 : ∀ x ∈ V.erase m, x < m := fun x hx =>
      lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hx)) (mem_erase.mp hx).1
    have hc : (V.erase m).card = n := by rw [card_erase_of_mem hm]; omega
    have h1 := ih (V.erase m) hc a _ _ (by omega) (hf.ins hm) (hg.ins hm)
    have h0 := ih (V.erase m) hc (a+1) f g (by omega) (hf.mono (erase_subset _ _)) (hg.mono (erase_subset _ _))
    have hf1 := inc_last (a := a) hm2 (notMem_erase _ _) (by rwa [insert_erase hm]) (by omega) (f := f)
    have hg1 := inc_last (a := a) hm2 (notMem_erase _ _) (by rwa [insert_erase hm]) (by omega) (f := g)
    rw [avg_split hm ha, avg_split hm ha, avg_split hm ha]
    have hq0 : 0 ≤ ((a:ℝ)+1) / V.card := by positivity
    have hq1 : ((a:ℝ)+1) / V.card ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < V.card))]
      exact_mod_cast ha
    set q := ((a:ℝ)+1) / V.card
    set F1 := avg (V.erase m) a (fun A => f (insert m A))
    set G1 := avg (V.erase m) a (fun A => g (insert m A))
    set F0 := avg (V.erase m) (a+1) f
    set G0 := avg (V.erase m) (a+1) g
    have k1 : q * (F1 * G1) ≤ q * avg (V.erase m) a (fun A => f (insert m A) * g (insert m A)) := by gcongr
    have k2 : (1-q) * (F0 * G0) ≤ (1-q) * avg (V.erase m) (a+1) (fun A => f A * g A) := by
      have : 0 ≤ 1 - q := by linarith
      gcongr
    have k3 : 0 ≤ q * (1-q) * ((F1 - F0) * (G1 - G0)) :=
      mul_nonneg (mul_nonneg hq0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
    nlinarith

end StarProofLastStretch
