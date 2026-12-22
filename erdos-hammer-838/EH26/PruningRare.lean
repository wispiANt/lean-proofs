module

public import EH26.PruningBins

/-! Conditional estimates for an arbitrary finite path law and
a bounded code that recovers the visible key given the history. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open scoped Classical
variable {X J : Type} {k d i b : Nat} {s : Laws.Source X k d}

theorem history_pos (i : Nat) {x : X} (hx : Occurs s.L x) :
    0 < history s i x (fun _ => 1) := by
  obtain ⟨v,h⟩ := hx
  have u := at_atom h (fun y => if s.hist i y = s.hist i x then 1 else 0)
    (by intro; split <;> grind)
  simp only [if_true,Rat.mul_one] at u
  unfold history
  have := s.L.positive _ h
  grind

theorem integrated (i : Nat) (f : X → Rat) {c : Rat}
    (bound : ∀ x, Occurs s.L x →
      history s i x f ≤ history s i x (fun _ => 1)*c) :
    s.L.mean f ≤ c := by
  let h (x : X) := history s i x (fun _ => 1)
  let r (x y : X) := (h x)⁻¹ * (if s.hist i y = s.hist i x then f y else 0)
  have row : s.L.mean (fun x => s.L.mean (r x)) ≤ c := by
    rw [← s.L.constant c]
    apply mono
    intro x hx
    have u := Rat.inv_pos.mpr (history_pos i hx)
    have z := Rat.mul_le_mul_of_nonneg_left (bound _ hx) (Rat.le_of_lt u)
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt (history_pos i hx)),Rat.one_mul] at z
    unfold r
    rw [Law.scale]
    exact z
  rw [exchange] at row
  apply Rat.le_trans _ row
  apply mono
  intro y hy
  have q : s.L.mean (fun x => r x y) =
      s.L.mean (fun x => ((h y)⁻¹ * f y) * (if s.hist i x = s.hist i y then 1 else 0)) := by
    apply congr_mean
    intro x _
    unfold r h history
    by_cases e : s.hist i x = s.hist i y
    · simp only [e,if_true,Rat.mul_one]
    rw [if_neg (Ne.symm e),if_neg e,Rat.mul_zero,Rat.mul_zero]
  rw [q,Law.scale]
  change _ ≤ (h y)⁻¹*f y*h y
  rw [Rat.mul_comm _ (f y),Rat.mul_assoc,Rat.inv_mul_cancel _
    (Rat.ne_of_gt (show 0 < h y from history_pos i hy)),Rat.mul_one]
  exact Rat.le_refl

def rare (s : Laws.Source X k d) (i b : Nat) (x : X) :=
  decide (¬ history s i x (fun _ => 1) ≤ restricted s i b x (fun _ => 1)*((d^5:Nat):Rat))

theorem rare_bound (hd : 0 < d) (keys : List J) (f : X → J)
    (cover : ∀ x, Occurs s.L x → f x ∈ keys)
    (read : ∀ x, Occurs s.L x → ∀ y, Occurs s.L y →
      s.hist i x = s.hist i y → f x = f y → visible s i b x = visible s i b y) :
    charge s.L (rare s i b) ≤ (keys.length:Rat) * ((d^5:Nat):Rat)⁻¹ := by
  let hit (j : J) (x : X) := rare s i b x && decide (f x = j)
  rw [charge,← total_const]
  apply union_mean _ _ hit
  · intro x hx e
    exact ⟨_,cover _ hx,by simp [hit,e]⟩
  intro j _
  apply integrated i
  intro x hx
  by_cases e : ∃ y, Occurs s.L y ∧ s.hist i y = s.hist i x ∧ hit j y
  · obtain ⟨y,hy,a,q⟩ := e
    have l : history s i y (fun _ => 1) = history s i x (fun _ => 1) := by
      unfold history
      rw [a]
    obtain ⟨r,u⟩ := Bool.and_eq_true_iff.mp q
    have v := Rat.le_of_lt (Rat.not_le.mp (of_decide_eq_true r))
    rw [l] at v
    apply Rat.le_trans (b:=restricted s i b y (fun _ => 1))
    · apply mono
      intro z hz
      have t : s.hist i z = s.hist i x → hit j z → visible s i b z = visible s i b y := by
        intro g w
        exact read z hz y hy (g.trans a.symm)
          ((of_decide_eq_true (Bool.and_eq_true_iff.mp w).2).trans (of_decide_eq_true u).symm)
      simp only [flag]
      by_cases g : s.hist i z = s.hist i x
      · rw [if_pos g]
        by_cases w : hit j z
        · rw [if_pos w,if_pos (t g w)]; exact Rat.le_refl
        rw [if_neg w]; split <;> decide
      rw [if_neg g]; split <;> decide
    have p := Rat.natCast_pos.mpr (Nat.pow_pos (n:=5) hd)
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt p),Rat.mul_one]
    exact v
  apply Rat.le_trans (b:=0)
  · unfold history
    conv => rhs; rw [← s.L.constant 0]
    apply mono
    intro y hy
    have t (a : s.hist i y = s.hist i x) (q : hit j y) := e ⟨_,hy,a,q⟩
    simp only [flag]
    split
    · rename_i g; rw [if_neg (t g)]; exact Rat.le_refl
    exact Rat.le_refl
  exact Rat.mul_nonneg (Rat.le_of_lt (history_pos i hx))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos hd))))

end EH26.Dense
