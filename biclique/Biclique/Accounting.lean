module
public import Biclique.Cases
@[expose] public section
namespace Biclique
open Finset
open scoped Classical
/-- Compress the three nonexceptional first-side cases to one surplus. -/
theorem left_margin {r s h u : ℤ}
    (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hu : 0 ≤ u)
    (cases : s+1 ≤ h ∨ (h+1 ≤ s ∧ 9*r*(s-h) ≤ u) ∨ (h = s ∧ r-4*s ≤ u)) :
    4*r*s+r ≤ 2*(2*h*(r-4*s)+u) := by
  have rs : 100*s ≤ r := by nlinarith
  rcases cases with more | ⟨less, gain⟩ | ⟨eq, gain⟩
  · nlinarith [mul_nonneg (show 0 ≤ h-(s+1) by omega) (show 0 ≤ r-4*s by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ s-h-1 by omega) (show 0 ≤ r by omega),
      mul_nonneg (show 0 ≤ s-h by omega) (show 0 ≤ s by omega)]
  · subst h
    nlinarith

theorem left_surplus {r s h u M d L : ℤ}
    (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M)
    (hd : d ≤ 3*r) (hu : 0 ≤ u)
    (cases : s+1 ≤ h ∨ (h+1 ≤ s ∧ 9*r*(s-h) ≤ u) ∨ (h = s ∧ r-4*s ≤ u))
    (count : (2*h*(r-4*s)+u)*M ≤ L+2*d) :
    2*(r*s*M+r) ≤ L := by
  have r1 : 1 ≤ r := by nlinarith
  have m16 : 16 ≤ M := by nlinarith
  have p := mul_le_mul_of_nonneg_right (left_margin hs hr hu cases) (show 0 ≤ M by omega)
  linarith [mul_le_mul_of_nonneg_left m16 (show 0 ≤ r by omega)]

/-- v counts boards outside both charged sets contributing at least M-4r
touched rows each. For repeated boards at d=r the input 7s also suffices. -/
theorem right_surplus {r s d v M P : ℤ}
    (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M)
    (hd : d ≤ 3*r) (hv : 0 ≤ v)
    (cases : r+1 ≤ d ∨ (d+1 ≤ r ∧ 7*s*(r-d) ≤ v) ∨ (d = r ∧ 7*s-1 ≤ v))
    (count : 2*d*(s*M-4*r)+v*(M-4*r) ≤ P) :
    2*(r*s*M+4*r) ≤ P := by
  have r1 : 1 ≤ r := by nlinarith
  have m8 : 8*r ≤ M := by nlinarith
  have gain : 4*r*s+2 ≤ 4*d*s+v := by
    rcases cases with more | ⟨less, gain⟩ | ⟨eq, gain⟩
    · nlinarith [mul_nonneg (show 0 ≤ d-r-1 by omega) (show 0 ≤ s by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ r-d-1 by omega) (show 0 ≤ s by omega)]
    · subst d
      linarith
  have p := mul_le_mul_of_nonneg_right gain (show 0 ≤ M by omega)
  nlinarith [mul_le_mul_of_nonneg_left m8 hv,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ r by omega)]

/-- Even allowing a cover of 2k−1 forces both exceptional configurations,
provided the stated alternative charge inequalities have been derived. -/
theorem force_tight {k r L P : ℤ} {leftTight rightTight : Prop}
    (hr : 1 ≤ r) (budget : L+P ≤ 2*(2*k-1))
    (left : (leftTight ∧ 2*k-6*r ≤ L) ∨ 2*(k+r) ≤ L)
    (right : (rightTight ∧ 2*k ≤ P) ∨ 2*(k+4*r) ≤ P) :
    leftTight ∧ rightTight := by
  rcases left with ⟨hl,cl⟩ | cl <;> rcases right with ⟨hp,cp⟩ | cp
  · exact ⟨hl,hp⟩
  all_goals omega

variable {B : Type} [Fintype B] {r s M n d : ℕ} {X Y : Family B}
variable {S : Finset (Cell B r s M)}

theorem cap {t a b m : ℕ} (ha : 1 ≤ a) (hb : 100*a^2 ≤ b) (hm : 1 ≤ m)
    (cost : t*((b-4*a)*m) ≤ 2*b*a*m) : t ≤ 3*a := by
  have h : 100*a ≤ b := by nlinarith
  rw [← mul_assoc] at cost
  have g := Nat.le_of_mul_le_mul_right cost hm
  by_contra! bad
  nlinarith [Nat.mul_le_mul_right (b-4*a) bad, Nat.sub_add_cancel (show 4*a ≤ b by omega)]

theorem heavy_full (ok : LeftOK X S) :
    r*s*M ≤ (onSet (rows S) (heavy S)).card := by
  have hc := ok.1
  conv => lhs; rw [mul_comm r s,mul_assoc,← hc]
  apply progression_row_count
  intro v hv
  simpa [ok.2.2 v hv] using block_count S v

theorem dense_full (ok : RightOK S) : progression_mass S (dense S) = r*s*M := by
  unfold progression_mass
  rw [sum_congr rfl (g := fun _ => s*M) (fun i hi => ok.2.2 i hi),sum_const,
    smul_eq_mul,ok.1,mul_assoc]

/-- The two demands share the touched rows outside heavy boards equally.
We debit two units per dense row before computing the final intersection exactly. -/
theorem tight (h : Loom X Y r s n d) (hd : 0 < d) (hn : 10*d ≤ n)
    (sp : Spread X s) (ht : LeftTest X S) (hg : RightTest Y S)
    (hs : 1 ≤ s) (hr : 100*s^2 ≤ r) (hm : 100*r^2 ≤ M)
    (bad : S.card < 2*(r*s*M)-1) : LeftOK X S ∧ RightOK S := by
  have hb : S.card ≤ 2*r*s*M := by rw [← mul_assoc,← mul_assoc] at bad; omega
  have rp : 1 ≤ r := by nlinarith
  have mp : 1 ≤ M := by nlinarith
  have ha : 100*r^2 ≤ s*M := hm.trans (Nat.le_mul_of_pos_left _ hs)
  let T := rows S
  let F := onSet T (heavy S)
  let O := T \ F
  let D := dense S
  let G := many S \ (heavy S ∪ boards D)
  let A := (inactive S ∪ heavy S)ᶜ
  have budget : T.card + progression_mass S D ≤ S.card + D.card :=
    (cost_bound S D).trans (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  have t : T.card ≤ S.card := by
    simpa [progression_mass,T] using cost_bound S ∅
  have ft : F ⊆ T := filter_subset _ _
  have eq : O.card + F.card = T.card := card_sdiff_add_card_eq_card ft
  have hf : (heavy S).card ≤ 3*s :=
    cap hs hr mp ((heavy_count S).trans ((card_le_card ft).trans (t.trans hb)))
  have dc : D.card*(s*M-4*r) ≤ progression_mass S D := dense_count S
  have md : progression_mass S D ≤ S.card :=
    (sum_le_sum_of_subset (subset_univ _)).trans_eq (by
      refine Eq.trans (sum_congr rfl ?_) (fiber_card S)
      intro w _; congr 1; ext; simp [picked])
  have dd : D.card ≤ 3*r := cap rp ha (m := 1) le_rfl (by
    rw [mul_one,mul_one]; exact dc.trans (md.trans (by linarith)))
  have ao : A.card*M ≤ O.card := active_count S
  have go : G.card*(M-4*r) ≤ O.card := by
    refine (many_count S (heavy S ∪ boards D)).trans (card_le_card ?_)
    intro w hw
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨hw,fun m => (mem_sdiff.mp hw').2 (mem_union_left _ (mem_filter.mp m).2)⟩
  let L : ℤ := 2*F.card + (O.card : ℤ) - 2*D.card
  let P : ℤ := 2*(progression_mass S D : ℤ) + O.card
  have rr : 4*s ≤ r := by nlinarith only [hs,hr,rp,hm,ha]
  have mm : 4*r ≤ M := by nlinarith only [hs,hr,rp,hm,ha]
  have aa : 4*r ≤ s*M := by nlinarith only [hs,hr,rp,hm,ha]
  apply force_tight (k := (r:ℤ)*s*M) (r := r) (L := L) (P := P) (by omega)
  · have k : (S.card : ℤ) ≤ 2*((r:ℤ)*s*M)-1 := by
      have e : S.card + 1 ≤ 2*(r*s*M) := by omega
      have j : (S.card : ℤ)+1 ≤ 2*((r:ℤ)*s*M) := by exact_mod_cast e
      omega
    unfold L P; omega
  · rcases progression_left_cases h.left hd hn sp ht hb hs hr hm with ok|cases
    · have f : r*s*M ≤ F.card := heavy_full ok
      exact .inl ⟨ok,by have j := Int.ofNat_le.mpr f; push_cast at j; unfold L; omega⟩
    right
    apply left_surplus (h := (heavy S).card) (u := A.card) (d := D.card)
      (by omega) (by exact_mod_cast hr) (by exact_mod_cast hm) (by omega) (by omega)
    · rcases cases with a|⟨a,b⟩|⟨a,b⟩
      · exact .inl (by exact_mod_cast a)
      · right; left; refine ⟨by exact_mod_cast a,?_⟩
        rw [← Nat.cast_sub (show (heavy S).card ≤ s by omega)]
        exact_mod_cast b
      · right; right; refine ⟨by exact_mod_cast a,?_⟩
        change r-4*s ≤ A.card at b; omega
    · have f : (heavy S).card*((r-4*s)*M) ≤ F.card := heavy_count S
      unfold L
      rw [show (r:ℤ)-4*s = ↑(r-4*s : ℕ) by rw [Nat.cast_sub rr]; push_cast; rfl]
      have g : (2*(heavy S).card*(r-4*s)+A.card)*M ≤ 2*F.card+O.card := by linarith
      have j := Int.ofNat_le.mpr g
      rw [Nat.cast_mul, Nat.cast_add,Nat.cast_mul,Nat.cast_sub rr] at j; push_cast at j
      rw [Nat.cast_sub rr]; push_cast; linarith only [j]
  · rcases right_cases h.right hd hn hg hb hs hr hm hf with ok|cases
    · have f : progression_mass S D = r*s*M := dense_full ok
      exact .inl ⟨ok,by unfold P; rw [f]; push_cast; omega⟩
    right
    apply right_surplus (d := D.card) (v := G.card)
      (by omega) (by exact_mod_cast hr) (by exact_mod_cast hm) (by omega) (by omega)
    · rcases cases with a|⟨a,b⟩|⟨a,b⟩
      · exact .inl (by exact_mod_cast a)
      · right; left; refine ⟨by exact_mod_cast a,?_⟩
        rw [← Nat.cast_sub (show D.card ≤ r by exact Nat.le_of_succ_le a)]
        exact_mod_cast b
      · right; right; refine ⟨by exact_mod_cast a,?_⟩
        change 7*s-1 ≤ G.card at b; omega
    · have j := Int.ofNat_le.mpr dc
      have l := Int.ofNat_le.mpr go
      rw [Nat.cast_mul,Nat.cast_sub aa] at j
      rw [Nat.cast_mul,Nat.cast_sub mm] at l
      push_cast at j l
      unfold P; linarith
end Biclique
