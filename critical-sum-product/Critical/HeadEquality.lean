module
public import Critical.ZeroLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

theorem rigid_level (hp : Parameters p) (b : Admissible p 1 P) (m : root P = M p 1)
    (D : Fin r → Family k) (c : Cross 1 (fun i => dual (D i))) (l : P k ≤ indicator D) :
    P k = indicator D := by
  have e : 0 < root P := m.symm ▸ ((G_pos p).trans_le (G_le_M hp 1))
  have o (i) : 0 < P 0 i ∅ := e.trans_le (Cert.prod_coord (x := fun m => P 0 m ∅)
    (fun m => b.cube.1 0 m ∅) (fun m => b.cube.2 0 m ∅) i)
  let Q := fromLevel p (indicator D)
  have q := from_consistent p (indicator D)
  have y : Q k = indicator D := at_level _ _
  have h := Consistent.earlier hp q b.law (Nat.zero_le k) (show P k ≤ Q k by rwa [y])
  have u : root Q ≤ root P := by
    have j := (score_le_Mn hp c).trans (Mn_le_M hp 1 k)
    rw [m,root]
    simp only [CrossMany.score,← mass_dual (p _),dual_dual] at j
    simpa only [Q,indicator_base q y] using j
  funext i A
  apply (l i A).eq_or_lt.resolve_right
  intro w
  have g : P 0 i ∅ < Q 0 i ∅ := by
    rw [b.law.base k i,show Q 0 i ∅ = avg (p i) (Q k i) from q.base k i,y]
    exact sum_lt_sum (fun X _ => mul_le_mul_of_nonneg_left (l i X) (wt_pos (hp.omit i) k X.card).le)
      ⟨A,mem_univ _,mul_lt_mul_of_pos_left w (wt_pos (hp.omit i) k A.card)⟩
  apply u.not_gt
  unfold root
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => Q 0 j ∅) (mem_univ i)]
  exact mul_lt_mul_of_pos_of_nonneg' g (prod_le_prod₀ (fun j _ => (o j).le)
    (fun j _ => h j ∅)) (prod_pos fun j _ => o j) ((o i).trans g).le

theorem level_eq (hp : Parameters p) (ne : i ≠ j) (b : Admissible p 1 P) (m : root P = M p 1)
    (s : Small α ε) (h : Estimates α ε η p i j P k) (l : 1-p i ≤ 1/2)
    (v : 0 ≤ η) (u : η ≤ 1) (f : lossF (1-p i) (P k) i j = 0)
    (d : emptyLoss (One.rest i j) (P k) = 0) :
    P k = indicator (roundedTuple i j (P k i)) := by
  have V (X) : P k i X ∈ Set.Icc (0:ℝ) 1 := ⟨b.cube.1 k i X,b.cube.2 k i X⟩
  have H := (mul_le_mul_of_nonneg_left (lossV_le (hp.omit i) s V) s.bp.le).trans
    (h.cost_bound s hp)
  rw [f,d,mul_zero,add_zero,mul_zero] at H
  have Y := nonpos_of_mul_nonpos_right H s.bp
  have T := pow_pos (hp.omit i).1 k
  have J (A) : P k i A = bit (P k i) A := by
    have g := nonpos_of_mul_nonpos_right ((minority_atom (hp.omit i).1 l V A).trans Y) T
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp ((rounded_error ((b.order k).1 i) V A).trans
      (by linarith)))).symm
  have R (A) : deficit (P k) i j A = 0 := by
    have g := h.deficit_floor s b A
    rw [d,mul_zero,add_zero] at g
    exact le_antisymm ((le_max_left _ _).trans (nonpos_of_mul_nonpos_right
      ((deficit_atom hp l (P k) j A).trans f.le) T)) g
  apply rigid_level hp b m _ (roundedTuple_cross ne ((b.order k).1 i))
  intro a A
  by_cases w : a = i
  · subst a; simpa [indicator,roundedTuple,bit] using (J A).le
  by_cases y : a = j
  · subst a
    have g := R Aᶜ
    rw [deficit,compl_compl,J] at g
    simp only [indicator,roundedTuple,ite_eq_right w,ite_true,One.partner,mem_dual,mem_compl]
    unfold bit at g
    split_ifs at * <;> linarith
  have a' : a ∈ One.rest i j := by simp [One.rest,w,y]
  simp only [indicator,roundedTuple,ite_eq_right w,ite_eq_right y,mem_powerset]
  split_ifs with z
  · exact b.cube.2 _ _ _
  rw [Finset.not_subset] at z
  obtain ⟨x,ax,bx⟩ := z
  have g := cell_charge hp b s h l v u x (by simpa using bx) a a'
  rw [f,d,add_zero,mul_zero] at g
  exact ((b.order k).1 a (singleton_subset_iff.mpr ax)).trans (nonpos_of_mul_nonpos_right g T)
end Critical.TwoRow
