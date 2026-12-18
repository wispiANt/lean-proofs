module

public import EF.WeightedResidue

@[expose] public section
open Finset
noncomputable section
namespace EF.Weighted
variable {r n t : ℕ} {q : ℝ}

theorem D_pos (hq : 0 < q) (r n t : ℕ) : 0 < D q r n t :=
  (single_pos hq).trans_le (below (Nat.zero_le _))

theorem divisible_bound (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : 1 ≤ q)
    (hm : r ∣ n-t) : M q r n t ≤ D q r n t ^ r := by
  obtain ⟨l,hl⟩ := exists_peak (n-t) (score q r n t)
  obtain ⟨a,ha,e⟩ := (classify hr ht hn hw hl).resolve_left (fun h => h.2.1 hm)
  have le : r*a ≤ n-t := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp (peak_iff.mp ha).1
  exact ((peak_iff.mp hl).2.trans_eq (by rw [e,eq_score hr hn le,(mem_filter.mp ha).2]))

theorem diagonal_divisible (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : 1 ≤ q)
    (hm : r ∣ n-t) (hc : Goal q r n t) : Diagonal q r n t := by
  intro G _ _ h
  have hq : 0 < q := by linarith
  have hp : 0 < r := by omega
  have eq : N q (fun _ : Fin r => G) = weight q G ^ r := by simp [N]
  have le := upper hq hp hc h
  have hmax := divisible_bound hr ht hn hw hm
  constructor
  · rw [eq] at le
    exact le_of_not_gt fun hh =>
      (pow_lt_pow_left₀ hh (D_pos hq _ _ _).le hp.ne').not_ge (le.trans hmax)
  intro hg
  have big := hmax.trans_eq (by rw [eq,hg] : D q r n t ^ r = N q (fun _ : Fin r => G))
  obtain ⟨_,l,hl,_,hb⟩ := exact_cover hq hp big (all_cover hq hc h big)
  obtain ⟨a,ha,hs⟩ := constant_block hp hn hl hb
  have hv := hs.weight (w := q)
  rw [dual_dual,hg] at hv
  refine ⟨a,ha,hv.symm,?_⟩
  obtain ⟨C,hC,he⟩ := hs
  exact ⟨C,hC,by simpa using congrArg dual he⟩

theorem single_of_goal (hr : 3 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n) (hw : 1 ≤ q)
    (hc : ∀ m ≥ t, Goal q r m t) (F : Family n) (hf : Cross t (fun _ : Fin r => F)) :
    weight q (dual F) ≤ D q r n t ∧ (weight q (dual F) = D q r n t ↔
      ∃ a, r*a ≤ n-t ∧ single q r n t a = D q r n t ∧ Shape r t a F) := by
  have hq : 0 < q := by linarith
  have diag := diagonal_of_divisible hw hr ht (fun m hm hd =>
    diagonal_divisible hr ht hm hw hd (hc m hm)) hn
  let E := down (dual F)
  have hu : UnionBound (n-t) (fun _ : Fin r => E) := ((cross_iff hn _).mp hf).downward
  obtain ⟨G,hg,hs⟩ := shift_exists (fun _ : Fin r => E)
  obtain ⟨H,hH⟩ := hg.constant
  obtain ⟨hc',hd,he⟩ := hg.invariants hu (fun _ => down_closed _) q
  rw [show G = (fun _ => H) from funext hH] at hc'
  simp only [hH] at hd he hs
  let i : Fin r := ⟨0,by omega⟩
  obtain ⟨hle,heq⟩ := diag H (hd i) (hs i) hc'
  have sub : dual F ⊆ E := down_contains _
  have le := mono hq sub
  have hh := he i
  refine ⟨le.trans (hh.symm.trans_le hle),?_,?_⟩
  · intro eq
    have eF := rigid hq sub (hh.symm.trans_le (hle.trans_eq eq.symm))
    obtain ⟨a,ha,hval,C,hC,he'⟩ := heq (hle.antisymm (eq.ge.trans (le.trans_eq hh.symm)))
    have sum : n-C.card + (∑ _ : Fin r, a) = n-t := by
      simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    obtain ⟨V,hv,hball⟩ := hg.recover hr hu (fun _ => down_closed _) (by omega) sum
      (fun j => (hH j).trans he')
    refine ⟨a,ha,hval,V,hv.trans hC,?_⟩
    rw [← dual_dual F,eF,hball i,← dual_omissions,dual_dual]
  rintro ⟨a,_,hv,hsh⟩
  exact (hsh.weight q).trans hv
end EF.Weighted
