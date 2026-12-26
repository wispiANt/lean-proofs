module
public import CrossMany.Gaps
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}

def line (p : Fin r → ℝ) (θ ε : ℝ) (i : Fin r) := rates p θ i + 1/H r ε

def R (p : Fin r → ℝ) (G : Fin r → Family (n+1)) (a : Fin r → ℕ) (i : Fin r) :=
  rel (oddsVec p i) (G i) (a i)

structure Caps (p : Fin r → ℝ) (θ ε : ℝ) (t : ℕ) (G : Fin r → Family (n+1))
    (a : Fin r → ℕ) : Prop where
  wit : ∀ i, ∃ X ∈ G i, Thin (line p θ ε i) X ∧ X.card = a i
  cap : ∀ i, ∀ X ∈ G i, Thin (line p θ ε i) X → X.card ≤ a i
  rank : ∀ i, (a i:ℝ) < line p θ ε i * (n+1:ℕ)
  budget : ∑ i, a i ≤ n+1-t
  mass : ∀ i, R p G a i * (line p θ ε i-alpha p G i) +
    missing (G i) (oddsVec p i) (a i) / S (oddsVec p i) (n+1) (a i) *
      (line p θ ε i-a i/(n+1:ℕ)) ≤ line p θ ε i - freq p (n+1) a i
  pos : ∀ i, 0 < R p G a i
  upper : ∀ i, R p G a i ≤ H r ε
  lower : ∀ i, 1 ≤ R p G a i * (H r ε:ℝ)^(r-1)
  prod : 1 ≤ ∏ i, R p G a i
  prod_bound : (∏ i, R p G a i) ≤ (H r ε:ℝ)^r

theorem Obstruction.sparse (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (hx : Root p θ) (he : 0 < ε) (hd : ε ≤ drift p) :
    ∃ a, Caps p θ ε t G a := by
  have hH := (H_large hr he).1
  have H0 : (0:ℝ) < H r ε := by exact_mod_cast (show 0 < H r ε by omega)
  have hw (i) : 0 < oddsVec p i := odds_pos (hp i)
  have l0 (i) : 0 < line p θ ε i :=
    add_pos (rate_range (hp i) ⟨hx.1,hx.2.1⟩).1 (by positivity)
  have l1 : ∑ i, line p θ ε i ≤ 1 := by
    unfold line
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change B p θ + _ ≤ 1
    rw [mul_one_div]
    have hh := (root_gaps hr he hp hd hx).1
    rw [mul_div_assoc] at hh
    linarith [hh,show (0:ℝ) ≤ r/H r ε by positivity]
  have emp (i) : ∅ ∈ G i := by
    obtain ⟨X,hX⟩ := h.ne i
    exact h.down i X hX _ (empty_subset _)
  choose a wit cap using fun i => sparse_max (emp i) (l0 i)
  have rank (i) : (a i:ℝ) < line p θ ε i * (n+1:ℕ) := by
    obtain ⟨X,_,ht,eq⟩ := wit i
    rw [← eq]
    exact thin_rank ht
  have bu : ∑ i, a i ≤ n+1-t := by
    choose X x t e using wit
    simp_rw [← e]
    exact thin_budget h.right h.union X x _ l1 t
  have pos (i) : 0 < R p G a i := div_pos (h.pos hp i) (S_pos (hw i) _ _)
  have lb : 1 ≤ ∏ i, R p G a i := by
    unfold R rel
    rw [prod_div_distrib,one_le_div (prod_pos fun i _ => S_pos (hw i) _ _)]
    exact h.dom.balls hw (by omega) (h.size.trans (by omega)) _ bu
  have mass (i) : R p G a i * (line p θ ε i-alpha p G i) +
      missing (G i) (oddsVec p i) (a i) / S (oddsVec p i) (n+1) (a i) *
        (line p θ ε i-a i/(n+1:ℕ)) ≤ line p θ ε i - freq p (n+1) a i := by
    unfold R rel
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ (S_pos (hw i) _ _),
      mul_comm (line p θ ε i - _)]
    exact shadow (hw i) (h.right i) Fin.le_last (cap i) (Nat.succ_pos n) (rank i).le
      (le_of_eq (div_mul_cancel₀ _ (h.pos hp i).ne').symm)
  have ub (i) : R p G a i ≤ H r ε := by
    have z0 : 0 ≤ freq p (n+1) a i := z_nonneg (hw i) _ _
    have m0 := mul_nonneg (div_nonneg (missing_nonneg (G i) (hw i) (a i))
      (S_pos (hw i) (n+1) (a i)).le) (sub_nonneg.mpr
        ((div_le_iff₀ (by positivity : (0:ℝ) < (n+1:ℕ))).mpr (rank i).le))
    have l := h.last_le hr hp hx i
    have u := (single_le_sum (fun j _ => (l0 j).le) (mem_univ i)).trans l1
    have b : R p G a i*(1/H r ε) ≤ 1 := by
      have s : 1/(H r ε:ℝ) ≤ line p θ ε i - alpha p G i := by unfold line; linarith
      linarith only [mul_le_mul_of_nonneg_left s (pos i).le,mass i,m0,z0,u]
    rwa [mul_one_div,div_le_iff₀ H0,one_mul] at b
  have ubp (J : Finset (Fin r)) : ∏ j ∈ J, R p G a j ≤ (H r ε:ℝ)^J.card := by
    simpa using prod_le_prod₀ (s := J) (fun j _ => (pos j).le) (fun j _ => ub j)
  refine ⟨a,wit,cap,rank,bu,mass,pos,ub,?_,lb,by simpa using ubp univ⟩
  intro i
  rw [← mul_prod_erase _ _ (mem_univ i)] at lb
  have b := ubp (univ.erase i)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at b
  exact lb.trans (mul_le_mul_of_nonneg_left b (pos i).le)
end CrossMany
