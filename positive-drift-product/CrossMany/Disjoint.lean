module
public import CrossMany.Height
@[expose] public section
noncomputable section
open Real Finset
namespace CrossMany.Heights
variable {α : Type*} {r : ℕ} {S : Finset α} {b : Fin r → ℝ} {l H : ℝ}
    {D : Fin r → Finset α → ℤ}

def Feasible (S : Finset α) (D : Fin r → Finset α → ℤ) :=
  ∀ X : Fin r → Finset α, (∀ i, X i ⊆ S) →
    (∀ i j, i ≠ j → Disjoint (X i) (X j)) → ∑ i, D i (X i) ≤ 0

theorem disjoint_avg (b0 : ∀ i, 0 ≤ b i) (bs : ∑ i, b i ≤ 1) (h : Feasible S D) :
    ∑ i, avg S (b i) (fun X => D i X) ≤ 0 := by
  classical
  induction S using Finset.induction_on generalizing D with
  | empty =>
    simp only [avg_empty]
    exact_mod_cast (h (fun _ => ∅) (fun _ => empty_subset _) (by simp))
  | @insert x S hx ih =>
    let a := fun i => avg S (b i) (fun X => D i X)
    let c := fun i => avg S (b i) (fun X => D i (insert x X))
    have base : ∑ i, a i ≤ 0 :=
      ih (D := D) (fun X u d => h X (fun i => (u i).trans (subset_insert _ _)) d)
    have each (j : Fin r) : c j-a j ≤ -(∑ i, a i) := by
      let E := fun (i : Fin r) X => D i (if i = j then insert x X else X)
      have f : Feasible S E := by
        intro X sub dis
        apply h (fun i => if i = j then insert x (X i) else X i)
        · intro i
          split
          · exact insert_subset_insert _ (sub i)
          exact (sub i).trans (subset_insert _ _)
        intro i k ne
        have out (i) : x ∉ X i := fun u => hx (sub i u)
        split_ifs with a b
        · exact (ne (a.trans b.symm)).elim
        · exact disjoint_insert_left.mpr ⟨out k,dis i k ne⟩
        · exact disjoint_insert_right.mpr ⟨out i,dis i k ne⟩
        exact dis i k ne
      have g := ih f
      have eq : ∑ i, avg S (b i) (fun X => (E i X:ℝ)) =
          ∑ i, (a i+if j = i then c j-a j else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases v : j = i
        · subst i; simp [E,c]
        simp [E,v,Ne.symm v,a]
      rw [eq,sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)] at g
      linarith
    simp_rw [avg_insert hx]
    have e := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (b0 i)
    rw [← sum_mul] at e
    have v := e.trans (mul_le_of_le_one_left (neg_nonneg.mpr base) bs)
    trans ∑ i, (a i+b i*(c i-a i))
    · exact le_of_eq (sum_congr rfl fun i _ => by unfold mix a c; ring)
    rw [sum_add_distrib]
    linarith

variable [DecidableEq α]

theorem combined (b0 : ∀ i, 0 < b i) (b1 : ∀ i, b i < 1)
    (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l)
    (prod : ∏ i, (1+b i*(exp l-1)) ≤ exp l)
    (hs : ∀ i, Height S (D i)) (h : Feasible S D) :
    (∑ i, log (moment S (b i) l (D i))) +
      (∑ i, tent (width (b i) H) (deviation S (b i) l (D i)))/H^2 ≤ 0 := by
  have hp : 0 < H := by linarith
  have lp := (by positivity : 0 < 1/(2*H)).trans_le hl
  have pos (i) : 0 < 1+b i*(exp l-1) := by nlinarith [add_one_le_exp l,b0 i]
  have v := log_le_log (prod_pos (s := univ) fun i _ => pos i) prod
  rw [log_prod (fun i _ => (pos i).ne'),log_exp] at v
  have bs : ∑ i, gamma (b i) l ≤ 1 := by
    unfold gamma g
    rw [← sum_div,div_le_one lp]
    convert v using 1
    exact sum_congr rfl fun i _ => by unfold mix; ring_nf
  have u := disjoint_avg (fun i => (comp (b0 i) (b1 i) big hl).1) bs h
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos lp.le u)
  rw [sum_div,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => height (b0 i) (b1 i) big hl (hs i)

theorem strict (b0 : ∀ i, 0 < b i) (b1 : ∀ i, b i < 1)
    (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l)
    (prod : ∏ i, (1+b i*(exp l-1)) ≤ exp l)
    (hs : ∀ i, Height S (D i)) (h : Feasible S D)
    (small : ∀ i, deviation S (b i) l (D i) ≤ width (b i) H) :
    (∑ i, log (moment S (b i) l (D i))) ≤
      -((∑ i, deviation S (b i) l (D i))/H^2) := by
  have e (i) : tent (width (b i) H) (deviation S (b i) l (D i)) =
      deviation S (b i) l (D i) := by
    rw [tent,min_eq_left (by linarith [small i]),max_eq_right]
    exact sum_nonneg (fun X _ => mul_nonneg (mass_nn (b0 i).le (b1 i).le S X) (abs_nonneg _))
  have t := combined b0 b1 big hl prod hs h
  simp_rw [e] at t
  linarith

theorem product (b0 : ∀ i, 0 < b i) (b1 : ∀ i, b i < 1)
    (big : 3200 ≤ H) (hl : 1/(2*H) ≤ l)
    (prod : ∏ i, (1+b i*(exp l-1)) ≤ exp l)
    (hs : ∀ i, Height S (D i)) (h : Feasible S D) :
    ∏ i, moment S (b i) l (D i) ≤ 1 := by
  have p (i) := moment_pos (b0 i) (b1 i) S l (D i)
  rw [← log_le_log_iff (prod_pos fun i _ => p i) one_pos,
    log_prod (fun i _ => (p i).ne'),log_one]
  exact le_of_add_le_of_nonneg_left (combined b0 b1 big hl prod hs h)
    (div_nonneg (sum_nonneg fun _ _ => le_max_left _ _) (sq_nonneg _))
end CrossMany.Heights
