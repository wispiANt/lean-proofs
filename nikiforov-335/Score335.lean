module

public import Relabel335
public import Odd335

@[expose] public section

/-! Odd case. Complete the square in the limiting loss. The off-diagonal
sum runs over ordered pairs, so that each unordered pair contributes twice. -/
noncomputable section
namespace Trees335.Odd
open Matrix Classical
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Express the limiting trace loss using an integer-scaled score. -/
theorem score_identity (P : Matrix I I ℝ) (l z : ℤ) (t : ℝ)
    (u f : I → ℤ) (H : I → I → ℤ)
    (symm : P.IsSymm)
    (diag : ∀ i, P i i = (u i : ℝ) + 4/3 * (f i : ℝ) - t)
    (off : ∀ i j, i ≠ j → P i j = (H i j : ℝ) + 4/3*(f i : ℝ)*(f j : ℝ))
    (mass : ((∑ i, u i : ℤ) : ℝ) + ((∑ i, f i : ℤ) : ℝ) + (z:ℝ) =
        Fintype.card I * t + ((l:ℝ)+t)/4) :
    (P^2).trace + 4*P.trace^2 =
      Fintype.card I * t*(1-t) - (1-2*t)^2/16 + (score l z u f H : ℝ)/144 := by
  have row (i : I) :
      (P^2) i i = (P i i)^2 + ((∑ j, cross f H i j : ℤ) : ℝ)/144 := by
    have e (j : I) : P i j * P j i =
        (if i = j then (P i i)^2 else 0) + (cross f H i j : ℝ)/144 := by
      by_cases ne : i = j
      · subst j; simp [cross,sq]
      rw [symm.apply i j, off i j ne]
      simp only [cross,ne,ite_false]
      push_cast
      ring
    rw [sq,Matrix.mul_apply]
    simp_rw [e]
    rw [Finset.sum_add_distrib,← Finset.sum_div,Int.cast_sum]
    simp
  have diagSq (i : I) :
      (P i i)^2 = (high (u i) (f i) : ℝ)/144 + (1-2*t) * P i i + t*(1-t) := by
    rw [diag]
    unfold high
    push_cast
    ring
  have sqs : (P^2).trace = ((∑ i, high (u i) (f i) : ℤ) : ℝ)/144 +
      (1-2*t)*P.trace + Fintype.card I*t*(1-t) +
      ((∑ i, ∑ j, cross f H i j : ℤ) : ℝ)/144 := by
    simp only [Matrix.trace,diag_apply,row,diagSq,Finset.sum_add_distrib,← Finset.sum_div,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Int.cast_sum]
    ring
  have tr : P.trace = ((l:ℝ)+t)/4 - (z:ℝ) + ((∑ i, f i : ℤ) : ℝ)/3 := by
    simp only [Matrix.trace,diag_apply,diag,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Int.cast_sum]
    simp only [Int.cast_sum] at mass
    linarith
  rw [sqs,tr]
  unfold score
  push_cast
  ring

/-- Any exact configuration with the prescribed direct count, diagonal offsets
and no shared high-high links realizes the integer minimum. -/
theorem score_winner (l : ℤ) (u f : I → ℤ) (H : I → I → ℤ)
    (hf : ∀ i, f i = 0 ∨ f i = 1)
    (count : (∑ i, f i) = best l)
    (shape : ∀ i, (f i = 0 ∧ (u i = 0 ∨ u i = 1)) ∨ (f i = 1 ∧ u i = -1))
    (empty : ∀ i j, H i j = 0) :
    score l (best l) u f H = envelope l (best l) (best l) := by
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => (high_min (u i) (f i) (hf i)).2.mpr (shape i))
  rw [← Finset.mul_sum] at sum
  have off := (cross_bound f H hf (fun i j => (empty i j).symm.le)).2.mpr
    (fun i j _ => empty i j)
  unfold score envelope
  rw [sum, ← off,count]
  ring

/-- The fractional part of the high squared target. -/
def frac (s m : ℕ) : ℝ := 4*((m:ℝ)/(4*s+1)) - q s m

theorem frac_eq (s m : ℕ) : frac s m = ((4*m % (4*s+1) : ℕ) : ℝ) / (4*s+1) := by
  have h : ((4*m % (4*s+1) : ℕ) : ℝ) + (4*(s:ℝ)+1) * (q s m : ℝ) = 4*m := by
    unfold q
    exact_mod_cast Nat.mod_add_div (4*m) (4*s+1)
  unfold frac
  have hd : 0 < (4*(s:ℝ)+1) := by positivity
  field_simp
  linarith

theorem degree_mass (s m d : ℕ) (w : Fin s → ℕ) (f : Fin s → ℤ)
    (total : (∑ i, f i) + (d : ℤ) + ((∑ i, w i : ℕ) : ℤ) = (m:ℤ)) :
    ((∑ i, ((w i : ℤ) - q s m) : ℤ) : ℝ) + ((∑ i, f i : ℤ) : ℝ) +
      (((d:ℤ) - a s m : ℤ) : ℝ) = Fintype.card (Fin s) * frac s m +
      (((ell s m : ℤ) : ℝ) + frac s m)/4 := by
  have decomp : (q s m : ℝ) = 4 * (a s m : ℝ) + (ell s m : ℝ) := by
    unfold a ell
    exact_mod_cast (Nat.div_add_mod (q s m) 4).symm
  have mass := congrArg (Int.cast : ℤ → ℝ) total
  have ratio : (4*(s:ℝ)+1) * ((m:ℝ)/(4*s+1)) = m := by
    have hd : 0 < (4*(s:ℝ)+1) := by positivity
    field_simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fin]
  unfold frac
  push_cast at *
  linarith

/-- Write the high Schur limit using integer offsets and a real fractional part. -/
def baseMatrix (t : ℝ) (u : I → ℤ) (H : I → I → ℤ) : Matrix I I ℝ :=
  Matrix.of fun i j => if i = j then (u i : ℝ) - t else (H i j : ℝ)

theorem score_shift (l z : ℤ) (t : ℝ) (u f : I → ℤ) (H : I → I → ℤ)
    (g : I → ℝ) (d : ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1)
    (symm : ∀ i j, H i j = H j i)
    (mass : ((∑ i, u i : ℤ) : ℝ) + ((∑ i, f i : ℤ) : ℝ) + (z:ℝ) =
        Fintype.card I * t + ((l:ℝ)+t)/4) :
    let P := shifted (baseMatrix t u H) (fun i => (f i : ℝ)) g d 0 0
    (P^2).trace + 4*P.trace^2 =
      Fintype.card I * t*(1-t) - (1-2*t)^2/16 + (score l z u f H : ℝ)/144 := by
  intro P
  refine score_identity P l z t u f H ?_ ?_ ?_ mass
  · ext i j
    unfold P
    rw [shifted_zero]
    by_cases h : i = j
    · subst j; rfl
    simp [baseMatrix,h,Ne.symm h,symm j i]
    ring
  · intro i
    unfold P
    rw [shifted_zero]
    rcases hf i with e|e <;> simp [baseMatrix,e]; ring
  · intro i j ne
    unfold P
    rw [shifted_zero]
    simp [baseMatrix,ne]

open SimpleGraph
variable {s m : ℕ} {V : Type} [Fintype V] {C : Set V}
    (x : Option (Fin s) ≃ C) (G : SimpleGraph V)

def highOffset (m : ℕ) (i : Fin s) : ℤ := (outside C G (x (some i)) : ℤ) - q s m
def centerOffset (m : ℕ) : ℤ := (outside C G (x none) : ℤ) - a s m
def lowOffset (m : ℕ) : ℝ := (centerOffset x G m : ℝ) - ((ell s m : ℝ) + frac s m)/4
def direct (i : Fin s) : ℤ := if G.Adj (x none) (x (some i)) then 1 else 0
def links (i j : Fin s) : ℤ := if (hubGraph C G).Adj (x (some i)) (x (some j)) then 1 else 0
def highMatrix (m : ℕ) : Matrix (Fin s) (Fin s) ℝ :=
  baseMatrix (frac s m) (highOffset x G m) (links x G)

theorem objective_eq (m : ℕ) : objective x G m =
    score (ell s m) (centerOffset x G m) (highOffset x G m) (direct x G) (links x G) := rfl

omit [Fintype V] in
theorem direct_binary (i : Fin s) : direct x G i = 0 ∨ direct x G i = 1 := by
  unfold direct
  split <;> simp

omit [Fintype V] in
theorem links_binary (i j : Fin s) : links x G i j = 0 ∨ links x G i j = 1 := by
  unfold links
  split <;> simp

omit [Fintype V] in
theorem links_symm (i j : Fin s) : links x G i j = links x G j i := by
  unfold links
  rw [(hubGraph C G).adj_comm]

theorem lowOffset_eq (m : ℕ) :
    lowOffset x G m = (outside C G (x none) : ℝ) - (m:ℝ)/(4*s+1) := by
  have decomp : (q s m : ℝ) = 4 * (a s m : ℝ) + (ell s m : ℝ) := by
    unfold a ell
    exact_mod_cast (Nat.div_add_mod (q s m) 4).symm
  unfold lowOffset centerOffset frac
  push_cast
  linarith

theorem highMatrix_diag (m : ℕ) (i : Fin s) :
    highMatrix x G m i i = (outside C G (x (some i)) : ℝ) - 4*((m:ℝ)/(4*s+1)) := by
  simp [highMatrix,baseMatrix,highOffset,frac]

theorem highMatrix_off (m : ℕ) {i j : Fin s} (ne : i ≠ j) :
    highMatrix x G m i j = (links x G i j : ℝ) := by
  simp [highMatrix,baseMatrix,ne]

theorem highMatrix_hermitian (m : ℕ) : (highMatrix x G m).IsHermitian := by
  ext i j
  by_cases e : i=j
  · subst j; simp
  simp [highMatrix_off x G m e, highMatrix_off x G m (Ne.symm e),links_symm x G i j]


variable {G}

theorem cover_mass (size : Fintype.card V = m+1)
    (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) :
    ((∑ i, highOffset x G m i : ℤ) : ℝ) + ((∑ i, direct x G i : ℤ) : ℝ) +
      (centerOffset x G m : ℝ) = Fintype.card (Fin s) * frac s m +
        (((ell s m : ℤ) : ℝ) + frac s m)/4 := by
  apply degree_mass s m (outside C G (x none)) (fun i => outside C G (x (some i)))
    (direct x G)
  simp only [direct, Finset.sum_boole]
  exact_mod_cast outside_total x tree cover size noHigh

theorem score_of_cover (size : Fintype.card V = m+1)
    (tree : G.IsTree) (cover : G.IsVertexCover C)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) (g : Fin s → ℝ) :
    let P := shifted (highMatrix x G m) (fun i => (direct x G i : ℝ)) g (lowOffset x G m) 0 0
    (P^2).trace + 4*P.trace^2 =
      (s:ℝ) * frac s m * (1-frac s m) - (1-2*frac s m)^2/16 + (objective x G m : ℝ)/144 := by
  simpa only [Fintype.card_fin,objective_eq,highMatrix] using
    score_shift (ell s m) (centerOffset x G m) (frac s m) (highOffset x G m)
      (direct x G) (links x G) g (lowOffset x G m) (direct_binary x G)
      (links_symm x G) (cover_mass x size tree cover noHigh)


theorem model_centerOffset (ok : feasible s m) :
    centerOffset (labels s m) (graph s m) m = best (ell s m) := by
  simp [centerOffset,model_degree s m ok,target,best_eq]

theorem model_direct_iff (s m : ℕ) (i : Fin s) :
    direct (labels s m) (graph s m) i = if i.val < b s m then 1 else 0 := by
  simp [direct, model_direct]

theorem model_links (s m : ℕ) (i j : Fin s) :
    links (labels s m) (graph s m) i j = 0 := by
  simp [links,model_separate]

theorem model_highOffset (ok : feasible s m) (i : Fin s) :
    highOffset (labels s m) (graph s m) m i =
      if i.val < b s m then -1 else if i.val < c s m then 1 else 0 := by
  have hq := ok.2.2.2.2.2.2.2.1
  rw [highOffset,model_degree s m ok,target]
  split_ifs <;> omega

/-- The proposed tree realizes the discrete minimum in all four residue classes. -/
theorem model_score (ok : feasible s m) :
    objective (labels s m) (graph s m) m =
      envelope (ell s m) (best (ell s m)) (best (ell s m)) := by
  rw [objective_eq, model_centerOffset ok]
  apply score_winner _ _ _ _ (direct_binary _ _) _ _ (model_links s m)
  · have h := ok.2.2.2.2.2.1.trans ok.2.2.2.2.2.2.1
    simp [model_direct_iff,prefix_card h,best_eq]
  · intro i
    rw [model_direct_iff, model_highOffset ok]
    split_ifs <;> norm_num

theorem model_limit (ok : feasible s m) (g : Fin s → ℝ) :
    let x := labels s m
    let G := graph s m
    let P := shifted (highMatrix x G m) (fun i => (direct x G i : ℝ)) g (lowOffset x G m) 0 0
    (P^2).trace + 4*P.trace^2 =
      (s:ℝ) * frac s m * (1-frac s m) - (1-2*frac s m)^2/16 +
        (envelope (ell s m) (best (ell s m)) (best (ell s m)) : ℝ)/144 := by
  intro x G P
  rw [← model_score ok]
  exact score_of_cover x (by rw [← Nat.card_eq_fintype_card]; exact graph_size ok)
    (tree s m) (hubSet_cover _ _ _) (fun i j => by simp [x,model_direct]) g

theorem frac_range (s m : ℕ) : 0 ≤ frac s m ∧ frac s m < 1 := by
  rw [frac_eq]
  constructor
  · positivity
  · rw [div_lt_one (by positivity : (0:ℝ) < 4*s+1)]
    exact_mod_cast Nat.mod_lt (4*m) (by omega : 0 < 4*s+1)

theorem offset_total (tree : G.IsTree) (size : Fintype.card V = m+1)
    (cover : G.IsVertexCover C) (ok : feasible s m)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) :
    centerOffset x G m + (∑ i, highOffset x G m i) + (∑ i, direct x G i) = (c s m : ℤ) := by
  have count := congrArg (Nat.cast : ℕ → ℤ) (outside_total x tree cover size noHigh)
  have mass := congrArg (Nat.cast : ℕ → ℤ) ok.2.2.2.2.1
  simp only [centerOffset, highOffset, direct, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at count mass
  linarith

theorem full_bounds (tree : G.IsTree) (size : Fintype.card V = m+1)
    (cover : G.IsVertexCover C) (ok : feasible s m)
    (noHigh : ∀ i j, ¬ G.Adj (x (some i)) (x (some j))) {K : ℝ}
    (close : ∀ i, |(outside C G (x (some i)):ℝ) - 4*((m:ℝ)/(4*s+1))| ≤ K) :
    |centerOffset x G m| ≤ ((s:ℤ)+1)*(|⌈K⌉|+3) ∧
      ∀ i, |highOffset x G m i| ≤ ((s:ℤ)+1)*(|⌈K⌉|+3) := by
  have highBound (i : Fin s) : |highOffset x G m i| ≤ |⌈K⌉| + 1 := by
    have a := abs_le.mp (close i)
    obtain ⟨p,r⟩ := frac_range s m
    unfold frac at p r
    have h : |((highOffset x G m i : ℤ) : ℝ)| ≤ (⌈K⌉ : ℝ) + 1 := by
      unfold highOffset
      push_cast
      rw [abs_le]
      constructor <;> linarith [Int.le_ceil K]
    have h' : |highOffset x G m i| ≤ ⌈K⌉ + 1 := by exact_mod_cast h
    exact h'.trans (add_le_add_left (le_abs_self _) _)
  constructor
  · have h₁ : |∑ i, highOffset x G m i| ≤ (s:ℤ) * (|⌈K⌉|+1) := by
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => highBound i)
    have h₂ : (∑ i, direct x G i) ≤ (s:ℤ) := by
      have b (i : Fin s) : direct x G i ≤ 1 := by have := direct_binary x G i; omega
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)
    have h₃ : 0 ≤ ∑ i, direct x G i := Finset.sum_nonneg fun i _ => by
      have := direct_binary x G i
      omega
    have h₄ : (c s m : ℤ) ≤ s := by exact_mod_cast ok.2.2.2.2.2.2.1
    have total := offset_total x tree size cover ok noHigh
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith [abs_nonneg (⌈K⌉ : ℤ)]
  · intro i
    apply (highBound i).trans
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) s) (abs_nonneg (⌈K⌉ : ℤ))]
end Trees335.Odd
