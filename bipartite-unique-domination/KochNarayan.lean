module

public import KochNarayan.Classification
public import KochNarayan.Two

@[expose] public section

/-!
# The unrestricted Koch–Narayan maximum

For each order n and domination number g, `maximum` bounds every eligible
graph, and supplies a connected graph attaining the same number of edges.
Only the construction is required to be connected. `Net.classification`
describes equality for n > 3g in the same graph model.

All counts in the optimization are integers. The division signs in the
formulas denote floor division. In particular max takes place before squaring.
-/
namespace KN

open scoped Classical

/-- The counted pairs are precisely the edges oriented from false to true. -/
lemma Net.edges_card {V : Type} [Fintype V] (M : Net V) :
    M.edges = ((Finset.univ.filter (fun z : V × V =>
      M.col z.1 = false ∧ M.col z.2 = true ∧ M.G z.1 z.2)).card : ℤ) := by
  have h : ∀ s : Finset (V × V), (s.card : ℤ) = ∑ _ ∈ s, (1:ℤ) := by simp
  rw [h,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  by_cases e : M.col x = false ∧ M.col y = true ∧ M.G x y
  · rw [yes e,if_pos e]
  rw [no e,if_neg e]

def allFormula (n g : ℤ) :=
  let t := n-3*g
  n-g + 2*(g-1)*(t+1) + (max (2*g-4-t) 0)^2 / 8 + (max (t-2*g+3) 0)^2 / 4

def perfectFormula (n g : ℤ) :=
  let t := n-3*g
  n-g + 2*(g-1)*(t+1) + (max (g-2-t) 0)^2 / 2 + (max (t-2*g+3) 0)^2 / 4

theorem all_eq (n g : ℤ) : Net.total n g = allFormula n g := by
  unfold Net.total best base gain tailGain allFormula
  ring

theorem perfect_eq (n g : ℤ) : perfectTotal n g = perfectFormula n g := by
  have h : ∀ z : ℤ, gain (2*z) = (max z 0)^2 / 2 := by
    intro z
    have e : max (2*z) 0 = 2*max z 0 := by omega
    rw [gain,e,mul_pow]; norm_num; omega
  unfold perfectTotal perf base tailGain perfectFormula
  rw [h]
  ring

variable {n g : ℤ}

/-- Four-parameter version. Every feasible tuple has its own connected
construction and at least one tuple reaches the unrestricted bound. -/
theorem parameter_maximum {t : ℤ} (hg : 2 ≤ g) (ht : 0 ≤ t) :
    (∀ a b r s : ℤ, 1 ≤ a → 1 ≤ b → 0 ≤ r → 0 ≤ s → a+b=g → r+s=t →
      F a b r s ≤ best g t ∧
        Realized (3*g+t) g (2*g+t+F a b r s) false) ∧
    ∃ a b r s : ℤ, 1 ≤ a ∧ 1 ≤ b ∧ 0 ≤ r ∧ 0 ≤ s ∧ a+b=g ∧ r+s=t ∧
      F a b r s = best g t ∧ (a=1 ∨ s=0) := by
  constructor
  · rintro a b r s ha hb hr hs rfl rfl
    exact ⟨F_le ha hb hr hs, construct ha hb hr hs true⟩
  obtain ⟨a,b,r,s,ha,hb,hs,h,e,f,v⟩ := attain hg ht
  exact ⟨a,b,r,s,ha,hb,hs.trans h,hs,e,f,v⟩

/-- The unrestricted maximum, with a connected witness for every feasible
pair. In `Realized` the flag false leaves perfect domination unrestricted. -/
theorem maximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.edges ≤ allFormula n g) ∧
    Realized n g (allFormula n g) false := by
  rw [← all_eq]; exact unrestricted hg hn

theorem perfect_maximum (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∀ {V : Type} [Fintype V] (M : Net V), (Fintype.card V : ℤ) = n →
      (M.D.card : ℤ) = g → M.isPerfect → M.edges ≤ perfectFormula n g) ∧
    Realized n g (perfectFormula n g) true := by
  rw [← perfect_eq]; exact perfectMaximum hg hn

/-- Exact threshold, even if one allows disconnected perfect witnesses. -/
theorem perfect_iff (hg : 2 ≤ g) (hn : 3*g ≤ n) :
    (∃ (V : Type) (_ : Fintype V) (M : Net V), (Fintype.card V : ℤ) = n ∧
      (M.D.card : ℤ) = g ∧ M.isPerfect ∧ M.edges = allFormula n g) ↔
    n = 3*g ∨ n-3*g ≥ 2*g-6 := by
  rw [← all_eq]
  constructor
  · rintro ⟨V,inst,M,v,d,p,e⟩
    have h := (perfectMaximum hg hn).1 M v d p
    obtain ⟨W,inst',T,w,f,t,_⟩ := (perfectMaximum hg hn).2
    have := (unrestricted hg hn).1 T w f
    have := threshold (g:=g) (show 0 ≤ n-3*g by omega)
    unfold Net.total at *
    unfold perfectTotal at *
    omega
  intro h
  obtain ⟨V,inst,M,v,d,e,_,p⟩ := (perfectThreshold hg hn).mpr (by omega)
  exact ⟨V,inst,M,v,d,p rfl,e⟩

theorem sharing_gain (g : ℤ) (hg : 2 ≤ g) :
    allFormula (4*g-2) g - perfectFormula (4*g-2) g = (g-2)^2/8 := by
  unfold allFormula perfectFormula
  (try dsimp only)
  rw [show max (2*g-4-(4*g-2-3*g)) 0 = g-2 by omega,
    show max (g-2-(4*g-2-3*g)) 0 = 0 by omega]
  norm_num

example : allFormula 13 4 = 22 ∧ perfectFormula 13 4 = 21 := by decide

end KN
