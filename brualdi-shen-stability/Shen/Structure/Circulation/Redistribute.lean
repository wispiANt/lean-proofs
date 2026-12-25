module
public import Shen.Structure.Circulation.Squares

@[expose] public section
namespace BrualdiShen.Circulation
open Finset
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]

omit [Fintype I] in
theorem vertical_load (L : List (Square I V)) (i : V) (t u : I) :
    total L (fun s => |s.vert i t u|) ≤ ∑ j, total L (fun s => |s.hor t i j|) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [total_cons,sum_add_distrib]
    exact add_le_add (s.vert_bound i t u) ih

theorem square_balance (L : List (Square I V)) (t : I) (i : V) :
    (∑ j, total L (fun s => s.hor t i j)) + (∑ u, total L (fun s => s.vert i t u)) = 0 := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [total_cons,sum_add_distrib]
    have h := s.zero t i
    unfold div at h
    omega

theorem abs_total {α : Type*} (L : List α) (f : α → ℤ) :
    |total L f| ≤ total L (fun s => |f s|) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [total_cons,total_cons]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

omit [Fintype V] [Fintype I] in
theorem vert_anti (L : List (Square I V)) (i : V) :
    ∀ t u, total L (fun s => s.vert i u t) = -total L (fun s => s.vert i t u) := by
  intro t u
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [total_cons,total_cons,s.anti_vert i t u,ih]
    omega

/-- Square redistribution leaves a clique circulation on every vertical
line. Bound the load at each vertical edge by the sum over incident
horizontal discrepancies, before using the degree estimate. -/
theorem redistribute_layers (X : I → V → V → ℤ) (Y : V → I → I → ℤ)
    (ha : ∀ t, Anti (X t)) (hv : ∀ i, Anti (Y i))
    (hd : ∀ t i, div (X t) i + div (Y i) t = 0)
    (W : ℤ) (hw : ∀ t i j, |X t i j| ≤ W) (hy : ∀ i t u, |Y i t u| ≤ W)
    (N : V → Finset V) (he : ∀ t i j, j ∉ N i → X t i j = 0) :
    ∃ (g : I → V → V → ℤ) (L : List (Square I V)) (R : V → I → I → ℤ),
      (∀ t, Flow (g t)) ∧ (∀ i, Flow (R i)) ∧
      (∀ s ∈ L, s.y ∈ N s.x ∧ s.x ∈ N s.y) ∧
      (∀ t i j, |g t i j| ≤ W ∧ (j ∉ N i → g t i j = 0) ∧
        X t i j = g t i j + total L (fun s => s.hor t i j) ∧
        total L (fun s => |s.hor t i j|) ≤ 2 * W) ∧
      ∀ i t u, Y i t u = R i t u + total L (fun s => s.vert i t u) ∧
        total L (fun s => |s.vert i t u|) ≤ (N i).card * (2 * W) ∧
        |R i t u| ≤ W + (N i).card * (2 * W) := by
  obtain ⟨g,hg,hs,hb⟩ := project_split X Y ha hv hd W hw (fun i j => j ∈ N i) he
  let D := fun t i j => X t i j - g t i j
  have anti (t) : Anti (D t) := by
    intro i j
    unfold D
    rw [ha t i j,(hg t).anti i j]
    omega
  have proj (i j) : ∑ t, D t i j = 0 := by
    simp only [D,sum_sub_distrib,hs,sub_self]
  have supp (t i j) (hn : j ∉ N i) : D t i j = 0 := by
    unfold D
    rw [he t i j hn,(hb t i j).2.1 hn,sub_self]
  obtain ⟨L,hl,ht⟩ := redistribute (fun i j => j ∈ N i) D anti proj supp
  let R := fun i t u => Y i t u - total L (fun s => s.vert i t u)
  have bound (t i j) : |D t i j| ≤ 2 * W := by
    refine (abs_sub _ _).trans ?_
    have := (hb t i j).1
    have := hw t i j
    omega
  refine ⟨g,L,R,hg,?_,hl,?_,?_⟩
  · intro i
    constructor
    · intro t u
      unfold R
      rw [hv i t u,vert_anti L i t u]
      omega
    intro t
    have bal := square_balance L t i
    simp only [fun j => (ht t i j).1,D,sum_sub_distrib] at bal
    have h₁ := hd t i
    have h₂ := (hg t).zero i
    unfold div at h₁ h₂ ⊢
    unfold R
    rw [sum_sub_distrib]
    omega
  · intro t i j
    refine ⟨(hb t i j).1,(hb t i j).2.1,?_,?_⟩
    · rw [(ht t i j).1]; unfold D; omega
    · rw [(ht t i j).2]; exact bound _ _ _
  intro i t u
  have bv : total L (fun s => |s.vert i t u|) ≤ (N i).card * (2 * W) := by
    refine (vertical_load L i t u).trans ?_
    simp only [fun j => (ht t i j).2]
    rw [← sum_subset (subset_univ (N i)) (fun j _ h => by rw [supp t i j h,abs_zero])]
    exact (sum_le_sum (fun j _ => bound t i j)).trans (by simp)
  refine ⟨by unfold R; omega,bv,?_⟩
  exact (abs_sub _ _).trans (add_le_add (hy i t u) ((abs_total _ _).trans bv))

end BrualdiShen.Circulation
