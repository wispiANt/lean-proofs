module

public import Shen.Structure.Circulation.Redistribute

@[expose] public section
namespace BrualdiShen.Circulation
open Finset

structure Triangle (V : Type*) where
  a : V
  b : V
  c : V

variable {V : Type*} [DecidableEq V]

namespace Triangle

def chain (s : Triangle V) (i j : V) :=
  edge s.a s.b i j + edge s.b s.c i j + edge s.c s.a i j

theorem anti (s : Triangle V) (i j) : s.chain j i = -s.chain i j := by
  unfold chain
  rw [edge_anti _ _ i j,edge_anti s.b s.c i j,edge_anti s.c s.a i j]
  omega

theorem zero [Fintype V] (s : Triangle V) (i) : ∑ j, s.chain i j = 0 := by
  simp only [chain,sum_add_distrib]
  change div (edge s.a s.b) i + div (edge s.b s.c) i + div (edge s.c s.a) i = 0
  rw [div_edge,div_edge,div_edge]
  omega

theorem total_anti (L : List (Triangle V)) (i j) :
    total L (fun s => s.chain j i) = -total L (fun s => s.chain i j) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    rw [total_cons,total_cons,anti s i j,ih]
    omega

theorem load_symm (L : List (Triangle V)) (i j) :
    total L (fun s => |s.chain j i|) = total L (fun s => |s.chain i j|) := by
  simp only [fun s => anti s i j,abs_neg]

theorem total_zero [Fintype V] (L : List (Triangle V)) (i) :
    ∑ j, total L (fun s => s.chain i j) = 0 := by
  induction L with
  | nil => simp
  | cons s L ih => simp only [total_cons,sum_add_distrib,zero,ih,add_zero]

/-- All load at a spoke can be charged to the other incident edges,
individually for every occurrence. -/
theorem spoke [Fintype V] (L : List (Triangle V)) (i r : V) :
    total L (fun s => |s.chain i r|) ≤ ∑ j ∈ univ.erase r, total L (fun s => |s.chain i j|) := by
  induction L with
  | nil => simp
  | cons s L ih =>
    simp only [total_cons,sum_add_distrib]
    apply add_le_add _ ih
    have h := s.zero i
    rw [← sum_erase_add _ _ (mem_univ r)] at h
    rw [eq_neg_of_add_eq_zero_right h,abs_neg]
    exact abs_sum_le_sum_abs _ _

end Triangle

/-- The two auxiliary layers have opposite coefficients. Their square
redistribution supplies the exact multiplicity of every base edge. -/
def cone (r : V) (s : Square Bool V) : Triangle V :=
  if s.a then ⟨s.x,s.y,r⟩ else ⟨s.y,s.x,r⟩

theorem cone_chain (r : V) (s : Square Bool V) (i j : V) (hi : i ≠ r) (hj : j ≠ r) :
    (cone r s).chain i j = s.hor true i j := by
  cases e : s.a
  · have b : s.b = true := by have := s.ab; cases f : s.b <;> simp_all
    have h := s.hor_b i j
    rw [b] at h
    rw [h]
    simp [cone,e,Triangle.chain,edge,hi,hj]
  · have h := s.hor_a i j
    rw [e] at h
    rw [h]
    simp [cone,e,Triangle.chain,edge,hi,hj]

theorem total_map {α β : Type*} (L : List α) (f : α → β) (g : β → ℤ) :
    total (L.map f) g = total L (fun a => g (f a)) := by
  simp [total,Function.comp_def]

variable [Fintype V]

def trimmed (F : V → V → ℤ) (r : V) (i j : V) :=
  if i ≠ r ∧ j ≠ r then F i j else 0

theorem cone_base {F : V → V → ℤ} (hf : Anti F) (r : V) :
    ∃ L : List (Triangle V), (∀ s ∈ L, s.c = r ∧ s.a ≠ s.b ∧ s.a ≠ r ∧ s.b ≠ r) ∧
      ∀ i j, i ≠ r → j ≠ r → total L (fun s => s.chain i j) = F i j ∧
        total L (fun s => |s.chain i j|) = |F i j| := by
  let D := fun t : Bool => fun i j => if t then trimmed F r i j else -trimmed F r i j
  have ha (t) : Anti (D t) := by
    intro i j
    simp only [D,trimmed,hf i j,and_comm]
    split_ifs <;> omega
  have hp (i j) : ∑ t, D t i j = 0 := by simp [D]
  have he (t i j) (h : ¬(i ≠ r ∧ j ≠ r)) : D t i j = 0 := by simp [D,trimmed,h]
  obtain ⟨S,hS,hs⟩ := redistribute (fun i j => i ≠ r ∧ j ≠ r) D ha hp he
  refine ⟨S.map (cone r),?_,?_⟩
  · intro s h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨x,y⟩,_⟩ := hS q hq
    unfold cone
    split <;> simp [x,y,q.xy,q.xy.symm]
  intro i j hi hj
  simp only [total_map,fun s => cone_chain r s i j hi hj]
  simpa [D,trimmed,hi,hj] using hs true i j

/-- Fill a clique circulation by oriented triangles with a common apex.
The spoke bound counts multiplicities even when opposite signs cancel. -/
theorem clique_fill {F : V → V → ℤ} (h : Flow F) (r : V) (W : ℤ)
    (hw : ∀ i j, |F i j| ≤ W) :
    ∃ L : List (Triangle V), (∀ s ∈ L, s.c = r ∧ s.a ≠ s.b ∧ s.a ≠ r ∧ s.b ≠ r) ∧
      ∀ i j, total L (fun s => s.chain i j) = F i j ∧
        total L (fun s => |s.chain i j|) ≤ (Fintype.card V : ℤ) * W := by
  obtain ⟨L,hL,hb⟩ := cone_base h.anti r
  have hn : 0 ≤ W := (abs_nonneg _).trans (hw r r)
  have bound : W ≤ (Fintype.card V : ℤ) * W := by
    have hc : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    exact le_mul_of_one_le_left hn (by omega)
  have spoke (i) (hi : i ≠ r) :
      total L (fun s => s.chain i r) = F i r ∧
      total L (fun s => |s.chain i r|) ≤ (Fintype.card V : ℤ) * W := by
    constructor
    · have h₁ := Triangle.total_zero L i
      have h₂ := h.zero i
      unfold div at h₂
      rw [← sum_erase_add _ _ (mem_univ r)] at h₁ h₂
      have he : (∑ j ∈ univ.erase r, total L (fun s => s.chain i j)) =
          ∑ j ∈ univ.erase r, F i j :=
        sum_congr rfl fun j hj => (hb i j hi (mem_erase.mp hj).1).1
      rw [he] at h₁
      omega
    refine (Triangle.spoke L i r).trans ?_
    calc
      _ ≤ ∑ j ∈ univ.erase r, |F i j| := le_of_eq (sum_congr rfl
          fun j hj => (hb i j hi (mem_erase.mp hj).1).2)
      _ ≤ ∑ j, |F i j| := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ _j : V, W := sum_le_sum fun j _ => hw i j
      _ = _ := by simp
  refine ⟨L,hL,?_⟩
  intro i j
  by_cases hi : i = r
  · subst i
    by_cases hj : j = r
    · subst j
      have h₁ := h.anti r r
      have h₂ := Triangle.total_anti L r r
      have hl : total L (fun s => |s.chain r r|) = 0 := by
        have z (s : Triangle V) : s.chain r r = 0 := by have := s.anti r r; omega
        simp [total,z]
      omega
    rw [Triangle.total_anti L j r,h.anti j r,Triangle.load_symm L j r,(spoke j hj).1]
    exact ⟨rfl,(spoke j hj).2⟩
  by_cases hj : j = r
  · subst j; exact spoke i hi
  exact ⟨(hb i j hi hj).1,(hb i j hi hj).2.le.trans ((hw i j).trans bound)⟩

/-- One full integer cell-graph induction step. The remaining horizontal
circulations have the original bound. Square occurrences and the triangle
occurrences of each line are explicit lists. -/
theorem layer_step {I : Type*} [Fintype I] [DecidableEq I] (r : I)
    (X : I → V → V → ℤ) (Y : V → I → I → ℤ)
    (ha : ∀ t, Anti (X t)) (hv : ∀ i, Anti (Y i))
    (hd : ∀ t i, div (X t) i + div (Y i) t = 0)
    (W : ℤ) (hw : ∀ t i j, |X t i j| ≤ W) (hy : ∀ i t u, |Y i t u| ≤ W)
    (N : V → Finset V) (he : ∀ t i j, j ∉ N i → X t i j = 0) :
    ∃ (g : I → V → V → ℤ) (L : List (Square I V)) (T : V → List (Triangle I)),
      (∀ t, Flow (g t)) ∧
      (∀ s ∈ L, s.y ∈ N s.x ∧ s.x ∈ N s.y) ∧
      (∀ i, ∀ s ∈ T i, s.c = r ∧ s.a ≠ s.b ∧ s.a ≠ r ∧ s.b ≠ r) ∧
      (∀ t i j, |g t i j| ≤ W ∧ (j ∉ N i → g t i j = 0) ∧
        X t i j = g t i j + total L (fun s => s.hor t i j) ∧
        total L (fun s => |s.hor t i j|) ≤ 2 * W) ∧
      ∀ i t u, Y i t u = total (T i) (fun s => s.chain t u) + total L (fun s => s.vert i t u) ∧
        total L (fun s => |s.vert i t u|) ≤ (N i).card * (2 * W) ∧
        total (T i) (fun s => |s.chain t u|) ≤
          (Fintype.card I : ℤ) * (W + (N i).card * (2 * W)) := by
  obtain ⟨g,L,R,hg,hr,hl,hx,hv'⟩ := redistribute_layers X Y ha hv hd W hw hy N he
  choose T ht hc using fun i => clique_fill (hr i) r (W + (N i).card * (2 * W))
    (fun t u => (hv' i t u).2.2)
  refine ⟨g,L,T,hg,hl,ht,hx,fun i t u => ?_⟩
  rw [(hc i t u).1]
  exact ⟨(hv' i t u).1,(hv' i t u).2.1,(hc i t u).2⟩

end BrualdiShen.Circulation
