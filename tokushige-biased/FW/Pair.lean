module

public import FW.Rank
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Two-family bound by summing over disjoint sets of complementary ranks
on all but one label. -/
namespace FW
open Finset Cells
noncomputable section
variable {n k l : ℕ}

def layer (n k : ℕ) := (univ : PointSet n).powersetCard k

@[simp] theorem in_layer {X : PointSet n} : X ∈ layer n k ↔ X.card = k := by
  simp [layer]

theorem layer_size (n k : ℕ) : (layer n k).card = n.choose k := by
  simp [layer,card_powersetCard]

def part (E : Family n) (k : ℕ) := mass Q (layer n k ∩ E)

theorem sum_parts {E : Family n} (he : univ ∉ E) :
    mass Q E = ∑ i ∈ range n, part E i := by
  have h : ∀ X ∈ E, X.card ∈ range n := by
    intro X hx
    apply mem_range.mpr
    by_contra! h
    have heq : X = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
    exact he (heq ▸ hx)
  rw [mass_atom,← sum_fiberwise_of_maps_to (g := card) h]
  apply sum_congr rfl
  intro i _
  rw [part,mass_atom,show E.filter (fun X => X.card = i) = layer n i ∩ E by
    ext; simp [and_comm]]

def edge (X Y : PointSet n) : ℝ := if Disjoint X Y then 1 else 0

theorem edge_sum (X : PointSet n) (hk : X.card = k) (he : k+l+1 = n) :
    (∑ Y ∈ layer n l, edge X Y) = l+1 := by
  have heq : (layer n l).filter (fun Y => Disjoint X Y) = Xᶜ.powersetCard l := by
    ext Y
    simp only [mem_filter,in_layer,mem_powersetCard,disjoint_left]
    constructor
    · rintro ⟨hy,hd⟩
      exact ⟨fun i hi => mem_compl.mpr (fun h => hd h hi),hy⟩
    rintro ⟨hs,hy⟩
    exact ⟨hy,fun i h hi => mem_compl.mp (hs hi) h⟩
  unfold edge
  rw [← sum_filter,heq,sum_const,nsmul_eq_mul,card_powersetCard,card_compl,
    Fintype.card_fin,hk,show n-k=l+1 by omega,Nat.choose_succ_self_right]
  simp

theorem edge_weight (f : PointSet n → ℝ) (he : k+l+1=n) :
    (∑ X ∈ layer n k, ∑ Y ∈ layer n l, edge X Y * f X) =
    (∑ X ∈ layer n k, f X) * (l+1) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro X hx
  rw [← sum_mul,edge_sum X (in_layer.mp hx) he,mul_comm]

def mark (E : Family n) (X : PointSet n) := if X ∈ E then (1:ℝ) else 0

theorem mark_mass (F : Family n) (j : ℕ) :
    part F j = (∑ X ∈ layer n j, mark F X)*wt n j := by
  unfold part mark
  rw [mass_atom,← sum_filter,filter_mem_eq_inter,sum_mul]
  apply sum_congr rfl
  intro X hx
  rw [one_mul,atom,in_layer.mp (mem_inter.mp hx).1]

def PairBound (F G : Family n) :=
  ∀ X ∈ F, ∀ Y ∈ G, (X ∪ Y).card ≤ n-2

theorem pair_layer {F G : Family n} (hc : PairBound F G) (hn : 2 ≤ n)
    (he : k+l+1=n) : part F k + part G l ≤ val (max (w n k) (w n l)) := by
  have hswap (f : PointSet n → ℝ) :
      (∑ X ∈ layer n k, ∑ Y ∈ layer n l, edge X Y*f Y) =
      (∑ Y ∈ layer n l, f Y)*(k+1) := by
    rw [sum_comm]
    have he' : ∀ X Y : PointSet n, edge X Y = edge Y X := fun _ _ => by
      unfold edge; split_ifs <;> first | rfl | solve_by_elim [Disjoint.symm]
    exact (sum_congr rfl fun Y _ => sum_congr rfl fun X _ =>
      congrArg (fun z => z*f Y) (he' X Y)).trans (edge_weight f (by omega))
  let T := (n.choose k:ℝ)*(l+1)
  have hT : (∑ X ∈ layer n k, ∑ Y ∈ layer n l, edge X Y) = T := by
    simpa [layer_size,T] using edge_weight (fun _ => (1:ℝ)) he
  have hT' : T = (n.choose l:ℝ)*(k+1) := by
    simpa [layer_size,hT] using hswap (fun _ => 1)
  have ht : 0 < T := mul_pos (by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)) (by positivity)
  have hsum : (∑ X ∈ layer n k, mark F X)*(l+1) +
      (∑ Y ∈ layer n l, mark G Y)*(k+1) ≤ T := by
    rw [← edge_weight (mark F) he,← hswap,← hT,← sum_add_distrib]
    apply sum_le_sum
    intro X hx
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro Y hy
    unfold edge mark
    by_cases hd : Disjoint X Y
    · by_cases hf : X ∈ F
      · have hg : Y ∉ G := by
          intro hg
          have ht := hc X hf Y hg
          rw [card_union_of_disjoint hd,in_layer.mp hx,in_layer.mp hy] at ht
          omega
        simp [hd,hf,hg]
      by_cases hg : Y ∈ G <;> simp [hd,hf,hg]
    simp [hd]
  let W := val (max (w n k) (w n l))
  have hk : (n.choose k:ℝ)*wt n k ≤ W :=
    (weight_bound (by omega) (by omega)).trans (val_mono (le_max_left _ _))
  have hl : (n.choose l:ℝ)*wt n l ≤ W :=
    (weight_bound (by omega) (by omega)).trans (val_mono (le_max_right _ _))
  have nonneg (E : Family n) (i j : ℕ) :
      0 ≤ (∑ X ∈ layer n i, mark E X)*((j:ℝ)+1) := by
    apply mul_nonneg _ (by positivity)
    apply sum_nonneg
    intro X _
    unfold mark; split <;> norm_num
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul,mark_mass,mark_mass]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (val_nn _) |>.trans_eq (mul_comm T W))
  rw [add_mul]
  apply add_le_add
  · exact le_trans (le_of_eq (by unfold T; ring))
      (mul_le_mul_of_nonneg_left hk (nonneg F k l))
  · rw [hT']
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (nonneg G l k))

theorem pair_total {F G : Family n} (hc : PairBound F G) (hn : 2 ≤ n)
    (hf : F.Nonempty) (hg : G.Nonempty) : mass Q F + mass Q G ≤ val (pair n n) := by
  obtain ⟨X,hX⟩ := hf
  obtain ⟨Y,hY⟩ := hg
  have h1 : univ ∉ F := by
    intro h
    have := hc _ h _ hY
    simp at this
    omega
  have h2 : univ ∉ G := by
    intro h
    have := hc _ hX _ h
    simp at this
    omega
  have hpair (m : ℕ) : val (pair n m) =
      ∑ i ∈ range m, val (max (w n i) (w n (n-1-i))) := by
    induction m with
    | zero => simp [pair,Cells.val]
    | succ m ih => rw [pair,val_add,ih,sum_range_succ]
  rw [sum_parts h1,sum_parts h2,← sum_range_reflect (part G) n,← sum_add_distrib,hpair]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  exact pair_layer hc hn (by omega)

end
end FW
