module

public import Many.Grouping

@[expose] public section

open Finset
open scoped Classical
namespace EF.Tail
open Weighted
variable {n r t i j k a : ℕ} {p : ℝ} {G : Family n}

private noncomputable def B (j : ℕ) : ℝ := (∑ a ∈ range (j+2), (9/8:ℝ)^a)*(12/100)^(j+1)
private theorem geom (m : ℕ) : ∑ j ∈ range m, B j ≤ 1/3 := by
  have step (j : ℕ) : B (j+1) ≤ B j * (1/5) := by
    have aux (j : ℕ) :
        3*(9/8:ℝ)^(j+2) ≤ 2*(∑ a ∈ range (j+2), (9/8:ℝ)^a) := by
      induction j with
      | zero => norm_num [sum_range_succ]
      | succ j ih =>
        rw [show j+1+2 = j+2+1 by omega,sum_range_succ,pow_succ _ (j+2)]
        linarith only [ih,show (0:ℝ) ≤ (9/8:ℝ)^(j+2) by positivity]
    unfold B
    rw [show j+1+2 = j+2+1 by omega,sum_range_succ,pow_succ (12/100:ℝ) (j+1)]
    linarith only [mul_le_mul_of_nonneg_right (aux j)
      (show (0:ℝ) ≤ (12/100:ℝ)^(j+1) by positivity)]
  have aux (l : ℕ) : (∑ j ∈ range l, B j)*4/5 + B l ≤ B 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ]; linarith [step l]
  have h := aux m
  have e : B 0 = 51/200 := by norm_num [B,sum_range_succ]
  linarith [show 0 ≤ B m by unfold B; positivity]

theorem concentration (hp : 1/2 < p) (hu : p < 1) (hc : 5 ≤ r*(1-p)) (hr : 0 < r)
    (hs : Right G) (hd : Downward G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (hn : t ≤ n) (ne : G.Nonempty)
    (big : ∀ i, t+r*i ≤ n → top (odds p) n r t i ≤ weight (odds p) G) :
    ∃ k, t+r*k ≤ n ∧ 2/3*weight (odds p) G ≤ weight (odds p) (G ∩ cell G r t k) := by
  let w := odds p
  let M := weight w G
  have hw : 0 < w := div_pos (by linarith) (by linarith)
  have mp : 0 < M := positive hw ne
  let I := (range (n+1)).filter fun i => ∃ X ∈ G, First r t i X
  have has (X) (hx : X ∈ G) : ∃ i ∈ I, X ∈ G ∩ cell G r t i := by
    obtain ⟨i,hi,fi⟩ := first_exists hs hb hn hx
    have in' := Nat.le_mul_of_pos_left i hr
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),X,hx,fi⟩,
      mem_inter.mpr ⟨hx,mem_cell.mpr ⟨fi,hd _ hx _ inter_subset_left⟩⟩⟩
  have eq : ∑ i ∈ I, weight w (G ∩ cell G r t i) = M := by
    have u : (I.biUnion fun i => G ∩ cell G r t i) = G :=
      Subset.antisymm (fun X h => by
        obtain ⟨_,_,hh⟩ := mem_biUnion.mp h
        exact (mem_inter.mp hh).1) (fun X h => mem_biUnion.mpr (has _ h))
    unfold M
    conv_rhs => rw [← u]
    exact (sum_biUnion (f := fun X : PointSet n => w^X.card) (s := I)
      (t := fun i => G ∩ cell G r t i) (fun i _ j _ e =>
        disjoint_left.mpr fun X h g => e ((mem_cell.mp (mem_inter.mp h).2).1.unique
          (mem_cell.mp (mem_inter.mp g).2).1 hr))).symm
  have ni : I.Nonempty := by
    obtain ⟨X,hx⟩ := ne
    obtain ⟨i,hi,_⟩ := has _ hx
    exact ⟨i,hi⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image I id ni
  have fit (i) (hi : i ∈ I) : t+r*i ≤ n := by
    obtain ⟨X,hx,fi⟩ := (mem_filter.mp hi).2
    obtain ⟨j,hj,fj⟩ := first_exists hs hb hn hx
    rwa [fi.unique fj hr]
  refine ⟨k,fit _ hk,?_⟩
  let J := I.erase k
  let R := fun i => G.filter fun X => ∃ j ∈ I, i < j ∧ First r t j X
  let e := fun i (X : PointSet n) => (X ∩ front n (t+r*i)).card-i
  let s := fun i => (R i).sup (e i)
  have peak (i) (hi : i ∈ J) : ∃ j, i < j ∧ ∃ X ∈ G, First r t j X ∧ s i = e i X := by
    obtain ⟨neq,hi⟩ := mem_erase.mp hi
    obtain ⟨X,hx,fx⟩ := (mem_filter.mp hk).2
    have hne : (R i).Nonempty := ⟨X,mem_filter.mpr ⟨hx,k,hk,
      lt_of_le_of_ne (hmax i hi) neq,fx⟩⟩
    obtain ⟨Y,hy,ye⟩ := exists_mem_eq_sup _ hne (e i)
    obtain ⟨hY,j,_,ij,fy⟩ := mem_filter.mp hy
    exact ⟨j,ij,Y,hY,fy,ye⟩
  have sp (i) (hi : i ∈ J) : 0 < s i ∧ s i ≤ n := by
    obtain ⟨j,ij,X,_,fx,ee⟩ := peak i hi
    rw [ee]
    exact ⟨Nat.sub_pos_of_lt (fx.before hr ij),
      (Nat.sub_le _ _).trans (card_finset_fin_le _)⟩
  have one (l : ℕ) :
      (∑ i ∈ J with s i-1 = l, weight w (G ∩ cell G r t i)) ≤ M * B l := by
    let A := J.filter fun i => s i-1 = l
    have ja (i) (hi : i ∈ A) := (mem_filter.mp hi).1
    have ia (i) (hi : i ∈ A) := (mem_erase.mp (ja i hi)).2
    have eqs (i) (hi : i ∈ A) : s i = l+1 := by
      have := (sp i (ja i hi)).1
      have := (mem_filter.mp hi).2
      omega
    have le := grouped_cells (k := l+1) hp hu hc hr A (fun i hi => fit i (ia i hi))
      (fun i hi => (mem_filter.mp (ia i hi)).2) (by
        intro i hi j hj ij X hx fx
        rw [← eqs i hi]
        exact le_sup (f := e i) (mem_filter.mpr ⟨hx,j,ia j hj,ij,fx⟩)) big
    unfold B
    rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right le (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨j,ij,Y,hy,fy,ee⟩ := peak i (ja _ hi)
    rw [← eqs i hi,ee]
    exact cell_loss hp hu hc hr hs hb hn ij hy fy
  have total := sum_le_sum (s := range n) fun l _ => one l
  rw [sum_fiberwise_of_maps_to (g := fun i => s i-1) (s := J) (t := range n)
    (fun i hi => mem_range.mpr (by have := sp i hi; omega)),← mul_sum] at total
  have small := total.trans (mul_le_mul_of_nonneg_left (geom n) mp.le)
  rw [← add_sum_erase _ _ hk] at eq
  change 2/3*M ≤ weight w _
  unfold J at small
  linarith
end EF.Tail
