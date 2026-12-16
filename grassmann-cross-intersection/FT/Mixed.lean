module

public import FT.NumericMain
public import FT.ProjectStep
public import FT.MinPair
public import FT.Induction
public import FT.ScaledProjection

@[expose] public section

/-! Choosing the pivot and which ranks to enlarge (informal-proof.md §§2, 6).
Here a is the largest primal rank and d = n-a. -/
noncomputable section
open Module Finset
open scoped Classical
namespace FT
variable {K V ι : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {k : ι → ℕ} {S : Finset ι} {F : ∀ i, Finset (Gr K V (k i))}
  {C : Submodule K V} {i j : ι}

local notation "n" => finrank K V
local notation "q" => (Fintype.card K : ℝ)

namespace Mixed

variable {a : ℕ}

def rank (a : ℕ) (F : ∀ i, Finset (Gr K V (k i))) (i : ι) :=
  if ratio (F i) ≤ 1 then a else k i

lemma rank_bounds (i : ι) (h : k i ≤ a) : k i ≤ rank a F i ∧ rank a F i ≤ a := by
  unfold rank
  split <;> omega

lemma shadow_ratio (H : Critical F S) (hi : i ∈ S) (ha : a < n) (h : k i ≤ a) :
    ratio (F i) ≤ ratio (shadow (rank a F i) (F i)) := by
  by_cases he : ratio (F i) ≤ 1
  · rw [show rank a F i = a from ite_eq_left he]
    simpa only [min_eq_left he] using ratio_le_shadow (F i) (H.rank i hi).1 h ha
  · rw [show rank a F i = k i from ite_eq_right he]
    apply le_of_eq
    congr 1
    ext B
    rw [mem_shadow]
    refine ⟨fun hb => ⟨B,hb,le_rfl⟩, ?_⟩
    rintro ⟨A,ha,hAB⟩
    have e : A = B :=
      Subtype.ext (Submodule.eq_of_le_of_finrank_eq hAB (A.property.trans B.property.symm))
    exact e ▸ ha

lemma target_le (H : Critical F S) (hi : i ∈ S) (ha : a < n) (h : k i ≤ a) :
    Numeric.density q n (n-rank a F i) * ratio (F i) ≤
      dens (dualFam (shadow (rank a F i) (F i))) := by
  have hb := rank_bounds (F := F) i h
  have hr := (H.rank i hi).1.trans_le hb.1
  rw [dens_ratio _ hr (hb.2.trans ha.le)]
  exact mul_le_mul_of_nonneg_left (shadow_ratio H hi ha h)
    (Numeric.density_pos (card_ge_two K) (by omega)).le

lemma pair_sum (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hri : n-a < k i) (hrj : n-a < k j) (hi' : k i ≤ a) (_hj' : k j ≤ a) :
    n - rank a F i + (n - rank a F j) < n := by
  have h1 := H.rank i hi
  have h2 := H.rank j hj
  unfold rank
  split <;> split
  all_goals try omega
  next ei ej =>
    have := excess_pair (F i) (F j) h1.1 h2.1 h1.2 h2.2 (lt_of_not_ge ei) (lt_of_not_ge ej)
      (fun A ha B hb hd => (H.pair_bounds hi hj hij.symm ha hb).1.ne'
        (Submodule.finrank_eq_zero.mpr hd.eq_bot))
    omega


lemma pair_limit (H : Critical F S) (hi : i ∈ S) (hj : j ∈ S) (hij : j ≠ i)
    (h : ratio (F i) ≤ 1) (ha : a < n) (hri : k i ≤ a)
    (hrj : n-a < k j) (hj' : k j ≤ a) :
    (1 / ratio (F i)) / ratio (F j) ≤ qnum q (n-(n-a)-(n-rank a F j)) := by
  obtain ⟨A,hA,B,hB,hmin⟩ := H.min_pair hi hj hij h
  have hh := (H.pair_bounds hi hj hij hA hB).2
  have hm := rank_bounds (F := F) j hj'
  apply le_trans _ (qnum_mono (field_gt_one K) (show
    finrank K (A.val ⊓ B.val : Submodule K V) ≤ n-(n-a)-(n-rank a F j) by omega))
  rw [div_le_iff₀ (H.pos hj),div_le_iff₀ (H.pos hi)]
  linarith only [hh]

lemma pivot_cross (H : Critical F S) (hi : i ∈ S) (a : ℕ) (l : ι → ℕ)
    (A : Gr K V a) (ha : A ∈ shadow a (F i)) :
    CrossIn (fun j => shadow (l j) (F j)) (S.erase i) A.val := by
  obtain ⟨B,hb,hba⟩ := (mem_shadow _ _).mp ha
  exact shadow_cross ((CrossIn.fix H.cross hi hb).mono (inf_le_right.trans hba)) l

lemma dens_le {α : Type} [Fintype α] (G : Finset α) : dens G ≤ 1 := by
  unfold dens
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ G) (Nat.cast_nonneg _)

lemma field_split (K : Type) [Field K] [Fintype K] :
    (Fintype.card K : ℝ) = 2 ∨ 3 ≤ (Fintype.card K : ℝ) := by
  have h := Fintype.one_lt_card (α := K)
  exact_mod_cast (show Fintype.card K = 2 ∨ 3 ≤ Fintype.card K by omega)

open Numeric in
private theorem incompatible (I : Finset ι) {d : ℕ}
    (D : Finset (Gr K (Dual K V) d)) (b : ι → ℕ)
    (G : ∀ i, Finset (Gr K (Dual K V) (b i))) (x : ι → ℝ) {y : ℝ}
    (hd : 2 ≤ d) (hm : 2 ≤ I.card) (hn : I.card*d < n)
    (hy : 1 < y) (hprod : y ≤ ∏ i ∈ I, x i) (hex : ∃ i ∈ I, 1 < x i)
    (hb : ∀ i ∈ I, d ≤ b i) (hh : ∀ i ∈ I, d+b i+2 ≤ n)
    (hmin : ∀ i ∈ I, 1/y ≤ x i)
    (hpiv : density q n d / y ≤ dens D)
    (hg : ∀ i ∈ I, density q n (b i)*x i ≤ dens (G i))
    (hpair : ∀ i ∈ I, y/x i ≤ qnum q (n-d-b i))
    (hlow : ∀ i ∈ I, x i ≤ 1 → b i = d)
    (hp : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → b i + b j < n)
    (hU : ∀ A ∈ D, (∏ i ∈ I, disjAvg d (ind (G i)) A) ≤
      ∏ i ∈ I, density q (n-d) (b i)) : False := by
  have hdn : d ≤ n := by nlinarith
  let s := density q n d / y
  let δ := fun i => density q n (b i) * x i
  let L := fun i => loss q n d (b i) s (δ i)
  obtain ⟨hs,hδ,hL,hc,hK,hvar,hlt⟩ := mixed_params I b x (field_split K)
    hd hm hn hy hprod hex hb hh hmin (fun i hi => (hg i hi).trans (dens_le _)) hpair hlow hp
  have hvar' (i) (hi : i ∈ I) : (δ i * L i)^2*s/(1-s) =
      FT.odds K (Dual K V) d * FT.odds K (Dual K V) (b i) * (δ i * (1-δ i)) := by
    simp only [FT.odds,Subspace.dual_finrank_eq]
    exact hvar i hi
  exact hlt.not_ge (scaled_projection I D b G s δ L _ (by omega)
    (by rw [Subspace.dual_finrank_eq]; exact hdn)
    (fun i hi => by have := hb i hi; omega)
    (fun i hi => by rw [Subspace.dual_finrank_eq]; have := hh i hi; omega)
    hs hpiv hδ hg hL hc hK hvar' hU).1


/-- Only slots at or below the star density are replaced by upper shadows.
The pivot is chosen by ratio, independently of rank. -/
theorem contradiction (H : Critical F S) (hi : i ∈ S)
    (ih : Bound K (S.erase i)) (hr : 3 ≤ S.card)
    (ha : a < n) (hd : 2 ≤ n-a) (hn : (S.card-1)*(n-a) < n)
    (hm : a ≤ (S.card-1)*(n-a)) (hk : ∀ j ∈ S, n-a+2 ≤ k j ∧ k j ≤ a)
    (hlo : ratio (F i) < 1) (hmin : ∀ j ∈ S, ratio (F i) ≤ ratio (F j))
    (hhi : ∃ j ∈ S, 1 < ratio (F j)) : False := by
  let I := S.erase i
  let l := rank a F
  have hI : I.card = S.card-1 := card_erase_of_mem hi
  have sub : I ⊆ S := erase_subset ..
  have hli (j) (hj : j ∈ I) : n-a+2 ≤ l j ∧ l j ≤ a := by
    have h := hk j (sub hj)
    have h' := rank_bounds (F := F) j h.2
    exact ⟨h.1.trans h'.1, h'.2⟩
  have hU := project_avg ih (shadow a (F i)) ha
    (fun j hj => ⟨by have := (hli j hj).1; omega, (hli j hj).2⟩)
    (by rw [card_erase_of_mem hi]; exact hm) (pivot_cross H hi a l)
  have hpos := H.pos hi
  have hlarge := H.large
  rw [← mul_prod_erase _ _ hi] at hlarge
  have hpiv := target_le H hi ha (hk i hi).2
  rw [show rank a F i = a from ite_eq_left hlo.le] at hpiv
  apply incompatible I (dualFam (shadow a (F i))) (fun j => n-l j)
    (fun j => dualFam (shadow (l j) (F j))) (fun j => ratio (F j))
    (y := 1 / ratio (F i)) hd (by omega) (by rw [hI]; exact hn)
  · exact (one_lt_div hpos).mpr hlo
  · rw [div_le_iff₀ hpos,mul_comm]
    exact hlarge
  · obtain ⟨j,hj,he⟩ := hhi
    exact ⟨j,mem_erase.mpr ⟨fun e => (hlo.trans he).ne (congrArg (fun t => ratio (F t)) e.symm),hj⟩,he⟩
  · intro j hj
    exact Nat.sub_le_sub_left (hli j hj).2 _
  · intro j hj
    have := hli j hj
    omega
  · intro j hj
    rw [one_div, one_div, inv_inv]
    exact hmin j (sub hj)
  · rwa [one_div, div_inv_eq_mul]
  · exact fun j hj => target_le H (sub hj) ha (hk j (sub hj)).2
  · exact fun j hj => pair_limit H hi (sub hj) (mem_erase.mp hj).1 hlo.le ha
      (hk i hi).2 (by have := hk j (sub hj); omega) (hk j (sub hj)).2
  · intro j _ hj
    exact congrArg (n - ·) (show l j = a from ite_eq_left hj)
  · intro j hj t ht hne
    have h1 := hk j (sub hj)
    have h2 := hk t (sub ht)
    exact pair_sum H (sub hj) (sub ht) hne (by omega) (by omega) h1.2 h2.2
  · rw [Nat.sub_sub_self ha.le]
    exact hU

end Mixed
end FT
