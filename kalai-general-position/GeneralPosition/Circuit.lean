module

public import GeneralPosition.Deletion

@[expose] public section

open Set Module
namespace Cascade
variable {α E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {v : α → E} {U A : Finset α}

/-- Uniform independence up to the dimension of the row quotient. -/
def UniformRow (v : α → E) (U : Finset α) : Prop :=
  ∀ B ⊆ U, B.card ≤ finrank ℝ E → LinearIndependent ℝ (fun i : ↥B => v i.val)

def Circuit (v : α → E) (A : Finset α) : Prop :=
  A.card = finrank ℝ E + 1 ∧ ∃ w : α → ℝ, (∀ i ∈ A, 0 < w i) ∧ ∑ i ∈ A, w i • v i = 0

omit [FiniteDimensional ℝ E] in
theorem UniformRow.indep (h : UniformRow v U) (ha : A ⊆ U)
    (hc : A.card ≤ finrank ℝ E) {w : α → ℝ} (hw : ∑ i ∈ A, w i • v i = 0) :
    ∀ i ∈ A, w i = 0 := by
  intro i hi
  exact Fintype.linearIndependent_iff.mp (h A ha hc) (fun j => w j.val)
    ((Finset.sum_coe_sort A (fun j => w j • v j)).trans hw) ⟨i,hi⟩

theorem UniformRow.extract (h : UniformRow v U) {w : α → ℝ} (hw : ∀ i ∈ U, 0 ≤ w i)
    (hs : ∑ i ∈ U, w i • v i = 0) {u : α} (hu : u ∈ U) (hp : 0 < w u) :
    ∃ A ⊆ U, u ∈ A ∧ Circuit v A := by
  classical
  let D := U.erase u
  obtain ⟨T,ht,inst,b,hc,hb,he⟩ := conic_reduce (D : Set α)
    (fun i => v i.val) (fun i => w i.val)
    (fun i => hw _ (Finset.mem_erase.mp i.property).2)
  let S := (Set.toFinite T).toFinset
  have hsub : S ⊆ D := fun i hi => ht (by simpa [S] using hi)
  have hn : u ∉ S := fun h => Finset.notMem_erase u U (hsub h)
  let B := insert u S
  let c := fun i => if hi : i ∈ T then b ⟨i,hi⟩ else w i
  have hu' : u ∉ T := by simpa [S] using hn
  have hcu : 0 < c u := by simpa [c,hu'] using hp
  have hU : B ⊆ U := Finset.insert_subset hu (hsub.trans (Finset.erase_subset _ _))
  have hB : u ∈ B := Finset.mem_insert_self ..
  have hz : ∑ i ∈ B, c i • v i = 0 := by
    rw [Finset.sum_insert hn,show c u = w u by simp [c,hu']]
    have hh : ∑ i ∈ S, c i • v i = ∑ i ∈ D, w i • v i := by
      rw [Finset.sum_subtype S (p := fun i => i ∈ T) (by simp [S]),
        ← Finset.sum_coe_sort D]
      exact (Finset.sum_congr rfl fun i _ => by simp [c,i.property]).trans he
    rw [hh]; exact (Finset.add_sum_erase U (fun i => w i • v i) hu).trans hs
  have heq : B.card = finrank ℝ E + 1 := by
    have hgt : finrank ℝ E < B.card :=
      lt_of_not_ge fun hle => hcu.ne' (h.indep hU hle hz u hB)
    have hct : S.card = T.ncard := (ncard_eq_toFinset_card _ (Set.toFinite T)).symm
    have hcb : B.card = S.card+1 := Finset.card_insert_of_notMem hn
    omega
  refine ⟨B,hU,hB,heq,c,?_,hz⟩
  intro i hi
  by_cases hiu : i = u
  · exact hiu.symm ▸ hcu
  have hit : i ∈ T := by simpa [B,S,hiu] using hi
  have hnn : 0 ≤ c i := by simpa [c,hit] using hb ⟨i,hit⟩
  refine hnn.lt_of_ne fun h0 => ?_
  have hs' : ∑ j ∈ B.erase i, c j • v j = 0 := by
    rw [Finset.sum_erase_eq_sub hi,hz,← h0,zero_smul,sub_zero]
  exact hcu.ne' (h.indep ((Finset.erase_subset i B).trans hU)
    (by rw [Finset.card_erase_of_mem hi, heq]; omega) hs' u
    (Finset.mem_erase.mpr ⟨Ne.symm hiu,hB⟩))

theorem UniformRow.positive_span (h : UniformRow v U) (ha : A ⊆ U)
    (hc : Circuit v A) (y : E) : ∃ w : α → ℝ, (∀ i ∈ A, 0 ≤ w i) ∧ ∑ i ∈ A, w i • v i = y := by
  classical
  obtain ⟨hs,b,hb,hz⟩ := hc
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let D := A.erase u
  have hd : D.card = finrank ℝ E := by simp [D,Finset.card_erase_of_mem hu,hs]
  have he := h D ((Finset.erase_subset u A).trans ha) hd.le
  have ht : Submodule.span ℝ (Set.range fun i : ↥D => v i.val) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact ((linearIndependent_iff_card_eq_finrank_span.mp he).symm.trans
      ((Fintype.card_coe D).trans hd))
  obtain ⟨a,hav⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (show y ∈ Submodule.span ℝ (Set.range fun i : ↥D => v i.val) by rw [ht]; trivial)
  let c := fun i => if hi : i ∈ D then a ⟨i,hi⟩ else 0
  have hv : ∑ i ∈ A, c i • v i = y := by
    rw [← Finset.sum_subset (Finset.erase_subset u A) (f := fun i => c i • v i)
      (fun i _ hi => by simp [c,show i ∉ D from hi]),← Finset.sum_coe_sort]
    exact (Finset.sum_congr rfl fun i _ => by simp only [c,dite_eq_left (show i.val ∈ D from i.property)]; rfl).trans hav
  obtain ⟨j,_,hj⟩ := A.exists_min_image (fun i => c i / b i) ⟨u,hu⟩
  refine ⟨fun i => c i - c j / b j * b i,fun i hi => ?_,?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ (hb i hi)).mp (hj i hi))
  simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hv,hz,
    smul_zero,sub_zero]

theorem UniformRow.through (h : UniformRow v U) (ha : A ⊆ U)
    (hc : Circuit v A) (u : α) (hu : u ∈ U) : ∃ B ⊆ U, u ∈ B ∧ Circuit v B := by
  classical
  by_cases hn : u ∈ A
  · exact ⟨A,ha,hn,hc⟩
  obtain ⟨w,hw,he⟩ := h.positive_span ha hc (-v u)
  let c := fun i => if i = u then (1:ℝ) else if i ∈ A then w i else 0
  refine h.extract (w := c) ?_ ?_ hu (by simp [c])
  · intro i _
    unfold c
    split_ifs with _ hi
    · exact zero_le_one
    · exact hw i hi
    exact le_rfl
  rw [← Finset.sum_subset (Finset.insert_subset hu ha) (f := fun i => c i • v i)
    (by intro i _ hi; simp at hi; simp [c,hi]),Finset.sum_insert hn]
  have hsum : ∑ i ∈ A, c i • v i = ∑ i ∈ A, w i • v i :=
    Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ u := by rintro rfl; contradiction
      simp [c,hne,hi]
  rw [hsum,he]
  simp [c]

namespace Failure
variable {d r k : ℕ} (f : Failure d r k)

noncomputable def pool := f.finite.toFinset
noncomputable def projected (i : Fin r) (u : Point d) := (f.W i).mkQ (u - f.x)

theorem uniform (i : Fin r) : UniformRow (f.projected i) f.pool := by
  intro B hb hc
  have hsub : (B : Set (Point d)) ⊆ f.U := by
    simpa [pool] using Finset.coe_subset.mpr hb
  have he : (B : Set (Point d)).ncard ≤ rowRank (f.A i) := by
    rw [ncard_coe_finset,← (f.pack.supp i).rank]
    exact hc
  exact f.label_independent i _ hsub he

theorem circuit (i : Fin r) : ∃ A ⊆ f.pool, Circuit (f.projected i) A := by
  classical
  let _ := f.finite.fintype
  obtain ⟨w,⟨hw,he⟩,hn⟩ := f.relation i
  obtain ⟨u,hu⟩ := Function.ne_iff.mp hn
  let c := fun j => if hj : j ∈ f.U then w ⟨j,hj⟩ else 0
  have hpos : ∀ j ∈ f.pool, 0 ≤ c j := fun j _ => by
    unfold c
    split
    · exact hw _
    exact le_rfl
  have hsum : ∑ j ∈ f.pool, c j • f.projected i j = 0 := by
    rw [Finset.sum_subtype f.pool (p := fun j => j ∈ f.U) (by simp [pool])]
    exact (Finset.sum_congr rfl fun j _ => by
      simp only [c,dite_eq_left j.property]; rfl).trans he
  have hpu : u.val ∈ f.pool := by simp [pool]
  obtain ⟨A,hA,_,hc⟩ := (f.uniform i).extract hpos hsum hpu
    (by simpa [c] using (hw u).lt_of_ne (Ne.symm hu))
  exact ⟨A,hA,hc⟩

theorem circuit_through (i : Fin r) (u : Point d) (hu : u ∈ f.U) :
    ∃ A ⊆ f.pool, u ∈ A ∧ Circuit (f.projected i) A := by
  obtain ⟨A,hA,hc⟩ := f.circuit i
  exact (f.uniform i).through hA hc u (by simpa [pool] using hu)

theorem rank_le_excess (i : Fin r) :
    rowRank (f.A i) ≤ (∑ j, rowRank (f.A j)) - transverse f.X f.x := by
  obtain ⟨A,hA,hc⟩ := f.circuit i
  have h := Finset.card_le_card hA
  rw [hc.1,show f.pool.card = f.U.ncard from (ncard_eq_toFinset_card _ f.finite).symm,
    f.count] at h
  rw [← (f.pack.supp i).rank]
  exact Nat.le_of_succ_le_succ h

end Failure
end Cascade
