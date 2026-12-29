module

public import GeneralPosition.Incidence
public import GeneralPosition.Systems

@[expose] public section

open Finset Classical
namespace Cascade
open Binary

structure Port {d : ℕ} (X : Finset (Point d)) (x : Point d)
    (c : ℕ) (I H : Finset (Point d)) : Prop where
  data : ∃ (s : ℕ) (T : Finset (Point d)) (drop : Point d → Finset (Point d)),
    c ≤ s ∧ T ⊆ I ∧ Design H T drop s (transverse X x) ∧
    ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ∀ b ∈ drop u, b ∈ drop v →
      ∃ M ⊆ insert u (insert v I), b ∉ M ∧ ∃ S, Edge X x M S

variable {d : ℕ} {X : Finset (Point d)} {x : Point d}
  {I S H : Finset (Point d)} {c : ℕ}

theorem Edge.port (h : Edge X x I S) (hg : GeneralPosition X) (hr : c ≤ rowRank (S : Set (Point d)))
    (hh : H ⊆ X \ I)
    (hm : ∀ u ∈ H, ∀ M ⊆ insert u I, ∀ V, Edge X x M V →
      rowRank (S : Set (Point d)) ≤ rowRank (V : Set (Point d))) : Port X x c I H := by
  let s := rowRank (S : Set (Point d))
  let R : Row X x S := ⟨Classical.choice (h.left.chart hg (h.subset.trans h.sub)),
    hg,h.subset.trans h.sub,h.left⟩
  let A := I \ S
  have ha : A ⊆ X \ S := sdiff_subset_sdiff h.sub Subset.rfl
  have hc := h.anchor hg
  have hsize : A.card = s+1 := hc.1.trans (by rw [R.supp.rank])
  have hy (u) (hu : u ∈ H) : u ∉ I := (mem_sdiff.mp (hh hu)).2
  have hU (u) (hu : u ∈ H) : u ∈ X \ S :=
    sdiff_subset_sdiff Subset.rfl h.subset (hh hu)
  choose! a hA _ hb using fun u (hu : u ∈ H) => R.substitute ha hc u (hU u hu)
  let B := fun u => insert u (A.erase (a u))
  have hB (u) (hu : u ∈ H) : B u ⊆ X \ S :=
    insert_subset (hU u hu) ((erase_subset _ _).trans ha)
  have hsub (u) : S ∪ B u ⊆ insert u I := by
    apply union_subset (h.subset.trans (subset_insert ..))
    exact insert_subset_insert _ ((erase_subset _ _).trans sdiff_subset)
  have hd (u) (hu : u ∈ H) : ∃ D : Finset (Point d), ∃ E : R.Change (B u),
      D = E.drop ∧ s+1 ≤ D.card := by
    obtain ⟨E⟩ := R.change_exists (hB u hu) (hb u hu)
    have he : Edge X x (S ∪ B u) E.endpoint :=
      ⟨E.edge.sub,E.edge.size,E.valid,S,h.left,(union_comm ..).trans E.union⟩
    exact ⟨_,E,rfl,by rw [E.drop_size]; exact Nat.succ_le_succ (hm u hu _ (hsub u) _ he)⟩
  choose! D hD using hd
  let T := H.biUnion D
  have hT : T ⊆ S := by
    apply biUnion_subset.mpr
    intro u hu
    obtain ⟨E,he,_⟩ := hD u hu
    exact he.symm ▸ E.inside
  have hinj {u v} (hv : v ∈ H) (he : B u = B v) : u = v := by
    have hu : v ∈ B u := he.symm ▸ mem_insert_self ..
    exact ((mem_insert.mp hu).resolve_right fun h => hy v hv
      (mem_sdiff.mp (mem_erase.mp h).2).1).symm
  refine ⟨s,T,D,hr,hT.trans h.subset,⟨fun u hu => subset_biUnion_of_mem D hu,
    fun u hu => (hD u hu).choose_spec.2,?_,?_⟩,?_⟩
  · have hl := large_classes (R.profile X) T s (by
      intro b hb
      obtain ⟨u,hu,hd⟩ := mem_biUnion.mp hb
      obtain ⟨E,he,hc⟩ := hD u hu
      refine ⟨D u,subset_biUnion_of_mem D hu,hc,?_⟩
      rw [he] at hd ⊢
      exact fun _ hx => E.tied hx hd)
    have hp := R.toChart.profile_excess h.left (h.subset.trans h.sub)
    exact hl.trans (Nat.mul_le_mul_left _ ((excess_mono _ hT).trans
      ((Nat.le_add_right ..).trans hp)))
  · intro b z hn
    rw [← hsize]
    apply card_le_card_of_injOn a
    · intro u hu; simp only [mem_coe,mem_filter] at hu; exact hA u hu.1
    intro u hu v hv he
    simp only [mem_coe,mem_filter] at hu hv
    obtain ⟨hu,hb,hz⟩ := hu
    obtain ⟨hv,hb',hz'⟩ := hv
    obtain ⟨E,he',_⟩ := hD u hu
    obtain ⟨F,hf,_⟩ := hD v hv
    rw [he'] at hb hz
    rw [hf] at hb' hz'
    apply hinj hv
    apply E.separate F _ hb hz hb' hz' hn
    have hs : B u ∪ B v ⊆ insert u (insert v (A.erase (a v))) := by
      simp only [B,he]
      intro b hb
      simp at hb ⊢
      tauto
    apply (card_le_card hs).trans
    have := card_insert_le u (insert v (A.erase (a v)))
    have hx := card_insert_le v (A.erase (a v))
    rw [card_erase_of_mem (hA v hv),hsize] at hx
    change _ ≤ s+2
    omega
  intro u hu v hv hn b hb hb'
  obtain ⟨E,he,_⟩ := hD u hu
  obtain ⟨F,hf,_⟩ := hD v hv
  rw [he,← E.diff] at hb
  rw [hf,← F.diff] at hb'
  have hne : E.endpoint ≠ F.endpoint := fun heq =>
    hn (hinj hv (by rw [← E.outside,← F.outside,heq]))
  obtain ⟨M,hM,hE⟩ := Edge.between hg E.subset F.subset E.valid F.valid hne
  have hu' : E.endpoint ⊆ insert u I := by
    apply Subset.trans (show E.endpoint ⊆ S ∪ E.endpoint from subset_union_right)
    rw [E.union]
    exact hsub u
  have hv' : F.endpoint ⊆ insert v I := by
    apply Subset.trans (show F.endpoint ⊆ S ∪ F.endpoint from subset_union_right)
    rw [F.union]
    exact hsub v
  exact ⟨M,hM.trans (union_subset (hu'.trans (insert_subset_insert _ (subset_insert ..)))
    (hv'.trans (subset_insert ..))),fun h => (mem_union.mp (hM h)).elim
      (mem_sdiff.mp hb).2 (mem_sdiff.mp hb').2,_,hE⟩

end Cascade
