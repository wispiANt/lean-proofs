module

public import Myers.Initial
public import Myers.Deletion

@[expose] public section

/-! Initial segments on either side of the interior and their overlaps. -/
namespace Myers.Three
open Finset
variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]

def minima : Finset (Fin n) := {v | deg r univ v = 0}
def coreSet : Finset (Fin n) := (minima r ∪ minima (fl r))ᶜ

theorem free_reverse (W : Finset (Fin n)) : free (fl r) 4 W = free r 4 W := by
  ext s
  simp only [free,mem_filter,fl]
  exact and_congr_right fun _ => ⟨fun h x hx y hy => h y hy x hx,fun h x hx y hy => h y hy x hx⟩

theorem core_reverse : coreSet (fl r) = coreSet r := by
  unfold coreSet
  rw [union_comm]

theorem extreme (ha : Acyclic r) (q : ℕ) (hq : q < #(minima r)+3) :
    #(minima r)*q.choose 3 + (∑ v ∈ coreSet r, (q-deg r univ v).choose 3) +
      #(free r 4 (coreSet r)) ≤
      3*(q+1).choose 4 + #(free r 4 (minima r ∪ coreSet r)) := by
  let H := minima r
  let Y := coreSet r
  let W := H ∪ Y
  have src (u) (hu : u ∈ H) : source r W u := by
    intro v _ e
    have le : 0 < deg r univ u := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    exact le.ne (mem_filter.mp hu).2.symm
  have e := initial r ha q 3 W H (Or.inr ⟨by decide,subset_union_left,hq,src⟩)
  have dis : Disjoint H Y := disjoint_left.mpr fun x hx hy =>
    mem_compl.mp hy (mem_union.mpr (Or.inl hx))
  have sub : W \ H = Y := by
    ext x
    simp only [W,mem_sdiff,mem_union]
    have : x ∈ H → x ∉ Y := fun hx => disjoint_left.mp dis hx
    tauto
  have deg_eq (v) : deg r W v = deg r univ v := by
    unfold deg
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and]
    refine and_iff_right_of_imp fun hx => ?_
    by_cases he : x ∈ H
    · exact mem_union.mpr (.inl he)
    have pos : 0 < deg (fl r) univ x := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine mem_union.mpr (.inr (mem_compl.mpr ?_))
    exact fun a => (mem_union.mp a).elim he (fun h => pos.ne (mem_filter.mp h).2.symm)
  simp only [deg_eq] at e
  rw [sub,show W = H ∪ Y from rfl,sum_union dis] at e
  have ee : (∑ v ∈ H, (q-deg r univ v).choose 3) = #H * q.choose 3 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun v hv => by rw [show deg r univ v = 0 from (mem_filter.mp hv).2,Nat.sub_zero]
  rw [ee] at e
  exact e

variable (π : Equiv.Perm (Fin n))

theorem free_red (W : Finset (Fin n)) :
    free (Blue π) 4 W ⊆ fam (Red π) 3 := by
  intro s hs
  obtain ⟨h,hb⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩,?_⟩
  intro x hx y hy hxy
  have hne := π.injective.ne hxy.ne
  exact ⟨hxy,lt_of_not_ge fun he => hb x hx y hy ⟨hxy,he.lt_of_ne hne.symm⟩⟩

theorem overcount (hf : First π) (hn : 4 < n) (H K Y : Finset (Fin n)) :
    #(free (Blue π) 4 (H ∪ Y)) + #(free (Blue π) 4 (K ∪ Y)) ≤
    tot (Red π) 3 univ + #(free (Blue π) 4 Y) + #(H ∩ K)*(n/3).choose 3 := by
  let P := free (Blue π) 4 (H ∪ Y)
  let Q := free (Blue π) 4 (K ∪ Y)
  let V (x : Fin n) := {s ∈ fam (Red π) 3 | x ∈ s}
  have h : P ∩ Q ⊆ free (Blue π) 4 Y ∪ (H ∩ K).biUnion V := by
    intro s hs
    obtain ⟨hp,hq⟩ := mem_inter.mp hs
    obtain ⟨hc,hr⟩ := mem_filter.mp hp
    obtain ⟨hh,he⟩ := mem_powersetCard.mp hc
    have hk := (mem_powersetCard.mp (mem_filter.mp hq).1).1
    by_cases e : s ⊆ Y
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨e,he⟩,hr⟩))
    obtain ⟨x,hx,hxy⟩ := not_subset.mp e
    exact mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨x,mem_inter.mpr ⟨(mem_union.mp (hh hx)).resolve_right hxy,
        (mem_union.mp (hk hx)).resolve_right hxy⟩,mem_filter.mpr ⟨free_red π _ hp,hx⟩⟩))
  have h1 : #(P ∪ Q) ≤ tot (Red π) 3 univ := by
    rw [tot_card (Red π) (fun _ _ e => e.1)]
    exact card_le_card (union_subset (free_red π _) (free_red π _))
  have h2 : #((H ∩ K).biUnion V) ≤ #(H ∩ K)*(n/3).choose 3 := by
    apply (card_biUnion_le).trans
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun x _ => ?_
    exact (Nat.le_add_right _ _).trans (hf.incidence π hn x).le
  have h3 := (card_le_card h).trans (card_union_le _ _)
  change #P + #Q ≤ _
  rw [← card_union_add_card_inter]
  omega

end Myers.Three
