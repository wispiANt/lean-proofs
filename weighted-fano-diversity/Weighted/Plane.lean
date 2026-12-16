module

public import Weighted.Structure

@[expose] public section
open Finset
namespace Weighted
variable {n : ℕ} {H : Family n} {x y : Fin n}

lemma incidences (F : Family n) (S : PointSet n) :
    ∑ x ∈ S, deg F x = ∑ T ∈ F, #(S ∩ T) := by
  simp only [deg,card_filter,show ∀ T : PointSet n, S ∩ T = S.filter (· ∈ T) from
    fun T => by ext; simp]
  rw [sum_comm]

lemma TripleSystem.linear (h : TripleSystem H) (hs : 7 ≤ #(supp H))
    (full : ∀ i ∈ supp H, ∀ j ∈ supp H, Linked H i j)
    {P Q : PointSet n} (hp : P ∈ H) (hq : Q ∈ H)
    (xp : x ∈ P) (yp : y ∈ P) (xq : x ∈ Q) (yq : y ∈ Q) (xy : x ≠ y) :
    P = Q := by
  obtain ⟨U,hu,xu,yu⟩ := h.miss x y
  have sub : ∀ T ∈ H, x ∈ T → y ∈ T → T ⊆ insert x (insert y U) := by
    intro T ht xt yt
    obtain ⟨a,b,xa,xb,ab,rfl⟩ := split3 (h.size _ ht) xt
    have m := hit3 h.meet hu ht
    simp only [mem_insert,mem_singleton] at yt
    simp only [insert_subset_iff,singleton_subset_iff,mem_insert]
    grind
  let R := insert x (insert y U)
  have hh : 2 ≤ #(supp H \ R) := by
    have := card_insert_le x (insert y U)
    have := card_insert_le y U
    have := h.size U hu
    have := card_le_card_sdiff_add_card (s := supp H) (t := R)
    unfold R at *
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp hh
  obtain ⟨sa,ra⟩ := mem_sdiff.mp ha
  obtain ⟨sb,rb⟩ := mem_sdiff.mp hb
  obtain ⟨V,hv,av,bv⟩ := full a sa b sb
  have meet : ∀ T ∈ H, T ⊆ R → ∃ c ∈ T, V = {a,b,c} := by
    intro T ht tr
    obtain ⟨c,d,ac,ad,cd,e⟩ := split3 (h.size _ hv) av
    rw [e] at bv hv
    have m := hit3 h.meet ht hv
    have an : a ∉ T := fun ha => ra (tr ha)
    have bn : b ∉ T := fun hb => rb (tr hb)
    simp only [mem_insert,mem_singleton] at bv
    rcases bv with rfl|rfl|rfl
    · contradiction
    · exact ⟨d,by tauto,e⟩
    exact ⟨c,by tauto,by rw [e,pair_comm]⟩
  obtain ⟨c,cu,ev⟩ := meet U hu (by unfold R; intro i hi; simp [hi])
  have eq : ∀ T ∈ H, x ∈ T → y ∈ T → T = {x,y,c} := by
    intro T ht xt yt
    have tr := sub T ht xt yt
    rw [ev] at hv
    have ct : c ∈ T := by
      have := hit3 h.meet ht hv
      exact this.resolve_left (fun e => ra (tr e)) |>.resolve_left (fun e => rb (tr e))
    symm
    apply eq_of_subset_of_card_le (by intro i hi; simp only [mem_insert,mem_singleton] at hi; grind)
    rw [h.size _ ht]
    exact (card_eq_three.mpr ⟨x,y,c,xy,by grind,by grind,rfl⟩).ge
  exact (eq P hp xp yp).trans (eq Q hq xq yq).symm

theorem TripleSystem.plane (h : TripleSystem H) (hs : 7 ≤ #(supp H))
    (full : ∀ i ∈ supp H, ∀ j ∈ supp H, Linked H i j) : Plane H := by
  have pair : ∀ i ∈ supp H, ∀ j ∈ supp H, i ≠ j →
      ∃! T, T ∈ H ∧ i ∈ T ∧ j ∈ T := by
    intro i hi j hj ij
    obtain ⟨T,ht,it,jt⟩ := full i hi j hj
    exact ⟨T,⟨ht,it,jt⟩,fun U hu =>
      h.linear hs full hu.1 ht hu.2.1 hu.2.2 it jt ij⟩
  have point : ∀ i ∈ supp H, deg H i = 3 ∧ #(supp H) = 7 := by
    intro i hi
    let F := H.filter (fun X => i ∈ X)
    have mp : ∀ j ∈ (supp H).erase i, deg F j = 1 := by
      intro j hj
      obtain ⟨ji,sj⟩ := mem_erase.mp hj
      obtain ⟨T,ht,uniq⟩ := pair i hi j sj ji.symm
      apply card_eq_one.mpr
      refine ⟨T,?_⟩
      ext U
      simp only [F,mem_filter,mem_singleton]
      exact ⟨fun m => uniq _ ⟨m.1.1,m.1.2,m.2⟩,by rintro rfl; exact ⟨⟨ht.1,ht.2.1⟩,ht.2.2⟩⟩
    have e := incidences F ((supp H).erase i)
    rw [sum_congr rfl mp, sum_const, smul_eq_mul,mul_one,card_erase_of_mem hi] at e
    have f : ∀ T ∈ F, #((supp H).erase i ∩ T) = 2 := by
      intro T ht
      obtain ⟨t,it⟩ := mem_filter.mp ht
      have ee : (supp H).erase i ∩ T = T.erase i := by
        ext z
        simp only [mem_inter,mem_erase]
        exact ⟨fun m => ⟨m.1.1,m.2⟩,fun m => ⟨⟨m.1,in_supp t m.2⟩,m.2⟩⟩
      rw [ee,card_erase_of_mem it,h.size _ t]
    rw [sum_congr rfl f,sum_const,smul_eq_mul] at e
    obtain ⟨U,hu,iu,-⟩ := h.miss i i
    have u : U ⊆ (supp H).erase i := fun j hj =>
      mem_erase.mpr ⟨by grind,in_supp hu hj⟩
    have v := incidences F U
    rw [sum_congr rfl (fun j hj => mp j (u hj)),sum_const,smul_eq_mul,mul_one,h.size U hu] at v
    have le : #F ≤ 3 := by
      rw [v,card_eq_sum_ones]
      apply sum_le_sum
      intro T ht
      exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp
        (h.meet U hu T (mem_filter.mp ht).1))
    change #F = 3 ∧ _
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #(supp H))
  have sev := (point i hi).2
  have reg := fun j hj => (point j hj).1
  refine ⟨h,sev,?_,reg,pair⟩
  have e := incidences H (supp H)
  rw [sum_congr rfl reg,sum_const,smul_eq_mul,sev,
      sum_congr rfl (fun T ht => by rw [inter_eq_right.mpr (in_supp ht),h.size T ht] :
        ∀ T ∈ H, #(supp H ∩ T) = 3),sum_const,smul_eq_mul] at e
  omega
end Weighted
