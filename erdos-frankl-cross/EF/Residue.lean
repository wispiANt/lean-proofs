module

public import EF.Induction
public import EF.Single

@[expose] public section

/-! Nondivisible diagonal step. No independence assumptions.
The smaller bounds are invoked on two different subfamilies. -/
open Finset
namespace EF
variable {n r t u : ℕ} {F : Family (n+1)}

theorem lift_union (X : Fin r → PointSet n) :
    liftSet (univ.biUnion X) = univ.biUnion (fun i => liftSet (X i)) := by
  ext x
  by_cases hx : x = Fin.last n
  · subst x; simp
  obtain ⟨y,rfl⟩ := Fin.eq_castSucc_of_ne_last hx
  simp

theorem tight_absent (h : UnionBound (u+1) (fun _ : Fin r => F))
    (X : Fin r → PointSet n) (hx : ∀ i, X i ∈ absent F)
    (htight : u < (univ.biUnion X).card) (i : Fin r) : X i ∉ present F := by
  intro hi
  let Y := fun j => if j = i then withLast (X j) else liftSet (X j)
  have hY (j) : Y j ∈ F := by
    by_cases he : j = i
    · subst j; simpa [Y] using mem_present.mp hi
    simpa [Y,he] using mem_absent.mp (hx j)
  have hsub : withLast (univ.biUnion X) ⊆ univ.biUnion Y := by
    rw [withLast,lift_union]
    apply insert_subset
    · exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [Y,withLast]⟩
    intro x hx'
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx'
    refine mem_biUnion.mpr ⟨j,hj,?_⟩
    unfold Y
    split
    · exact mem_insert_of_mem he
    exact he
  have hh := (card_le_card hsub).trans (h Y hY)
  rw [withLast,card_insert_of_notMem (last_out _),liftSet,card_map] at hh
  omega

theorem tight_sum (h : UnionBound (u+1) (fun _ : Fin r => F)) (hr : Right F)
    (X : Fin r → PointSet n) (hx : ∀ i, X i ∈ absent F)
    (htight : u < (univ.biUnion X).card) : (∑ i, (X i).card) = u+1 := by
  let Y := fun i => liftSet (X i)
  obtain ⟨d,hd,hc⟩ := prefix_of_right (fun _ => hr) h Y fun i => mem_absent.mp (hx i)
  by_cases hz : d = 0
  · subst d
    have he : suffix (n+1) 0 = ∅ := card_eq_zero.mp (card_suffix (Nat.zero_le _))
    simp [he,Y,liftSet] at hc
    have := card_biUnion_le (s := univ) (t := X)
    omega
  let W := suffix (n+1) d
  have hw : Fin.last n ∈ W := mem_suffix.mpr (by simp;omega)
  have hwc : (W.erase (Fin.last n)).card = d-1 := by
    rw [card_erase_of_mem hw]; exact congrArg (· - 1) (card_suffix hd)
  have sub : liftSet (univ.biUnion X) ⊆ W.erase (Fin.last n) ∪
      univ.biUnion (fun i => Y i \ W) := by
    intro x hmem
    have hn : x ≠ Fin.last n := by rintro rfl; exact last_out _ hmem
    by_cases he : x ∈ W
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨hn,he⟩))
    rw [lift_union] at hmem
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hmem
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hx,he⟩⟩))
  have bound := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  rw [liftSet,card_map,hwc] at bound
  unfold W at bound
  omega

def keep (F : Family (n+1)) (P : PointSet n → Prop) [DecidablePred P] :=
  present F ∪ (absent F).filter P

theorem keep_union (hd : Downward F) (hr : Right F)
    (h : UnionBound (u+1) (fun _ : Fin r => F))
    (P : PointSet n → Prop) [DecidablePred P]
    (hp : ∀ X : Fin r → PointSet n, (∀ i, P (X i)) → (∑ i, (X i).card) ≠ u+1) :
    UnionBound u (fun _ : Fin r => keep F P) := by
  intro X hx
  by_contra! hbad
  have ha (i) : X i ∈ absent F := (mem_union.mp (hx i)).elim
    (fun he => hd.nested he) (fun he => (mem_filter.mp he).1)
  have hh (i) : P (X i) := (mem_filter.mp ((mem_union.mp (hx i)).resolve_left
    (tight_absent h X ha hbad i))).2
  exact hp X hh (tight_sum h hr X ha hbad)

def lowRanks (F : Family (n+1)) (r u : ℕ) := keep F (fun A => A.card ≤ u/r)
def highRanks (F : Family (n+1)) (r u : ℕ) := keep F (fun A => ¬ A.card ≤ u/r)

theorem residue_split (hd : Downward F) (hr : Right F) (hrp : 0 < r)
    (h : UnionBound (u+1) (fun _ : Fin r => F)) (hnd : ¬r ∣ (u+1)) :
    UnionBound u (fun _ : Fin r => lowRanks F r (u+1)) ∧
    UnionBound u (fun _ : Fin r => highRanks F r (u+1)) ∧
    (lowRanks F r (u+1)).card + (highRanks F r (u+1)).card = F.card := by
  refine ⟨keep_union hd hr h _ ?_,keep_union hd hr h _ ?_,?_⟩
  · intro X hx he
    have hh := sum_le_sum (s := univ) (fun i _ => hx i)
    rw [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hh
    exact hnd ⟨_,le_antisymm hh (Nat.mul_div_le _ _)⟩
  · intro X hx he
    have hh := sum_le_sum (s := univ) (fun i _ => Nat.succ_le_of_lt (lt_of_not_ge (hx i)))
    rw [he,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm] at hh
    exact (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le hrp).mpr hh)
  · have hun : lowRanks F r (u+1) ∪ highRanks F r (u+1) = absent F := by
      ext A
      have := fun h : A ∈ present F => hd.nested h
      simp only [lowRanks,highRanks,keep,mem_union,mem_filter]
      tauto
    have hint : lowRanks F r (u+1) ∩ highRanks F r (u+1) = present F := by
      ext A
      simp only [lowRanks,highRanks,keep,mem_inter,mem_union,mem_filter]
      tauto
    rw [← card_union_add_card_inter,hun,hint,← section_card]

theorem D_residue (ht : t ≤ n) (hr : 0 < r) (hnd : ¬r ∣ (n+1-t)) :
    D r (n+1) t = 2 * D r n t := by
  have hu : n+1-t = n-t+1 := by omega
  rw [hu] at hnd
  have eq : (n-t+1)/r = (n-t)/r := by
    apply Nat.div_eq_of_lt_le
    · exact (Nat.div_mul_le_self _ _).trans (by omega)
    · have hh := Nat.lt_mul_div_succ (n-t) hr
      rw [Nat.mul_comm] at hh
      exact lt_of_le_of_ne hh (fun he => hnd ⟨_,he.trans (Nat.mul_comm _ _)⟩)
  have en (a : ℕ) (ha : a ∈ range ((n-t)/r+1)) :
      single (1 : ℕ) r (n+1) t a = 2 * single (1 : ℕ) r n t a := by
    have hb := (Nat.le_div_iff_mul_le hr).mp (Nat.lt_succ_iff.mp (mem_range.mp ha))
    rw [Nat.mul_comm] at hb
    unfold single
    rw [show n+1-t-r*a = n-t-r*a+1 by omega,pow_succ',mul_assoc]
  unfold D
  rw [hu,eq]
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup (range ((n-t)/r+1)) ⟨0,by simp⟩
    (single (1 : ℕ) r (n+1) t)
  obtain ⟨j,hj,ej⟩ := exists_mem_eq_sup (range ((n-t)/r+1)) ⟨0,by simp⟩
    (single (1 : ℕ) r n t)
  apply le_antisymm
  · rw [ei,en i hi]
    exact Nat.mul_le_mul_left _ (le_sup hi)
  rw [ej,← en j hj]
  exact le_sup hj

theorem residue_bound (ht : t ≤ n) (hr : 0 < r) (hnd : ¬r ∣ (n+1-t))
    (hd : Downward F) (hs : Right F) (h : UnionBound (n+1-t) (fun _ : Fin r => F))
    (ih : ∀ G : Family n, UnionBound (n-t) (fun _ : Fin r => G) → G.card ≤ D r n t) :
    F.card ≤ D r (n+1) t ∧ (F.card = D r (n+1) t →
      (lowRanks F r (n+1-t)).card = D r n t ∧ (highRanks F r (n+1-t)).card = D r n t) := by
  rw [D_residue ht hr hnd]
  have hu : n+1-t = n-t+1 := by omega
  rw [hu] at h hnd ⊢
  obtain ⟨hl,hh,he⟩ := residue_split hd hs hr h hnd
  have := ih _ hl
  have hhi := ih _ hh
  omega
end EF
