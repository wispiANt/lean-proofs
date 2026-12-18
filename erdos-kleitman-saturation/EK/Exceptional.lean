module
public import EK.Concentration
public import EK.SliceLimit
public import EK.Tiny
@[expose] public section

open Finset
namespace EK.SliceProof
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {P : Blocks V r} {F : Finset (Finset V)}

/-- In each block a local test may restrict the folded count and may demand
a different number from a witness. We compare with an unrestricted folded test. -/
structure Rule where
  accept : ℕ → Prop
  need : ℕ → ℕ
  gain : ℕ

def z (n y : ℕ) := min y (n-y)

omit [Fintype V] in
def Pays (B : Finset V) (r : ℕ) (q : Rule) : Prop :=
  ∀ t : ℕ, (2*r*q.gain) * (B.powerset.filter fun Y =>
    q.accept (z B.card Y.card) ∧ t ≤ q.need (z B.card Y.card)).card ≤
    (2*r+1) * (B.powerset.filter fun Y => t ≤ z B.card Y.card).card

def plain : Rule := ⟨fun _ => True,id,1⟩

noncomputable def trial (P : Blocks V r) (F : Finset (Finset V)) (q : Fin r → Rule) :=
  univ.filter fun X => (∀ i, (q i).accept (folded P X i)) ∧
    ∃ T ∈ F, ∀ i, count P T i ≤ (q i).need (folded P X i)

theorem slice_comparison (P : Blocks V r) (F : Finset (Finset V)) (q : Fin r → Rule)
    (i : Fin r) (hq : Pays (P.B i) r (q i)) :
    2*r*(q i).gain * (trial P F q).card ≤
      (2*r+1)*(trial P F (Function.update q i plain)).card := by
  let W := P.B i
  let R := Function.update q i plain
  let f := fun X : Finset V => X \ W
  let A := trial P F q
  let D := trial P F R
  let a := fun X => A.filter fun Y => f Y = X
  let b := fun X => D.filter fun Y => f Y = X
  have step (X : Finset V) : 2*r*(q i).gain * (a X).card ≤ (2*r+1) * (b X).card := by
    by_cases he : (a X).Nonempty
    · obtain ⟨Y,hy,hmin⟩ := Finset.exists_min_image (a X)
        (fun Y => (q i).need (folded P Y i)) he
      obtain ⟨hA,hX⟩ := mem_filter.mp hy
      obtain ⟨hacc,T,ht,hT⟩ := (mem_filter.mp hA).2
      let t := (q i).need (folded P Y i)
      have hd : Disjoint X W := hX ▸ (show Disjoint (f Y) W from sdiff_disjoint)
      have h₁ : (a X).card ≤ (W.powerset.filter fun Z =>
          (q i).accept (z W.card Z.card) ∧ t ≤ (q i).need (z W.card Z.card)).card := by
        apply card_le_card_of_injOn (fun Z => Z ∩ W)
        · intro Z hz
          exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
            (mem_filter.mp (mem_filter.mp hz).1).2.1 i,hmin Z hz⟩
        · intro Z hz U hu e
          have he := (mem_filter.mp hz).2.trans (mem_filter.mp hu).2.symm
          change Z \ W = U \ W at he
          ext x
          have a₁ := Finset.ext_iff.mp he x
          have a₂ := Finset.ext_iff.mp (show Z ∩ W = U ∩ W from e) x
          simp only [mem_inter,mem_sdiff] at a₁ a₂
          tauto
      have h₂ : (W.powerset.filter fun Z => t ≤ z W.card Z.card).card ≤ (b X).card := by
        have cut (Z : Finset V) (hz : Z ∈ W.powerset.filter fun Z => t ≤ z W.card Z.card) :
            (X ∪ Z) ∩ W = Z := by
          rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,
            inter_eq_left.mpr (mem_powerset.mp (mem_filter.mp hz).1)]
        apply card_le_card_of_injOn (fun Z => X ∪ Z)
        · intro Z hz
          have hzW := mem_powerset.mp (mem_filter.mp hz).1
          have off (k : Fin r) (hk : k ≠ i) : folded P (X ∪ Z) k = folded P Y k := by
            have ee : (X ∪ Z) ∩ P.B k = Y ∩ P.B k := by
              rw [← hX]
              ext x
              have hh : x ∈ P.B k → x ∉ W := fun hx => disjoint_left.mp (P.sep hk) hx
              have hZ : x ∈ Z → x ∈ W := fun hx => hzW hx
              simp only [f,mem_inter,mem_union,mem_sdiff]
              tauto
            simp only [folded,count,ee]
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,T,ht,?_⟩,?_⟩
          · intro k
            by_cases hk : k = i
            · subst k; simp [R,plain]
            · simpa only [R,Function.update_of_ne hk,off k hk] using hacc k
          · intro k
            by_cases hk : k = i
            · subst k
              simp only [R,Function.update_self,plain,id_eq]
              have ee : folded P (X ∪ Z) i = z W.card Z.card := by
                unfold folded count
                rw [cut Z hz]
                rfl
              rw [ee]
              exact (hT i).trans (mem_filter.mp hz).2
            · simpa only [R,Function.update_of_ne hk,off k hk] using hT k
          · ext x
            have h₃ : x ∈ X → x ∉ W := fun hx => disjoint_left.mp hd hx
            have h₄ : x ∈ Z → x ∈ W := fun hx => hzW hx
            simp only [f,mem_sdiff,mem_union]
            tauto
        · intro Z hz U hu e
          exact (cut Z hz).symm.trans ((congrArg (fun X => X ∩ W) e).trans (cut U hu))
      exact (Nat.mul_le_mul_left _ h₁).trans ((hq t).trans (Nat.mul_le_mul_left _ h₂))
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hc (B : Finset (Finset V)) :
      ∑ X : Finset V, (B.filter fun Y => f Y = X).card = B.card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
      (sum_fiberwise B f (fun _ => (1:ℕ)))
  have h := sum_le_sum (s := univ) (fun X _ => step X)
  unfold a b at h
  rw [← mul_sum,← mul_sum,hc,hc] at h
  exact h

theorem trial_bound (hv : Valid P F) (hr : 0 < r) (q : Fin r → Rule)
    (h : ∀ i, Pays (P.B i) r (q i)) :
    (∏ i, (q i).gain) * (trial P F q).card ≤ 2 * (foldedWins P F).card := by
  have aux (s : Finset (Fin r)) (w : Fin r → Rule)
      (hs : ∀ i ∈ s, w i = q i) (ho : ∀ i ∉ s, w i = plain) :
      (2*r)^s.card * ((∏ i ∈ s, (q i).gain) * (trial P F w).card) ≤
      (2*r+1)^s.card * (foldedWins P F).card := by
    induction s using Finset.induction_on generalizing w with
    | empty =>
      simp only [card_empty,pow_zero,prod_empty,Nat.one_mul]
      apply card_le_card
      intro X hx
      obtain ⟨T,ht,hle⟩ := (mem_filter.mp hx).2.2
      exact hv.wins_of_le ht fun i => by simpa only [ho i (notMem_empty _),plain,id_eq] using hle i
    | @insert i s hi ih =>
      have h₁ := slice_comparison P F w i (by rw [hs i (mem_insert_self _ _)]; exact h i)
      rw [hs i (mem_insert_self _ _)] at h₁
      have h₂ := ih (Function.update w i plain)
        (by
          intro k hk
          rw [Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
          exact hs k (mem_insert_of_mem hk))
        (by
          intro k hk
          by_cases he : k = i
          · subst k; simp
          · rw [Function.update_of_ne he,ho k (by simp [he,hk])])
      rw [card_insert_of_notMem hi,prod_insert hi,pow_succ,pow_succ]
      have e := Nat.mul_le_mul_left ((2*r)^s.card * ∏ i ∈ s, (q i).gain) h₁
      have f := Nat.mul_le_mul_left (2*r+1) h₂
      exact (le_of_eq (by ac_rfl)).trans (e.trans ((le_of_eq (by ac_rfl)).trans
        (f.trans (le_of_eq (by ac_rfl)))))
  have hh := aux univ q (fun _ _ => rfl) (by simp)
  rw [card_univ,Fintype.card_fin] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < 2*r by omega) (n := r))
  exact hh.trans ((Nat.mul_le_mul_right _ (near_one (2*r) r le_rfl (by omega))).trans
    (le_of_eq (by ac_rfl)))

end EK.SliceProof
