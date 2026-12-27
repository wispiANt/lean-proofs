module

public import PachTardos.BinaryOne
public import PachTardos.One

@[expose] public section
noncomputable section
namespace PT.W
open Finset
variable {n t m : ℕ} {b : Sizes n} {x y z : Word b} {A B : Row b}
  {i : Fin n} {a : Fin (b i)} {I : Finset (Fin n)}
variable {J E F : Finset (Fin n)} {u w : Word b} {r s : ℕ}

lemma fair_binary (hb : valid b) : fair (prob b) = binary b := by
  ext j
  have hj := hb.2 j
  have hn : (b j : ℝ) ≠ 0 := by exact_mod_cast (show b j ≠ 0 by omega)
  rw [mem_fair,mem_binary,prob,div_eq_div_iff hn (by norm_num)]
  simp [eq_comm]
  norm_cast

lemma best_binary (hb : valid b) (hI : best (prob b) I m) (hf : ¬ binary b ⊆ I) :
    I ⊆ binary b := by
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hf
  rw [← fair_binary hb] at hj ⊢
  exact fun k hk => mem_fair.mpr (le_antisymm ((prob_capped hb).2 k).2
    ((mem_fair.mp hj).ge.trans (hI.2 k hk j hj')))

lemma odds_bit (hb : valid b) (hi : i.val < (binary b).card) : odds (prob b) i = 1 := by
  have hh : i ∈ fair (prob b) := by
    rw [fair_first (prob_capped hb),first_mem,fair_binary hb];exact hi
  rw [odds,mem_fair.mp hh];norm_num

lemma free_limit (hb : valid b) (ht : 2 ≤ t) (hw : wins (prob b) t r) :
    (binary b).card ≤ t+2*r+1 := by
  by_contra! h
  have hn : (binary b).card ≤ n := by simpa using (binary b).card_le_univ
  let j : Fin n := ⟨t+2*r+1,by omega⟩
  exact (fair_rise (prob_capped hb) ht (k := r) (b := j) (by dsimp [j];omega)
    (odds_bit hb h)).not_ge (hw.2 (r+1) (by omega))

lemma free_unique (hb : valid b) (hI : best (prob b) I m)
    (hs : (binary b).card ≤ m+1) {j : Fin n} (hj : j ∈ binary b) (hj' : j ∉ I) :
    binary b = insert j I := by
  have hh := best_binary hb hI (fun h => hj' (h hj))
  exact (eq_of_subset_of_card_le (insert_subset hj hh) (by rwa [card_insert_of_notMem hj',hI.1])).symm

lemma same_row (hb : valid b) (ht : 2 ≤ t) (hw : wins (prob b) t r)
    (hI : best (prob b) (insert i J) (t+2*r)) (p : Pair t A A u i a J z r r) :
    ∃ v, A = ball (insert i J) v r := by
  obtain ⟨x,hx,hx',_⟩ := p.exists_boundary z
  obtain ⟨y,hy,hy',hxy,ho⟩ := p.neighbor hx hx' Pattern.refl
  refine ⟨_,p.recover (x i) ?_⟩
  intro w hw' he
  by_cases h : Pattern (insert i J) w x
  · exact p.connected (.inl ht) hw' he hx hx' h
  unfold Pattern at h
  push Not at h
  obtain ⟨j,hj,hb',hne⟩ := h
  have hh := free_unique hb hI (free_limit hb ht hw) (mem_binary.mpr hb') hj
  refine (p.connected (.inl ht) hw' he hy hy' ?_).trans hxy.symm
  intro k hk hbk
  have hm := mem_binary.mpr hbk
  rw [hh] at hm
  have e := (mem_insert.mp hm).resolve_right hk
  subst k
  have := ho j hj
  omega

theorem reverse_same (hb : valid b) (ht : 2 ≤ t) (hw : wins (prob b) t r)
    (hI : best (prob b) I (t+2*r)) (hc : agree t A A)
    (he : compress u i a A = ball I z r) : ∃ v, A = ball I v r := by
  by_cases hi : i ∈ I
  · have hh : Pair t A A u i a (I.erase i) z r r :=
      ⟨hb.2,by omega,notMem_erase _ _,by rw [card_erase_add_one hi,hI.1];omega,
        hc,by rwa [insert_erase hi],by rwa [insert_erase hi]⟩
    simpa only [insert_erase hi] using same_row hb ht hw (by rwa [insert_erase hi]) hh
  exact ⟨z,reverse_free hi he⟩
end PT.W
