module

public import EF.Rigidity

@[expose] public section

open Finset
namespace EF
variable {n r t : ℕ} {F : Family (n+1)}

theorem lift_move (x y : Fin n) (A : PointSet n) :
    liftSet (move x y A) = move x.castSucc y.castSucc (liftSet A) := by
  rw [move,liftSet,map_insert,map_erase]
  rfl

theorem Right.absent (hr : Right F) : Right (EF.absent F) := by
  intro A ha x hx y hxy hy
  apply mem_absent.mpr
  rw [← show move x y A = insert y (A.erase x) from rfl,lift_move]
  exact hr _ (mem_absent.mp ha) _ (cast_in.mpr hx) _ (show x.castSucc < y.castSucc from hxy)
    (mt cast_in.mp hy)

theorem Right.present (hr : Right F) : Right (EF.present F) := by
  intro A ha x hx y hxy hy
  have h1 : x.castSucc ∈ withLast A := mem_insert_of_mem (cast_in.mpr hx)
  have h2 : y.castSucc ∉ withLast A := by simp [withLast,Fin.castSucc_ne_last,hy]
  have hh := hr _ (mem_present.mp ha) _ h1 _ (show x.castSucc < y.castSucc from hxy) h2
  apply mem_present.mpr
  change withLast (move x y A) ∈ F
  rw [withLast,lift_move,move,insert_comm]
  rwa [withLast,erase_insert_of_ne (Fin.castSucc_ne_last x).symm] at hh

theorem keep_down (hd : Downward F) (hs : Right F) (P : PointSet n → Prop) [DecidablePred P] :
    Downward (keep F P) := by
  intro A ha B hb
  by_cases he : A ⊆ B
  · rwa [Subset.antisymm hb he]
  have hA : A ∈ absent F := (mem_union.mp ha).elim
    (fun h => hd.nested h) (fun h => (mem_filter.mp h).1)
  exact mem_union.mpr (.inl (proper_present hd hs hA ⟨hb,he⟩))

theorem keep_right (hs : Right F) (P : ℕ → Prop) [DecidablePred P] :
    Right (keep F (fun A => P A.card)) := by
  intro A ha x hx y hxy hy
  rcases mem_union.mp ha with h|h
  · exact mem_union.mpr (.inl (hs.present A h x hx y hxy hy))
  obtain ⟨ha,hp⟩ := mem_filter.mp h
  refine mem_union.mpr (.inr (mem_filter.mpr ⟨hs.absent A ha x hx y hxy hy,?_⟩))
  rw [card_insert_of_notMem (fun h => hy (mem_erase.mp h).2),card_erase_add_one hx]
  exact hp

theorem free_ball {C : PointSet n} {a : ℕ} (he : present F = absent F)
    (ha : absent F = ball C a) : F = ball (liftSet C) a := by
  apply eq_of_subset_of_card_le (lift_cover C a he ha.subset)
  rw [section_card F,he,ha,← weight_one (ball (liftSet C) a),← weight_one (ball C a),
    weight_ball,weight_ball,liftSet,card_map]
  have := card_finset_fin_le C
  rw [show n+1-C.card = n-C.card+1 by omega,pow_succ',mul_assoc]
  change 2 * _ ≤ _
  omega

def Diagonal (r n t : ℕ) : Prop :=
  ∀ G : Family n, Downward G → Right G → UnionBound (n-t) (fun _ : Fin r => G) →
    G.card ≤ D r n t ∧ (G.card = D r n t →
      ∃ a, r*a ≤ n-t ∧ single (1 : ℕ) r n t a = D r n t ∧
        ∃ C : PointSet n, C.card = t+r*a ∧ G = ball C a)

theorem diagonal_step (ht : t ≤ n) (htp : 1 ≤ t) (hr : 3 ≤ r)
    (hnd : ¬r ∣ (n+1-t)) (ih : Diagonal r n t) : Diagonal r (n+1) t := by
  intro G hd hs hu
  have hrp : 0 < r := by omega
  have eq : n+1-t = n-t+1 := by omega
  rw [D_residue ht hrp hnd]
  rw [eq] at hu hnd ⊢
  obtain ⟨hl,hh,he⟩ := residue_split hd hs hrp hu hnd
  obtain ⟨hll,hel⟩ := ih _ (keep_down hd hs _) (keep_right hs (fun j => j ≤ (n-t+1)/r)) hl
  obtain ⟨hhh,heh⟩ := ih _ (keep_down hd hs _) (keep_right hs (fun j => ¬ j ≤ (n-t+1)/r)) hh
  change (lowRanks G r (n-t+1)).card ≤ _ at hll
  change (highRanks G r (n-t+1)).card ≤ _ at hhh
  refine ⟨by omega,?_⟩
  intro hg
  have el : (lowRanks G r (n-t+1)).card = D r n t := by omega
  have eh : (highRanks G r (n-t+1)).card = D r n t := by omega
  obtain ⟨a,ha,hval,C,hc,hL⟩ := hel el
  obtain ⟨b,_,_,B,hb,hH⟩ := heh eh
  obtain ⟨hfree,hball⟩ := residue_rigid (u := n-t+1) htp hr hd hs hc hb hL hH
  refine ⟨a,by omega,?_,liftSet C,by rw [liftSet,card_map,hc],free_ball hfree hball⟩
  unfold single at hval ⊢
  rw [show n+1-t-r*a = n-t-r*a+1 by clear * - ht ha; omega,pow_succ',mul_assoc,hval]

theorem diagonal_of_divisible (hr : 3 ≤ r) (ht : 1 ≤ t)
    (base : ∀ m ≥ t, r ∣ (m-t) → Diagonal r m t) (hn : t ≤ n) : Diagonal r n t := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : r ∣ (n+1-t)
    · exact base _ hn h
    have le : t ≤ n := by
      by_contra! hh
      exact h (by rw [show n+1-t = 0 by omega];exact dvd_zero _)
    exact diagonal_step le ht hr h (ih le)
end EF
