module

public import TT.Bias

@[expose] public section

/-! Adapted from the companion two-point proof, the two-point module Shortfall.
 Shortfall on any subset of coordinates. A fixed subset suffices since
every coordinate has incidence at most the last coordinate's incidence. -/
namespace TT
open Finset
noncomputable section

variable {n : ℕ}
def Q := 1-P
theorem Q_pos : 0 < Q := sub_pos.mpr P_lt_one
theorem Q_lt_one : Q < 1 := sub_lt_self _ P_pos
theorem Q_add : 1-Q = P := sub_sub_cancel _ _

def wt (d j : ℕ) := Q^j * P^(d-j)
def atom (X : PointSet n) := wt n X.card

theorem wt_pos (d j : ℕ) : 0 < wt d j :=
  mul_pos (pow_pos Q_pos _) (pow_pos P_pos _)

theorem mass_atom (F : Family n) : mass Q F = ∑ X ∈ F, atom X := by
  simp only [mass,Q_add,atom,wt]

def pattern (C X : PointSet n) : Family n := univ.filter fun Y => Y ∩ C = X

theorem mass_pattern {X C : PointSet n} (hs : X ⊆ C) :
    mass Q (pattern C X) = wt C.card X.card := by
  generalize hd : C.card - X.card = d
  induction d generalizing X C with
  | zero =>
    have e : X = C := eq_of_subset_of_card_le hs (by omega)
    subst X
    have he : pattern C C = star C := by ext; simp [pattern,star]
    rw [he,mass_star]
    simp [wt]
  | succ d ih =>
    obtain ⟨i,hi,hx⟩ := not_subset.mp (show ¬ C ⊆ X by
      intro h; have := card_le_card h; omega)
    let L := C.erase i
    have hL : i ∉ L := notMem_erase _ _
    have he : insert i L = C := insert_erase hi
    have hl : X ⊆ L := fun j hj => mem_erase.mpr ⟨by rintro rfl; contradiction,hs hj⟩
    have split : mass Q (pattern C X) + mass Q (pattern C (insert i X)) =
        mass Q (pattern L X) := by
      conv_lhs => rw [← he]
      generalize L = K at hL ⊢
      simp only [mass,pattern,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro Y _
      by_cases hy : i ∈ Y
      · have ne : Y ∩ insert i K ≠ X := fun h =>
          hx (h ▸ (show i ∈ Y ∩ insert i K by simp [hy]))
        have he : Y ∩ insert i K = insert i X ↔ Y ∩ K = X := by
          constructor
          · intro h
            have e := congrArg (fun T => T.erase i) h
            rw [erase_insert hx] at e
            rw [← e]
            ext j
            by_cases hj : j = i <;> simp [hj,hL]
          · intro h
            rw [← h]
            ext j
            by_cases hj : j = i <;> simp [hj,hy]
        simp [ne,he]
      · have he : Y ∩ insert i K = Y ∩ K := by
          ext j
          by_cases hj : j = i <;> simp [hj,hy]
        have hn' : Y ∩ K ≠ insert i X := by
          intro h
          have : i ∈ Y ∩ K := h.symm ▸ mem_insert_self _ _
          exact hy (mem_inter.mp this).1
        simp [he,hn']
    have hcard : L.card = C.card - 1 := card_erase_of_mem hi
    have hc : (insert i X).card = X.card+1 := card_insert_of_notMem hx
    rw [ih hl (by omega), ih (insert_subset hi hs) (by omega)] at split
    unfold wt at split ⊢
    rw [hc, show C.card-(X.card+1) = d by omega, show L.card-X.card = d by omega,
      pow_succ] at split
    rw [hd,pow_succ]
    unfold Q at *
    linarith

def degree (F : Family n) (i : Fin n) := mass Q (F.filter (fun X => i ∈ X))

theorem degree_mono {F : Family n} (hr : Right F) {i j : Fin n} (hi : i ≤ j) :
    degree F i ≤ degree F j := by
  rcases hi.eq_or_lt with rfl | hi
  · exact le_rfl
  let G := F.filter fun X => i ∈ X
  let H := F.filter fun X => j ∈ X
  have hs : shift i j G ⊆ H := by
    intro Y h
    obtain ⟨X,hX,rfl⟩ := mem_image.mp h
    obtain ⟨hf,hx⟩ := mem_filter.mp hX
    by_cases hj : j ∈ X
    · have h : ¬ Shifts i j G X := fun h => h.2.1 hj
      rw [step,ite_eq_right h]
      exact mem_filter.mpr ⟨hf,hj⟩
    have hm : Shifts i j G X := by
      refine ⟨hx,hj,fun h => ?_⟩
      have : i ∈ move i j X := (mem_filter.mp h).2
      simp [move,hi.ne] at this
    rw [step,ite_eq_left hm]
    exact mem_filter.mpr ⟨hr _ hf _ hx j hi hj,mem_insert_self _ _⟩
  exact (mass_shift Q G i j).ge.trans (mass_mono Q_pos Q_lt_one hs)

theorem last_degree (F : Family (n+1)) :
    degree F (Fin.last n) = Q*mass Q (present F) := by
  let G := F.filter fun X => Fin.last n ∈ X
  have ha : absent G = ∅ := by ext; simp [G]
  have hp : present G = present F := by ext; simp [G,withLast]
  change mass Q G = _
  rw [mass_split,ha,hp]
  simp [mass]

theorem incidence (C : PointSet (n+1)) {F : Family (n+1)} (hr : Right F) :
    (∑ X ∈ F, atom X * ((X ∩ C).card:ℝ)) ≤ C.card * degree F (Fin.last n) := by
  calc
    _ = ∑ i ∈ C, degree F i := by
      simp only [degree,mass_atom,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro X _
      rw [← sum_filter,filter_mem_eq_inter,inter_comm C,sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ _i ∈ C, degree F (Fin.last n) := sum_le_sum fun _ _ => degree_mono hr (Fin.le_last _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def level (C : PointSet n) (j : ℕ) : Family n :=
  univ.filter fun X => (X ∩ C).card = j

theorem level_mass (C : PointSet n) (j : ℕ) :
    mass Q (level C j) = C.card.choose j * wt C.card j := by
  have h : ∀ Y ∈ level C j, Y ∩ C ∈ C.powersetCard j :=
    fun Y hy => mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp hy).2⟩
  rw [mass_atom,← sum_fiberwise_of_maps_to (g := fun Y => Y ∩ C) h]
  calc
    _ = ∑ _X ∈ C.powersetCard j, wt C.card j := by
      apply sum_congr rfl
      intro X hx
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
      have he : (level C j).filter (fun Y => Y ∩ C = X) = pattern C X := by
        ext Y
        simp only [level,pattern,mem_filter,mem_univ,true_and]
        exact ⟨And.right,fun h => ⟨by rw [h,hc],h⟩⟩
      rw [he,← mass_atom,mass_pattern hs,hc]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]

def penalty (C : PointSet n) (k : ℕ) (X : PointSet n) :=
  atom X * ((k-(X ∩ C).card:ℕ):ℝ)

theorem truncated_penalty (C : PointSet n) (k l : ℕ) :
    (∑ X : PointSet n with (X ∩ C).card < l, penalty C k X) =
      ∑ j ∈ range l, (C.card.choose j:ℝ)*wt C.card j*((k-j:ℕ):ℝ) := by
  let E := (univ : Family n).filter fun X => (X ∩ C).card < l
  change ∑ X ∈ E, penalty C k X = _
  rw [← sum_fiberwise_of_maps_to (g := fun X => (X ∩ C).card)
    (t := range l) (fun X hx => mem_range.mpr (mem_filter.mp hx).2)]
  apply sum_congr rfl
  intro j hj
  have he : E.filter (fun X => (X ∩ C).card = j) = level C j := by
    ext X
    simp only [E,level,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.symm ▸ mem_range.mp hj,h⟩⟩
  rw [he,← level_mass,mass_atom,sum_mul]
  exact sum_congr rfl fun X hx => by rw [penalty,(mem_filter.mp hx).2]

theorem full_penalty (C : PointSet n) (k : ℕ) :
    (∑ X, penalty C k X) =
      ∑ j ∈ range k, (C.card.choose j:ℝ)*wt C.card j*((k-j:ℕ):ℝ) := by
  let E := (univ : Family n).filter fun X => (X ∩ C).card < k
  have e : ∑ X, penalty C k X = ∑ X ∈ E, penalty C k X := by
    symm
    apply sum_subset (filter_subset _ _)
    intro X hx hn
    have h : k ≤ (X ∩ C).card := le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hx,hh⟩)
    simp [penalty,Nat.sub_eq_zero_of_le h]
  exact e.trans (truncated_penalty C k k)

theorem shortfall (C : PointSet (n+1)) (k : ℕ) {F : Family (n+1)} (hr : Right F) :
    k * mass Q F ≤ C.card * degree F (Fin.last n) +
      ∑ j ∈ range k, (C.card.choose j:ℝ)*wt C.card j*((k-j:ℕ):ℝ) := by
  rw [← full_penalty,mass_atom,mul_sum]
  apply le_trans _ (add_le_add (incidence C hr)
    (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun X _ _ =>
      show 0 ≤ penalty C k X from mul_nonneg (wt_pos _ _).le (Nat.cast_nonneg _))))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro X _
  rw [penalty,← mul_add,mul_comm (k:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (wt_pos _ _).le
  exact_mod_cast (show k ≤ (X ∩ C).card+(k-(X ∩ C).card) by omega)

end
end TT
