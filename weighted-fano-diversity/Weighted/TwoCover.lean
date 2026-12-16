module

public import Weighted.Rigidity

@[expose] public section
open Finset
namespace Weighted
variable {n k : ℕ} {C : ℝ} {H F : Family n} {x y z : Fin n}

def Covers (H : Family n) (x y : Fin n) := ∀ T ∈ H, x ∈ T ∨ y ∈ T

lemma Covers.symm (c : Covers H x y) : Covers H y x :=
  fun _ t => (c _ t).symm

lemma cover_count (c : Covers H x y) :
    #F ≤ 2*delta F + #(residue F H) := by
  classical
  have l : #F ≤ deg F x + deg F y + #(residue F H) := by
    unfold deg residue
    rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,card_eq_sum_ones F]
    apply sum_le_sum
    intro T _
    by_cases h : Contains H T
    · obtain ⟨U,u,s⟩ := h
      have := (c U u).imp (fun g => s g) (fun g => s g)
      split_ifs <;> grind
    rw [ite_eq_left h]; omega
  have := degree_le F x
  have := degree_le F y
  omega

lemma cover_big (p : Scale n k C) (app : Approx n k F H)
    (att : target n k C ≤ score C F) (c : Covers H x y) :
    delta F + 4*extCount n k 3 + #(residue F H) < #F := by
  have l := cover_count (F := F) c
  have a := base_score p att
  have := app.small
  have := p.triples
  have b : (#F : ℝ) ≤ 2*delta F + 10^12*(B n k : ℝ) :=
    by exact_mod_cast (by omega : #F ≤ 2 * delta F + 10^12*B n k)
  have e := p.error
  have lo := p.lo
  have pos : (0:ℝ) < B n k := by exact_mod_cast p.posB
  have mc : C < 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (delta F)]
  have tiny : (10:ℝ)^16 * B n k ≤ A n k := by exact_mod_cast p.tiny
  by_contra! u
  have v : (#F : ℝ) ≤ delta F + 4*(A n k : ℝ) + 2*10^12*(B n k : ℝ) :=
    by exact_mod_cast (by omega : #F ≤ delta F + 4*A n k + 2*10^12*B n k)
  have t := mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ C-1)
  have w := mul_le_mul_of_nonneg_left v (by linarith : 0 ≤ 2-C)
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ (A n k : ℝ) by linarith)]

lemma many (p : Scale n k C) (app : Approx n k F H) (size : ∀ X ∈ F, #X = k)
    (att : target n k C ≤ score C F) (c : Covers H x y)
    (s : ∀ T ∈ side H x, #T = 3) : 5 ≤ #(side H x) := by
  classical
  let G := F.filter fun X => x ∉ X ∧ Contains H X
  have b : #F ≤ deg F x + #G + #(residue F H) := by
    unfold G deg residue
    rw [card_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib,card_eq_sum_ones F]
    apply sum_le_sum
    intro X _
    split_ifs <;> grind
  have l : #G ≤ #(side H x) * extCount n k 3 := by
    apply contained_count (fun X hx => size _ (mem_filter.mp hx).1) s
    intro X hx
    obtain ⟨_,a,T,t,u⟩ := mem_filter.mp hx
    exact ⟨_,side_mem.mpr ⟨t,fun i => a (u i)⟩,u⟩
  have := degree_le F x
  have := cover_big p app att c
  by_contra! e
  have := Nat.mul_le_mul_right (extCount n k 3) (show #(side H x) ≤ 4 by omega)
  omega

lemma no_triangle (p : Scale n k C) (app : Approx n k F H)
    (att : target n k C ≤ score C F) (a : Covers H x y) (b : Covers H x z)
    (c : Covers H y z) : False := by
  classical
  have l : 2 * #F ≤ deg F x + deg F y + deg F z + 2 * #(residue F H) := by
    unfold deg residue
    rw [card_filter,card_filter,card_filter,card_filter,card_eq_sum_ones F,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro T _
    by_cases h : Contains H T
    · obtain ⟨U,u,s⟩ := h
      have g : ∀ i j, Covers H i j → i ∈ T ∨ j ∈ T :=
        fun i j e => (e _ u).imp (fun m => s m) (fun m => s m)
      have := g _ _ a
      have := g _ _ b
      have := g _ _ c
      split_ifs <;> grind
    rw [ite_eq_left h]; omega
  have := degree_le F x
  have := degree_le F y
  have := degree_le F z
  have := app.small
  have v : 2*(#F : ℝ) ≤ 3*delta F + 2*10^12*(B n k : ℝ) :=
    by exact_mod_cast (by omega : 2*#F ≤ 3*delta F + 2*10^12*B n k)
  have pos : (0:ℝ) < B n k := by exact_mod_cast p.posB
  nlinarith [base_score p att,p.error,p.lo,Nat.cast_nonneg (α := ℝ) (delta F)]

lemma unique_cover (p : Scale n k C) (app : Approx n k F H) (size : ∀ X ∈ F, #X = k)
    (att : target n k C ≤ score C F) (a : Covers H x y) (b : Covers H x z) : y = z := by
  by_contra yz
  have m : ¬ Covers H y z := no_triangle p app att a b
  unfold Covers at m
  push Not at m
  obtain ⟨T,t,yt,zt⟩ := m
  have e : ∀ U ∈ side H x, ∃ i ∈ T, U = {y,z,i} := by
    intro U hu
    obtain ⟨u,xu⟩ := side_mem.mp hu
    have yu := (a _ u).resolve_left xu
    have zu := (b _ u).resolve_left xu
    obtain ⟨i,it,iu⟩ := not_disjoint_iff.mp (app.cross _ t _ u)
    refine ⟨i,it,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
    · intro j hj; simp only [mem_insert,mem_singleton] at hj; grind
    exact (app.size _ u).trans (card_eq_three.mpr ⟨y,z,i,yz,by grind,by grind,rfl⟩).ge
  have l := many p app size att a (by
    intro U hu
    obtain ⟨i,it,rfl⟩ := e U hu
    exact card_eq_three.mpr ⟨y,z,i,yz,by grind,by grind,rfl⟩)
  have sub : side H x ⊆ T.image (fun i => {y,z,i}) := by
    intro U hu
    obtain ⟨i,it,rfl⟩ := e U hu
    exact mem_image.mpr ⟨i,it,rfl⟩
  exact (by decide : ¬5 ≤ 3) (l.trans ((card_le_card sub).trans (card_image_le.trans (app.size _ t))))

lemma small_cover (h : Cross H H) {T : PointSet n} (t : T ∈ H) (m : #T ≤ 2) (xt : x ∈ T) :
    ∃ y ∈ T, Covers H x y := by
  have a : #(T.erase x) ≤ 1 := by rw [card_erase_of_mem xt]; omega
  rcases eq_empty_or_nonempty (T.erase x) with e|⟨y,hy⟩
  · refine ⟨x,xt,fun U u => ?_⟩
    obtain ⟨i,it,iu⟩ := not_disjoint_iff.mp (h _ t _ u)
    have ix : i = x := by
      by_contra ne
      exact notMem_empty i (e ▸ mem_erase.mpr ⟨ne,it⟩)
    exact Or.inl (ix ▸ iu)
  refine ⟨y,mem_of_mem_erase hy,fun U u => ?_⟩
  obtain ⟨i,it,iu⟩ := not_disjoint_iff.mp (h _ t _ u)
  by_cases ix : i = x
  · exact Or.inl (ix ▸ iu)
  have iy := card_le_one.mp a i (mem_erase.mpr ⟨ix,it⟩) y hy
  exact Or.inr (iy ▸ iu)

lemma no_cover (p : Scale n k C) (app : Approx n k F H) (size : ∀ X ∈ F, #X = k)
    (att : target n k C ≤ score C F) (a : Covers H x y) : False := by
  have s : ∀ i j, Covers H i j → ∀ T ∈ side H i, #T = 3 := by
    intro i j c T ht
    obtain ⟨t,it⟩ := side_mem.mp ht
    have := app.size T t
    by_contra ne
    obtain ⟨z,zt,v⟩ := small_cover app.cross t (by omega) ((c _ t).resolve_left it)
    exact it ((unique_cover p app size att c.symm v).symm ▸ zt)
  have l := many p app size att a (s x y a)
  have r := many p app size att a.symm (s y x a.symm)
  obtain ⟨z,_,yz,g⟩ := forced_point app.cross app.size a r (s y x a.symm)
    (card_pos.mp (by omega))
  exact yz (unique_cover p app size att a (show Covers H x z from fun T t =>
    or_iff_not_imp_left.mpr fun xt => g T (side_mem.mpr ⟨t,xt⟩)))

theorem reduction (p : Scale n k C) (app : Approx n k F H) (size : ∀ X ∈ F, #X = k)
    (meet : Cross F F) (att : target n k C ≤ score C F) : FanoForm C k F := by
  apply triple_reduction p size meet app _ att
  refine ⟨?_,app.cross,?_⟩
  · intro T t
    have := app.size T t
    by_contra ne
    obtain ⟨x,xt,_⟩ := not_disjoint_iff.mp (app.cross _ t _ t)
    obtain ⟨y,_,v⟩ := small_cover app.cross t (by omega) xt
    exact no_cover p app size att v
  intro x y
  by_contra! e
  exact no_cover p app size att (show Covers H x y from
    fun T t => or_iff_not_imp_left.mpr (e _ t))
end Weighted
