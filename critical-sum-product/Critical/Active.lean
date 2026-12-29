module
public import Critical.Persistence
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree Critical.Cert CrossMany
namespace Critical.Face
variable {s r t k d : ℕ} {e : Fin s ↪ Fin r} {p : Fin r → ℝ} {a : ℕ → Fin r → ℝ}
    {P : Data r} {X : ℕ → Data r}

variable {F : Fin s → Family d} {D : Fin r → Family d}

def weight (p : Fin r → ℝ) (D : Fin r → Family d) := ∏ i, μ (1-p i) (D i)

def active (F : Fin s → Family d) : PointSet d :=
  univ.filter fun x => ∃ i, ∃ A ∈ F i, insert x A ∉ F i

def Winners (p : Fin s → ℝ) (t d : ℕ) :=
  {F : Fin s → Family d | Canonical t F ∧ weight p F = Mn p t d}

theorem weights_cont (D : Fin r → Family d) : Continuous (fun q => weight q D) := by
  unfold weight μ; fun_prop

theorem coord (hp : Parameters p) (D : Fin r → Family d) (i) :
    weight p D ≤ μ (1-p i) (D i) :=
  prod_coord (fun j => (mass_mem (hp.omit j) (D j)).1)
    (fun j => (mass_mem (hp.omit j) (D j)).2) i

theorem union_iff (ht : t ≤ d) (D : Fin r → Family d) :
    Cross t (fun i => dual (D i)) ↔ UnionBound (d-t) D := by
  rw [cross_iff ht]
  simp

theorem weight_le (hp : Parameters p) (ht : t ≤ d) (D : Fin r → Family d)
    (h : UnionBound (d-t) D) : weight p D ≤ Mn p t d := by
  have b := score_le_Mn hp ((union_iff ht D).mpr h)
  unfold score at b
  simpa only [← mass_dual (p _),dual_dual,weight] using b

theorem active_tight (hp : Parameters p) (ht : t ≤ d) (b : D ∈ Winners p t d)
    (pos : 0 < weight p D) {x} (hx : x ∈ active D) :
    ∃ A, (∀ i, A i ∈ D i) ∧ d-t < (insert x (univ.biUnion A)).card := by
  obtain ⟨i,B,f,g⟩ := (mem_filter.mp hx).2
  let Y := Function.update D i (insert (insert x B) (D i))
  have a : weight p D < weight p Y := by
    have w (j) := pos.trans_le (coord hp D j)
    unfold weight
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => μ (1-p j) (Y j)) (mem_univ i)]
    have u : (∏ j ∈ univ.erase i, μ (1-p j) (Y j)) = ∏ j ∈ univ.erase i, μ (1-p j) (D j) :=
      prod_congr rfl fun j hj => by rw [show Y j = D j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
    rw [u,show Y i = _ from Function.update_self _ _ _]
    exact mul_lt_mul_of_pos_right (mass_strict (hp.omit i) (ssubset_insert g))
      (prod_pos fun j _ => w j)
  by_contra v
  apply a.not_ge
  rw [b.2]
  apply weight_le hp ht
  intro A m
  by_cases z : A i ∈ D i
  · apply (union_iff ht D).mp b.1.1 A
    intro j
    by_cases q : j = i
    · exact q.symm ▸ z
    simpa [Y,q] using m j
  have e : A i = insert x B := (mem_insert.mp (show A i ∈ insert (insert x B) (D i) by
    simpa [Y] using m i)).resolve_right z
  let T := Function.update A i B
  have l (j) : T j ∈ D j := by
    by_cases q : j = i
    · subst j; simpa [T] using f
    simpa [T,Y,q] using m j
  have s : univ.biUnion A ⊆ insert x (univ.biUnion T) := by
    intro y hy
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hy
    by_cases q : j = i
    · subst j; rw [e] at h
      rcases mem_insert.mp h with rfl|h
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,by simpa [T]⟩)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,by simpa [T,q]⟩)
  exact (card_le_card s).trans (le_of_not_gt fun w => v ⟨T,l,w⟩)

theorem free_row (F : Fin s → Family d) (i) {A} (h : A ∈ F i) {B : PointSet d}
    (u : B ⊆ (active F)ᶜ) : A ∪ B ∈ F i := by
  induction B using Finset.induction_on with
  | empty => simpa
  | @insert x B g ih =>
    rw [union_insert]
    exact by_contra fun w => mem_compl.mp (u (mem_insert_self _ _))
      (mem_filter.mpr ⟨mem_univ _,i,_,ih ((subset_insert _ _).trans u),w⟩)

theorem free_mass (a : ℝ) (S : PointSet d) : μ (1-a) Sᶜ.powerset = a^S.card := by
  have w := Finset.prod_add (fun _ => 1-a) (fun _ => a) Sᶜ
  simp only [sub_add_cancel,prod_const,one_pow] at w
  unfold μ
  conv_rhs => rw [← mul_one (a^S.card),w,mul_sum]
  refine sum_congr rfl fun A h => ?_
  have u := mem_powerset.mp h
  have y := card_le_card u
  rw [card_sdiff_of_subset u,card_compl,Fintype.card_fin] at *
  rw [sub_sub_cancel,mul_left_comm,← pow_add,show S.card+(d-S.card-A.card) = d-A.card by
    have := card_finset_fin_le S; omega]
end Critical.Face
