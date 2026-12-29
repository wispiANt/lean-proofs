module
public import Critical.HeadLimit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {X : Cells r k} {f : PointSet k → ℝ}

def strong (f : PointSet k → ℝ) : PointSet k := by
  classical
  exact univ.filter fun a => ∃ A, a ∉ A ∧ 1 ≤ 4*(k:ℝ)*(f A-f (insert a A))

theorem mem_strong (a : Fin k) :
    a ∈ strong f ↔ ∃ A, a ∉ A ∧ 1 ≤ 4*(k:ℝ)*(f A-f (insert a A)) := by
  classical
  simp [strong]

theorem strong_initial (h : Ordered X) (i : Fin r) (a : Fin k) :
    a ∈ strong (X i) ↔ a.val < (strong (X i)).card := by
  have d {x y : Fin k} (l : x ≤ y) (m : y ∈ strong (X i)) : x ∈ strong (X i) := by
    rcases l.eq_or_lt with rfl|e
    · exact m
    obtain ⟨A,b,w⟩ := (mem_strong y).mp m
    rw [mem_strong]
    by_cases c : x ∈ A
    · have u := h.2 i A x c y e b
      have v : insert x (move x y A) = insert y A := by
        rw [move,insert_comm,insert_erase c]
      refine ⟨move x y A,by simp [move,e.ne],?_⟩
      rw [v]
      exact w.trans (mul_le_mul_of_nonneg_left (sub_le_sub u le_rfl) (by positivity))
    have u := h.2 i (insert x A) x (mem_insert_self _ _) y e (by simp [e.ne',b])
    rw [move,erase_insert c] at u
    exact ⟨A,c,w.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left u _) (by positivity))⟩
  constructor
  · intro h
    have g : Iic a ⊆ strong (X i) := fun _ hx => d (mem_Iic.mp hx) h
    have v := card_le_card g
    rw [Fin.card_Iic] at v
    exact v
  intro h
  by_contra e
  have g : strong (X i) ⊆ Iio a := fun _ hx => mem_Iio.mpr (lt_of_not_ge fun f => e (d f hx))
  have v := card_le_card g
  rw [Fin.card_Iio] at v
  exact h.not_ge v

theorem weak_error (f : PointSet k → ℝ) (A : PointSet k) :
    f (A ∩ strong f)-f A ≤ 1/4 := by
  let C := A ∩ strong f
  have aux (B : PointSet k) (d : B ⊆ A \ strong f) :
      4*(k:ℝ)*(f C-f (B ∪ C)) ≤ B.card := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert x B hx ih =>
      obtain ⟨b,e⟩ := mem_sdiff.mp (d (mem_insert_self x B))
      specialize ih ((subset_insert _ _).trans d)
      have v := mt (mem_strong x).mpr e
      have u : 4*(k:ℝ)*(f (B ∪ C)-f (insert x (B ∪ C))) < 1 :=
        lt_of_not_ge fun w => v ⟨B ∪ C,by simp [C,hx,e],w⟩
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,insert_union]
      linarith
  have q := aux (A \ strong f) (Subset.refl _)
  have eq : (A \ strong f) ∪ C = A := by ext; simp [C]
  rw [eq] at q
  by_cases z : k = 0
  · subst k
    have b : A = ∅ := by exact eq_empty_of_forall_notMem fun x => Fin.elim0 x
    rw [b,empty_inter,sub_self]; norm_num
  have c : ((A \ strong f).card:ℝ) ≤ k := by exact_mod_cast (show (A \ strong f).card ≤ k by simpa using card_le_univ (A \ strong f))
  apply le_of_mul_le_mul_left _ (show 0 < 4*(k:ℝ) by positivity)
  unfold C at q; linarith [q,c]

def rounded (f : PointSet k → ℝ) : Family k := univ.filter fun A => 1/2 ≤ f (A ∩ strong f)

theorem rounded_down (h : Antitone f) : Downward (rounded f) := by
  intro A a B b
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp a).2.trans
    (h (inter_subset_inter b (Subset.refl _)))⟩

theorem rounded_error (h : Antitone f) (b : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) (A : PointSet k) :
    |(if A ∈ rounded f then 1 else 0)-f A| ≤ 3*minor (f A) := by
  have u := weak_error f A
  have v := h (inter_subset_left (s₁ := A) (s₂ := strong f))
  have a := (b A).1
  have c := (b A).2
  simp only [rounded,mem_filter,mem_univ,true_and,minor,abs_le]
  split_ifs <;> rcases min_choice (f A) (1-f A) with w|w <;> rw [w] <;> constructor <;> linarith
end Critical.TwoRow
