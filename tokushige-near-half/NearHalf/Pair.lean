module

public import NearHalf.Sperner

@[expose] public section

/-! Weighted two-pattern inequality on the tail. The first family is a
missing-one trace and the second is the full trace. -/
open EF Finset
namespace NearHalf
variable {n x : ℕ} {A B : Family n}

def Ordered (A B : Family n) := ∀ X ∈ A, ∀ Y ∈ B, ¬ X ⊆ Y

def scorePair (x : ℕ) (A B : Family n) (σ : Equiv.Perm (Fin n)) :=
  (x:ℝ)*weight A σ + weight B σ

theorem score_mean (x : ℕ) (A B : Family n) :
    mean univ (scorePair x A B) = ((x*A.card+B.card:ℕ):ℝ) := by
  unfold scorePair
  rw [mean_add,mean_scale,weight_mean,weight_mean]
  push_cast; rfl

theorem score_optimal (hn : 2 ≤ n) (hx : 2 ≤ x)
    (ha : Antichain A) (hb : Antichain B) (h : Ordered A B) (σ : Equiv.Perm (Fin n)) :
    scorePair x A B σ ≤ ((x*central n+second n:ℕ):ℝ) ∧
    (((x*central n+second n:ℕ):ℝ) ≤ scorePair x A B σ →
      path σ (mid n) ∈ A ∧ path σ (mid n-1) ∈ B) := by
  have cp := central_pos n
  have sp := second_pos hn
  have gt : central n < x*central n+second n := by nlinarith
  unfold scorePair
  rcases weight_cases ha σ with e|⟨j,hj,u,e⟩
  · have lt : weight B σ < ((x*central n+second n:ℕ):ℝ) := by
      rcases weight_cases hb σ with g|⟨i,_,_,g⟩
      · rw [g]; exact_mod_cast (show 0 < x*central n+second n by omega)
      rw [g]; exact_mod_cast (Nat.choose_le_middle i n).trans_lt gt
    rw [e,mul_zero,zero_add]
    exact ⟨lt.le,fun H => (lt.not_ge H).elim⟩
  rw [e]
  rcases weight_cases hb σ with g|⟨i,hi,v,g⟩
  · rw [g,add_zero]
    have lt : x*n.choose j < x*central n+second n :=
      lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.choose_le_middle j n)) (Nat.lt_add_of_pos_right sp)
    have a : (x:ℝ)*n.choose j < ((x*central n+second n:ℕ):ℝ) := by exact_mod_cast lt
    exact ⟨a.le,fun H => (a.not_ge H).elim⟩
  rw [g]
  have lt : i < j := lt_of_not_ge fun ge => h _ u _ v (path_mono σ ge)
  have opt := pair_optimal hn hx lt hj
  refine ⟨by exact_mod_cast opt.1,fun h => ?_⟩
  obtain ⟨rfl,rfl⟩ := opt.2 (by exact_mod_cast h)
  exact ⟨u,v⟩

theorem pair_bound (hn : 2 ≤ n) (hx : 2 ≤ x)
    (ha : Antichain A) (hb : Antichain B) (h : Ordered A B) :
    x*A.card+B.card ≤ x*central n+second n ∧
    (x*central n+second n ≤ x*A.card+B.card →
      A = level n (mid n) ∧ B = level n (mid n-1)) := by
  have opt := score_optimal hn hx ha hb h
  have b := mean_mono (s := univ) fun σ _ => (opt σ).1
  rw [score_mean,mean_const univ_nonempty] at b
  refine ⟨by exact_mod_cast b,fun eq => ?_⟩
  have hits (σ) := (opt σ).2 (mean_strict (s := univ)
    (fun τ _ => (opt τ).1) (by rw [score_mean]; exact_mod_cast eq) (mem_univ σ)).ge
  have eq_of_hits {F : Family n} (anti : Antichain F) {j} (le : j ≤ n)
      (all : ∀ σ, path σ j ∈ F) : F = level n j := by
    ext X
    obtain ⟨σ,hσ⟩ := path_through X
    rw [mem_level]
    constructor
    · intro hx
      exact hit_unique anti (card_finset_fin_le X) le (by rwa [hσ]) (all σ)
    intro he
    rw [he] at hσ
    exact hσ ▸ all σ
  have m := mid_bounds hn
  exact ⟨eq_of_hits ha m.2 (fun σ => (hits σ).1),eq_of_hits hb (by omega) (fun σ => (hits σ).2)⟩
end NearHalf
