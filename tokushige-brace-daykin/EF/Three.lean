module

public import EF.Induction
public import EF.Diagonal
public import ThreeWise

@[expose] public section

/-! Interface to the three-family theorem. -/
open Finset
namespace EF
variable {n t u : ℕ}

private theorem univ_three : (univ : Finset (Fin 3)) = {0,1,2} := by decide

private def triple {α : Type} (a b c : α) (i : Fin 3) :=
  if i = 0 then a else if i = 1 then b else c

private theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have : i ∈ ({0,1,2} : Finset (Fin 3)) := by rw [← univ_three]; simp
  simpa using this

private theorem sum_triple (a b c : ℕ) : (∑ i, triple a b c i) = a+b+c := by
  simp [univ_three,triple,add_assoc]

private theorem prod_three (f : Fin 3 → ℕ) : (∏ i, f i) = f 0 * f 1 * f 2 := by
  simp [univ_three,mul_assoc]

theorem union_three {G : Fin 3 → Family n} (h : UnionBound u G) :
    ThreeWise.Cross u (G 0) (G 1) (G 2) := by
  intro X hx Y hy Z hz
  have hm (i) : triple X Y Z i ∈ G i := by
    rcases three_cases i with rfl|rfl|rfl
    · exact hx
    · exact hy
    exact hz
  have he : univ.biUnion (triple X Y Z) = X ∪ Y ∪ Z := by
    ext x
    simp [univ_three,triple]
  rw [← he]
  exact h _ hm

theorem three_max_le : ThreeWise.M n (n-t) ≤ M 3 n t := by
  apply Finset.sup_le
  rintro ⟨l,a,b,c⟩ hp
  have hs := (ThreeWise.mem_params.mp hp).1
  have hh := (balance_score (r := 3) (n := n) (t := t) (l := l) (by decide) (by omega)
    (triple a b c) (by rw [sum_triple];omega)).1
  rw [prod_three] at hh
  apply le_trans _ hh
  change 8^l * ThreeWise.S (n-l) a * ThreeWise.S (n-l) b * ThreeWise.S (n-l) c ≤
    2^l * volume (n-l) a * (2^l * volume (n-l) b) * (2^l * volume (n-l) c)
  rw [volume_eq,volume_eq,volume_eq,show (8:ℕ) = 2*2*2 from rfl,mul_pow,mul_pow]
  unfold ThreeWise.S
  exact le_of_eq (by ac_rfl)

theorem three_cover (ht : 1 ≤ t) (hn : t ≤ n) : CoverGoal 3 n t := by
  intro G h hg _ hbig
  have ha : ThreeWise.Admissible (n-t) (G 0) (G 1) (G 2) :=
    ⟨hg _,hg _,hg _,union_three h⟩
  obtain ⟨hle,he,_⟩ := (ThreeWise.theorem2 n (n-t) (by omega)).2 _ _ _ ha
  rw [prod_three] at hbig
  obtain ⟨l,a,b,c,hp,_,C,hC,h0,h1,h2⟩ := he.mp (hle.antisymm (three_max_le.trans hbig))
  have hs := (ThreeWise.mem_params.mp hp).1
  refine ⟨l,by omega,C,hC,triple a b c,by rw [sum_triple];omega,?_⟩
  intro i
  rcases three_cases i with rfl|rfl|rfl
  · exact h0.subset
  · exact h1.subset
  exact h2.subset

theorem product_three (ht : 1 ≤ t) (hn : t ≤ n) : ProductAt 3 n t :=
  product_at_of_cover (by decide) hn (three_cover ht hn)

theorem product_of_four (h : ∀ r n t, 4 ≤ r → 1 ≤ t → t ≤ n → CoverGoal r n t) :
    ProductTheorem := by
  apply product_of_cover
  intro r n t hr ht hn
  rcases hr.eq_or_lt with e|e
  · subst r; exact three_cover ht hn
  exact h r n t e ht hn

theorem three_D : ThreeWise.D n t = D 3 n t := by
  have he : ThreeWise.radii n t = range ((n-t)/3+1) := by
    ext a
    rw [ThreeWise.mem_radii,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by decide)]
    rw [Nat.mul_comm]
  have hv : ThreeWise.value n t = single (1 : ℕ) 3 n t := by
    funext a
    simp [ThreeWise.value,ThreeWise.S,single,S]
  rw [ThreeWise.D,he,hv,D]

theorem single_three (ht : 1 ≤ t) (hn : t ≤ n) (F : Family n)
    (hf : Cross t (fun _ : Fin 3 => F)) :
    F.card ≤ D 3 n t ∧ (F.card = D 3 n t ↔
      ∃ a, 3*a ≤ n-t ∧ single (1 : ℕ) 3 n t a = D 3 n t ∧ Shape 3 t a F) := by
  have ha := union_three ((cross_iff hn _).mp hf)
  have hh := ThreeWise.union_theorem ht hn ha
  rw [card_dual,three_D] at hh
  refine ⟨hh.1,?_,?_⟩
  · intro eq
    obtain ⟨a,ha,hv,C,hC,hb⟩ := hh.2.mp eq
    have he : F = omissions C a := by
      change dual F = ball C a at hb
      rw [← dual_dual F,hb,← dual_omissions,dual_dual]
    have hs : Shape 3 t a F := ⟨C,hC,he⟩
    exact ⟨a,ThreeWise.mem_radii.mp ha,hs.card.symm.trans eq,hs⟩
  rintro ⟨a,_,he,hs⟩
  exact hs.card.trans he
end EF
