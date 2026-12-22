module

public import EH838Round87.Corridor

/-! Entropy transfer for local corridor scripts. The equations are in the
project's Same relation, with error O(1/n) for the logarithm truncation.
Only positive masses occur in the checked decision trees. -/

@[expose] public section
namespace EH838Upper.Corridor
open Half Half.Tr EH25.Opt Erdos838.Core EH25.Opt.Log
open Script

theorem pin_entropy {d e x y b : Nat} {A B : Tr Lf} (u : Good d x b A)
    (v : Good e y b B) (j : Nat) :
    Same (E j (join d 1 A B)) (fun n => E j A n + E j B n) := by
  have start : E j (join d 1 A B) = fun n => total (A.blocks j) fun a =>
      total (B.blocks j) fun z => atom n (1*(a*z)) :=
    funext fun n => blocks_join d 1 j (atom n) A B
  have mid : Same (fun n => total (A.blocks j) fun a =>
        total (B.blocks j) fun z => atom n (1*(a*z)))
      (fun n => total (A.blocks j) fun a => total (B.blocks j) fun z =>
        1*(a*atom n z + z*atom n a) + (a*z)*atom n 1) := by
    apply same_total _ (fun a n => _) (fun a n => _)
    intro a ha
    apply same_total _ (fun z n => _) (fun z n => _)
    intro z hz
    have pa := u.block j a ha
    have pz := v.block j z hz
    exact atom_triple (by decide) (Rat.le_refl) pa.1 pa.2 pz.1 pz.2
  rw [start]
  refine mid.trans ?_
  suffices z : (fun n => total (A.blocks j) fun a => total (B.blocks j) fun z =>
        1*(a*atom n z + z*atom n a) + (a*z)*atom n 1) =
        fun n => E j A n + E j B n by rw [z]; exact Same.refl _
  funext n
  rw [spread,blocks_mass,blocks_mass,u.unit,v.unit,atom_one]
  unfold E
  grind

theorem scale_entropy {L a b : Nat} {T : Tr Lf} (g : Good L a b T)
    {q : Rat} (hq : 0 < q) (uq : q ≤ 1) (j : Nat) :
    Same (E j (T.remap 0 (scale q))) (fun n => q * E j T n + atom n q) := by
  have mid : Same (fun n => total (T.blocks j) fun x => atom n (q*x))
      (fun n => total (T.blocks j) fun x => q*atom n x + x*atom n q) := by
    apply same_total _ (fun x n => _) (fun x n => _)
    intro x hx
    have p := g.block j x hx
    exact atom_product hq uq p.1 p.2
  have last : (fun n => total (T.blocks j) fun x => q*atom n x + x*atom n q) =
      fun n => q * E j T n + atom n q := by
    funext n
    rw [total_add, total_mul, total_right, show (total (T.blocks j) fun x => x) = T.mass from blocks_mass j T, g.unit, Rat.one_mul]
    rfl
  rw [last] at mid
  unfold E
  simp only [blocks_remap 0 j (scale q) q (fun _ => rfl),Half.total_map]
  exact mid

theorem test_entropy {L a s t : Nat} {A B : Tr Lf} (u : Good L a s A)
    (v : Good L a s B) {q : Rat} (q0 : 0 < q) (q1 : q < 1) (j : Nat) :
    Same (E j (node s t (A.remap 0 (scale q)) (B.remap 0 (scale (1-q)))))
      (fun n => if j < s then q*E j A n + (1-q)*E j B n + atom n q + atom n (1-q)
        else 0) := by
  by_cases h : j < s
  · have p := (scale_entropy u q0 (Rat.le_of_lt q1) j).add
      (scale_entropy v (by grind : 0 < 1-q) (by grind) j)
    have eq : ∀ n, q*E j A n + atom n q + ((1-q)*E j B n + atom n (1-q)) =
        q*E j A n + (1-q)*E j B n + atom n q + atom n (1-q) := by intro n; grind
    simp only [eq] at p
    unfold E
    simp only [blocks,ite_eq_right (show ¬s ≤ j by omega),total_append,ite_eq_left h]
    exact p
  · have e : q*1+(1-q)*1 = 1 := by grind
    unfold E
    simp only [blocks,ite_eq_left (show s ≤ j by omega),ite_eq_right h,
      mass_remap 0 (scale q) q (fun _ => rfl), mass_remap 0 (scale (1-q)) (1-q) (fun _ => rfl),
      u.unit,v.unit,e,total_single,atom_one]
    exact Same.refl _

theorem entropyLaw : EntropyLaw := by
  intro τ ready L a b p ok j
  induction p generalizing L a b with
  | use => exact Same.refl _
  | pin d x l r ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨_,hl⟩,hr⟩ := ok
    rw [tree,predicted]
    exact (pin_entropy (sound ready hl).1 (sound ready hr).1 j).trans ((ih hl).add (jh hr))
  | test s t c q l r ih jh =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨_,_,_,q0,q1,_⟩,hl⟩,hr⟩ := ok
    rw [tree,predicted]
    refine (test_entropy (sound ready hl).1 (sound ready hr).1 q0 q1 j).trans ?_
    by_cases h : j < s
    · simp only [ite_eq_left h]
      exact ((((ih hl).scale q (Rat.le_of_lt q0)).add
        ((jh hr).scale (1-q) (by grind))).add (Same.refl _)).add (Same.refl _)
    · simp only [ite_eq_right h]
      exact Same.refl _

end EH838Upper.Corridor
