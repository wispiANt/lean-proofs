module
public import Critical.ExtraCube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {n d : ℕ} {D : Fin r → Family n}

theorem expand_weight (p : Fin r → ℝ) (e : Fin k ↪ Fin n) (U : Fin r → Family k) :
    Face.weight p (fun m => expand e (U m)) = CrossMany.score p (fun m => dual (U m)) := by
  unfold Face.weight CrossMany.score
  simp only [expand_mass,← mass_dual (p _),dual_dual]

theorem Winner.positive (hp : Parameters p) (ne : i ≠ j) {U : Family k} (w : Winner p i j U) :
    1 ≤ k := by
  have h : Optimal p (One.paired i j U) := by
    refine ⟨One.paired_cross ne w.1,?_⟩
    simpa only [Face.weight,CrossMany.score,← mass_dual (p _),dual_dual] using w.2
  exact h.size hp

theorem Optimal.classify (hp : Parameters p) (ne : i ≠ j) (h : Optimal p D)
    (r' : Resolved p i j d) : ∃ k, ∃ e : Fin k ↪ Fin n, ∃ U : Family k,
    Winner p i j U ∧ D = fun m => expand e (One.paired i j U m) := by
  choose! B b using h.cubes hp r'
  let S := (One.rest i j).biUnion B
  let k := Sᶜ.card
  let e : Fin k ↪ Fin n := (Sᶜ.orderEmbOfFin rfl).toEmbedding
  have R : univ.map e = Sᶜ := map_orderEmbOfFin_univ _ _
  let U : Family k := univ.filter fun A => A.map e ∈ D i
  have u : Downward U := by
    intro A a C l
    exact mem_filter.mpr ⟨mem_univ _,h.down hp i _ (mem_filter.mp a).2 _ (map_subset_map.mpr l)⟩
  have g : D = fun m => expand e (One.paired i j U m) := by
    apply h.rigid hp (expand_cross e (One.paired_cross ne u))
    intro m A ha
    rw [expand_mem]
    by_cases w : m = i
    · subst m
      simp only [One.paired,ite_true,U,mem_filter,mem_univ,true_and]
      apply h.down hp i A ha
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact (pullSet_mem _ _ _).mp hy
    by_cases y : m = j
    · subst m
      simp only [One.paired,ite_eq_right w,ite_true,One.partner,mem_dual,mem_compl,
        U,mem_filter,mem_univ,true_and]
      intro v
      let X := fun m => if m = i then (pullSet e A)ᶜ.map e else if m = j then A else B m
      have a (m) : X m ∈ D m := by
        by_cases t : m = i
        · subst m; simpa [X] using v
        by_cases f : m = j
        · subst m; simpa [X,w] using ha
        rw [b m (by simp [One.rest,t,f])]
        simp [X,t,f]
      have L : univ.biUnion X = univ := by
        apply eq_univ_of_forall
        intro x
        by_cases t : x ∈ S
        · obtain ⟨m,hm,l⟩ := mem_biUnion.mp t
          exact mem_biUnion.mpr ⟨m,mem_univ _,by
            simpa [X,(mem_erase.mp hm).1,(mem_erase.mp (mem_erase.mp hm).2).1] using l⟩
        have z : x ∈ univ.map e := R.symm ▸ mem_compl.mpr t
        obtain ⟨l,_,rfl⟩ := mem_map.mp z
        by_cases f : e l ∈ A
        · exact mem_biUnion.mpr ⟨j,mem_univ _,by simp [X,w,f]⟩
        exact mem_biUnion.mpr ⟨i,mem_univ _,by simp [X,f]⟩
      have q := h.bound hp X a
      rw [L,card_univ,Fintype.card_fin] at q
      have := h.size hp
      omega
    have v : m ∈ One.rest i j := by simp [One.rest,w,y]
    rw [b m v,mem_powerset] at ha
    simp only [One.paired,ite_eq_right w,ite_eq_right y,mem_singleton]
    apply eq_empty_of_forall_notMem
    intro x hx
    have z : e x ∈ S := mem_biUnion.mpr ⟨m,v,ha ((pullSet_mem _ _ _).mp hx)⟩
    exact mem_compl.mp (show e x ∈ Sᶜ by rw [← R]; simp) z
  refine ⟨k,e,U,⟨u,?_⟩,g⟩
  rw [← expand_weight p e,← g,h.2]

theorem expanded_optimal (ne : i ≠ j) {U : Family k} (w : Winner p i j U)
    (e : Fin k ↪ Fin n) : Optimal p (fun m => expand e (One.paired i j U m)) :=
  ⟨expand_cross e (One.paired_cross ne w.1),(expand_weight _ _ _).trans w.2⟩
end Critical.TwoRow
