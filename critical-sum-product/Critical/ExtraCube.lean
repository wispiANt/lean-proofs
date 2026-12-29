module
public import Critical.FiniteOptimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree
namespace Critical.TwoRow
variable {r k : ℕ} {α ε η x y t : ℝ} {p : Fin r → ℝ} {i j : Fin r} {P : Data r}

variable {n d : ℕ} {D E : Fin r → Family n}

theorem tail_member {l : ℕ} {U : Fin r → Family (k+l)}
    (hp : Parameters p) (h : Consistent p P) (e : P (k+l) = indicator U)
    (m : Fin r) (v : P k m ∅ = 1) : ∃ A ∈ U m, A.card = l := by
  have a := indicator_cond h e
  have q : μ (1-p m) (fiber (U m) (∅ : PointSet k)) = 1 := by rw [a] at v; exact v
  have z : fiber (U m) (∅ : PointSet k) = univ := by
    by_contra u
    have y := mass_strict (hp.omit m) (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,u⟩)
    rw [q,mass_univ] at y
    exact lt_irrefl _ y
  refine ⟨glue (∅ : PointSet k) (univ : PointSet l),?_,by simp⟩
  rw [← mem_fiber,z]
  exact mem_univ _

theorem extra_cube (hp : Parameters p) (h : Optimal p D) (q : Reachable D E)
    (_b : Canonical 1 E) {U : Family k} (m : Fin r) (hm : m ∈ One.rest i j)
    (w : fromLevel p (indicator E) k = indicator (One.paired i j U)) :
    ∃ B : PointSet n, D m = B.powerset := by
  let Q := fromLevel p (indicator E)
  have c : Consistent p Q := from_consistent _ _
  have a : Q n = indicator E := at_level _ _
  have z : One.paired i j U m = {∅} := by
    simp [One.paired,(mem_erase.mp hm).1,(mem_erase.mp (mem_erase.mp hm).2).1]
  have mass : μ (1-p m) (D m) = p m^k := by
    rw [← reach_mass q,← indicator_base c a m,indicator_base c w m,z]
    simp [μ]
  have y : k ≤ n := by
    obtain ⟨A,t⟩ := h.nonempty hp m
    have l : ({∅} : Family n) ⊆ D m := singleton_subset_iff.mpr (h.down hp m _ t _ (empty_subset _))
    have v := mass_mono (hp.omit m) l
    rw [mass] at v
    have u : p m^n ≤ p m^k := by simpa [μ] using v
    by_contra! g
    have j := pow_le_pow_of_le_one (hp.valid m).1.le (hp.valid m).2.le (Nat.succ_le_of_lt g)
    rw [pow_succ] at j
    exact (u.trans j).not_gt (mul_lt_of_lt_one_right (pow_pos (hp.valid m).1 _) (hp.valid m).2)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le y
  have t : Q k m ∅ = 1 := by change fromLevel p (indicator E) k m ∅ = 1; rw [w,indicator,z]; simp
  obtain ⟨A,u,v⟩ := tail_member hp c a m t
  obtain ⟨B,g,f⟩ := reach_member q m A u
  have l : B.powerset ⊆ D m := fun X hx => h.down hp _ _ g X (mem_powerset.mp hx)
  refine ⟨B,?_⟩
  by_contra e
  have V := mass_strict (hp.omit m) (Finset.ssubset_iff_subset_ne.mpr ⟨l,Ne.symm e⟩)
  have L := Face.free_mass (p m) Bᶜ
  rw [compl_compl,card_compl,Fintype.card_fin,f,v,Nat.add_sub_cancel] at L
  rw [mass,L] at V
  exact lt_irrefl _ V

theorem Optimal.cubes (hp : Parameters p) (h : Optimal p D) (r' : Resolved p i j d) :
    ∀ m ∈ One.rest i j, ∃ B : PointSet n, D m = B.powerset := by
  obtain ⟨E,q,b,u⟩ := h.shifted hp
  obtain ⟨k,_,_,U,_,w⟩ := r' _ ((of_canonical b p).admissible hp) ((canonical_root p E).trans u)
  exact fun m hm => extra_cube hp h q b m hm w
end Critical.TwoRow
