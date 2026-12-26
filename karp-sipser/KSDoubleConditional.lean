module

public import KSDoublePartition
public import KSU

@[expose] public section

/-!
# Conditioning on the surviving labels

Fix the vertex set of the positive-degree core. Replacing its internal
edges by an arbitrary graph of minimum degree two preserves every peeling
that terminated on those labels. This permits resampling the interior,
with only the stated degree constraint. No division by the probability of
the conditioning event is needed.
-/
namespace KSDouble
open Finset KS KSRandom KSAttachment
noncomputable section

variable {V : Type} {E F H : V → V → Prop} {L : Finset V} {k : ℕ}

def Inside (E : V → V → Prop) (L : Finset V) (i j : V) := E i j ∧ i ∈ L ∧ j ∈ L

def MinTwo (E : V → V → Prop) (L : Finset V) : Prop := ∀ i ∈ L, Two E L i

def SameAway (E F : V → V → Prop) (L : Finset V) :=
  ∀ i j, (i ∉ L ∨ j ∉ L) → (E i j ↔ F i j)

private theorem replay (p : KS.Peels E H k)
    (rows : ∀ i, i ∈ L ↔ ∃ j, H i j) (cols : ∀ j, j ∈ L ↔ ∃ i, H i j)
    (away : SameAway E F L) : KS.Peels F (Inside F L) k := by
  induction p generalizing F with
  | refl E =>
    have eq : Inside F L = F := by
      funext i j
      apply propext
      refine ⟨fun h => h.1,fun h => ⟨h,?_,?_⟩⟩
      · by_contra no
        exact no ((rows _).mpr ⟨_,(away _ _ (.inl no)).mpr h⟩)
      · by_contra no
        exact no ((cols _).mpr ⟨_,(away _ _ (.inr no)).mpr h⟩)
    rw [eq]
    exact .refl _
  | @step E H u v k leaf q ih =>
    have nu : u ∉ L := by
      intro hu
      obtain ⟨j,e⟩ := (rows _).mp hu
      exact (terminal_sub q _ _ e).2.1 rfl
    have nv : v ∉ L := by
      intro hv
      obtain ⟨i,e⟩ := (cols _).mp hv
      exact (terminal_sub q _ _ e).2.2 rfl
    have a' : SameAway (cut E u v) (cut F u v) L :=
      fun i j h => and_congr (away i j h) Iff.rfl
    have p' := ih rows cols a'
    have eq : Inside (cut F u v) L = Inside F L := by
      funext i j
      apply propext
      exact ⟨fun ⟨h,a,b⟩ => ⟨h.1,a,b⟩,fun ⟨h,a,b⟩ =>
        ⟨⟨h,fun eq => nu (eq ▸ a),fun eq => nv (eq ▸ b)⟩,a,b⟩⟩
    rw [eq] at p'
    exact .step (u := u) (v := v) ⟨(away _ _ (.inl nu)).mp leaf.1,leaf.2.imp
      (fun l j h => l _ ((away _ _ (.inl nu)).mpr h))
      (fun r i h => r _ ((away _ _ (.inr nv)).mpr h))⟩ p'

theorem inside_terminal (sym : ∀ i j, E i j → E j i) (m : MinTwo E L) :
    KS.Terminal (Inside E L) := by
  apply (terminal_iff (fun i j (h : Inside E L i j) => ⟨sym _ _ h.1,h.2.2,h.2.1⟩)).mp
  rintro i j ⟨_,hi,_⟩
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := m _ hi
  by_cases eq : a = j
  · exact ⟨b,⟨eb,hi,hb⟩,ne.symm.trans_eq eq⟩
  exact ⟨a,⟨ea,hi,ha⟩,eq⟩

variable [Fintype V]

theorem live_inside (m : MinTwo E L) : live (Inside E L) = L := by
  ext i
  rw [mem_live]
  constructor
  · exact fun ⟨_,_,hi,_⟩ => hi
  intro hi
  obtain ⟨a,ha,_,_,_,ea,_⟩ := m _ hi
  exact ⟨a,ea,hi,ha⟩

theorem core_sym (sym : ∀ i j, E i j → E j i) : ∀ i j, core E i j → core E j i := by
  have p := (run E).1.reverse
  rw [rev_eq sym] at p
  have eq := (canonical p (run E).2.reverse).1
  intro i j h
  change rev (core E) i j
  rwa [eq]

theorem core_min (sym : ∀ i j, E i j → E j i) (e : live (core E) = L) :
    MinTwo E L := by
  subst L
  intro i hi
  obtain ⟨j,hj⟩ := mem_live.mp hi
  obtain ⟨a,ha,ne⟩ := (terminal_iff (core_sym sym)).mpr (run E).2 i j hj
  exact ⟨a,mem_live.mpr ⟨i,core_sym sym i a ha⟩,j,mem_live.mpr ⟨i,core_sym sym i j hj⟩,
    ne,terminal_sub (run E).1 _ _ ha,terminal_sub (run E).1 _ _ hj⟩

theorem core_replay (sym : ∀ i j, E i j → E j i) (e : live (core E) = L)
    (fsym : ∀ i j, F i j → F j i) (away : SameAway E F L) (m : MinTwo F L) :
    core F = Inside F L := by
  have rows (i : V) : i ∈ L ↔ ∃ j, core E i j := by rw [← e,mem_live]
  have cols (i : V) : i ∈ L ↔ ∃ j, core E j i := by
    rw [rows]
    exact exists_congr fun j => ⟨core_sym sym _ _,core_sym sym _ _⟩
  exact (canonical (replay (run E).1 rows cols away) (inside_terminal fsym m)).1.symm

theorem core_inside (sym : ∀ i j, E i j → E j i) (e : live (core E) = L) :
    core E = Inside E L :=
  core_replay sym e sym (fun _ _ _ => Iff.rfl) (core_min sym e)

variable [LinearOrder V]

omit [Fintype V] in
private theorem key_mem (L : Finset V) (i j : V) : U.key i j ∈ L ×ˢ L ↔ i ∈ L ∧ j ∈ L := by
  rcases le_total i j with h | h
  · simp [U.key,min_eq_left h,max_eq_right h]
  simp [U.key,min_eq_right h,max_eq_left h,and_comm]

omit [Fintype V] in
private theorem mix_in (L : Finset V) (s t : Finset (V × V)) :
    Inside (U.net (mix (L ×ˢ L) s t)) L = Inside (U.net t) L := by
  funext i j
  simp only [Inside,U.net,mem_mix,key_mem]
  by_cases a : i ∈ L <;> by_cases b : j ∈ L <;> simp [a,b]

omit [Fintype V] in
private theorem mix_out (L : Finset V) (s t u : Finset (V × V)) :
    SameAway (U.net (mix (L ×ˢ L) s u)) (U.net (mix (L ×ˢ L) s t)) L := by
  intro i j h
  have no : ¬ (i ∈ L ∧ j ∈ L) := fun m => h.elim (· m.1) (· m.2)
  simp only [U.net,mem_mix,key_mem,ite_eq_right no]

omit [LinearOrder V] [Fintype V] in
theorem min_inside : MinTwo (Inside E L) L ↔ MinTwo E L := by
  constructor
  · intro h i hi
    obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := h _ hi
    exact ⟨a,ha,b,hb,ne,ea.1,eb.1⟩
  intro h i hi
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := h _ hi
  exact ⟨a,ha,b,hb,ne,⟨ea,hi,ha⟩,eb,hi,hb⟩

def Exterior (L : Finset V) (s : Finset (V × V)) :=
  ∃ u, live (core (U.net (mix (L ×ˢ L) s u))) = L

theorem mix_live (L : Finset V) (s t : Finset (V × V)) :
    live (core (U.net (mix (L ×ˢ L) s t))) = L ↔ Exterior L s ∧ MinTwo (U.net t) L := by
  have iff : MinTwo (U.net (mix (L ×ˢ L) s t)) L ↔ MinTwo (U.net t) L := by
    rw [← min_inside, mix_in, min_inside]
  constructor
  · exact fun h => ⟨⟨t,h⟩,iff.mp (core_min (U.sym _) h)⟩
  rintro ⟨⟨u,hu⟩,ht⟩
  rw [core_replay (U.sym _) hu (U.sym _) (mix_out L s t u) (iff.mpr ht),mix_in,live_inside ht]

/-- Factorisation on a prescribed set of core vertices. -/
theorem core_mass (p : ℝ) (L : Finset V) (A : (V → V → Prop) → Prop) :
    mass p (fun s => live (core (U.net s)) = L ∧ A (core (U.net s))) =
      mass p (Exterior L) * mass p (fun s => MinTwo (U.net s) L ∧ A (Inside (U.net s) L)) := by
  rw [← avg_ind,← resample p (L ×ˢ L),← avg_ind p (Exterior L),← avg_mul_right]
  apply avg_congr
  intro s
  rw [← avg_ind,← avg_mul]
  apply avg_congr
  intro t
  by_cases h : live (core (U.net (mix (L ×ˢ L) s t))) = L
  · have a := (mix_live _ _ _).mp h
    rw [core_inside (U.sym _) h,mix_in,live_inside a.2,ind_yes a.1,one_mul]
    simp [a.2]
  rw [ind_no (not_and_of_not_left _ h)]
  by_cases hs : Exterior L s
  · have no : ¬ MinTwo (U.net t) L := fun m => h ((mix_live _ _ _).mpr ⟨hs,m⟩)
    rw [ind_no (not_and_of_not_left _ no),mul_zero]
  rw [ind_no hs,zero_mul]

theorem disintegrate (p : ℝ) (A : Finset V → (V → V → Prop) → Prop) :
    mass p (fun s => A (live (core (U.net s))) (core (U.net s))) =
      ∑ L, mass p (Exterior L) * mass p (fun s => MinTwo (U.net s) L ∧ A L (Inside (U.net s) L)) := by
  simp_rw [← core_mass, ← avg_ind]
  rw [← avg_sum]
  apply avg_congr
  intro s
  rw [sum_eq_single_of_mem (live (core (U.net s))) (mem_univ _)]
  · simp
  intro L _ ne
  exact ind_no (not_and_of_not_left _ ne.symm)

/-- A uniform conditional probability bound lifts to the random core. -/
theorem lift_core {p z : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (A : Finset V → (V → V → Prop) → Prop)
    (h : ∀ L, mass p (fun s => MinTwo (U.net s) L ∧ A L (Inside (U.net s) L)) ≤
      z * mass p (fun s => MinTwo (U.net s) L)) :
    mass p (fun s => A (live (core (U.net s))) (core (U.net s))) ≤ z := by
  have normal := disintegrate (V := V) p (fun _ _ => True)
  simp only [and_true, ← avg_ind, ind_yes trivial, avg_const] at normal
  simp only [avg_ind] at normal
  rw [disintegrate p A,← mul_one z,normal,mul_sum]
  apply sum_le_sum
  intro L _
  have nonneg : 0 ≤ mass p (Exterior L) := by
    rw [← avg_ind,← avg_const (V := V × V) p 0]
    exact avg_mono hp hq fun _ => (ind_bounds _).1
  rw [mul_left_comm z]
  exact mul_le_mul_of_nonneg_left (h L) nonneg

end
end KSDouble
