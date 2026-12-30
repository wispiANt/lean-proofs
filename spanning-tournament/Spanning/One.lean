module

public import Spanning.Cuts

@[expose] public section
namespace Spanning
variable {n : Nat} {D : Digraph n} {x y : Fin n}

def erase (D : Digraph n) (x y : Fin n) : Digraph n :=
  fun a b => D a b ∧ ¬ (a = x ∧ b = y)

private theorem bridge (h : Crosses D []) (bad : ¬ Crosses (erase D x y) []) :
    ∃ A : Fin n → Prop, A x ∧ ¬ A y ∧
      ∀ a b, D a b → A a → ¬ A b → a = x ∧ b = y := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro A u v hu hv au av
  apply Classical.byContradiction
  intro fail
  have only : ∀ a b, D a b → A a → ¬ A b → a = x ∧ b = y := by
    intro a b e aa ab
    apply Classical.byContradiction
    exact fun ne => fail ⟨a,b,by simp,by simp,aa,ab,e,ne⟩
  obtain ⟨a,b,_,_,aa,ab,e⟩ := h A u v hu hv au av
  obtain ⟨rfl,rfl⟩ := only a b e aa ab
  exact no ⟨A,aa,ab,only⟩

/-- Opposite bridges would force complementary cuts. A third vertex
cannot be adjacent to the opposite endpoint across these cuts. -/
theorem erase_choice (hn : 3 ≤ n) (d : Semicomplete D) (h : Crosses D []) :
    Crosses (erase D x y) [] ∨ Crosses (erase D y x) [] := by
  apply Classical.or_iff_not_imp_left.mpr
  intro f
  apply Classical.byContradiction
  intro g
  obtain ⟨A,ax,ay,ha⟩ := bridge h f
  obtain ⟨B,by',bx,hb⟩ := bridge h g
  have cover (z) : A z ∨ B z := by
    apply Classical.byContradiction
    intro hz
    obtain ⟨a,b,_,_,p,q,e⟩ := h (fun t => A t ∨ B t) x z (by simp) (by simp) (.inl ax) hz
    grind
  have disj (z) : ¬ (A z ∧ B z) := by
    intro hz
    obtain ⟨a,b,_,_,p,q,e⟩ := h (fun t => A t ∧ B t) z x (by simp) (by simp) hz (fun t => bx t.2)
    grind
  have third : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    let c : Fin n := ⟨2, by omega⟩
    by_cases ha' : a ≠ x ∧ a ≠ y
    · exact ⟨a,ha'⟩
    by_cases hb' : b ≠ x ∧ b ≠ y
    · exact ⟨b,hb'⟩
    have ab : a ≠ b := by intro e; have := congrArg Fin.val e; contradiction
    have ac : a ≠ c := by intro e; have := congrArg Fin.val e; contradiction
    have bc : b ≠ c := by intro e; have := congrArg Fin.val e; exact Nat.noConfusion (Nat.succ.inj this)
    exact ⟨c, by grind⟩
  obtain ⟨z,zx,zy⟩ := third
  have dx := d.2 z x zx
  have dy := d.2 z y zy
  have := disj z
  cases cover z <;> grind

private theorem keep_reverse (d : Semicomplete D) (rev : D y x) :
    Semicomplete (erase D x y) := by
  obtain ⟨loopless,pairs⟩ := d
  unfold Semicomplete erase
  constructor
  · exact fun a e => loopless a e.1
  · intro a b ne
    have := pairs a b ne
    grind

private theorem orient (hn : 3 ≤ n) (pairs : List (Fin n × Fin n))
    (d : Semicomplete D) (h : Crosses D []) :
    ∃ T, Semicomplete T ∧ Subgraph T D ∧ Crosses T [] ∧
      ∀ p ∈ pairs, T p.1 p.2 → ¬ T p.2 p.1 := by
  induction pairs generalizing D with
  | nil => exact ⟨D,d,fun _ _ e => e,h,by simp⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have next : ∃ E, Semicomplete E ∧ Subgraph E D ∧ Crosses E [] ∧ ¬ (E a b ∧ E b a) := by
      by_cases both : D a b ∧ D b a
      · rcases erase_choice hn d h with f|g
        · exact ⟨erase D a b, keep_reverse d both.2, fun _ _ e => e.1, f,
            fun t => t.1.2 ⟨rfl,rfl⟩⟩
        · exact ⟨erase D b a, keep_reverse d both.1, fun _ _ e => e.1, g,
            fun t => t.2.2 ⟨rfl,rfl⟩⟩
      · exact ⟨D,d,fun _ _ e => e,h,both⟩
    obtain ⟨E,de,ed,he,one⟩ := next
    obtain ⟨T,dt,te,ht,done⟩ := ih de he
    refine ⟨T,dt,fun i j e => ed i j (te i j e),ht,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact fun e f => one ⟨te _ _ e,te _ _ f⟩
    · exact done p mem

theorem bangJensenJordan_one (hn : 3 ≤ n) (d : Semicomplete D) (h : Strong D 1) :
    ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T 1 := by
  let pairs := (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)
  obtain ⟨T,dt,td,ht,done⟩ := orient hn pairs d (strong_one.mp h).2
  refine ⟨T,⟨dt,?_⟩,td,strong_one.mpr ⟨h.1,ht⟩⟩
  intro a b
  exact done (a,b) (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,
    List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩)

end Spanning
