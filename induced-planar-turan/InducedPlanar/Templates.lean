module

public import InducedPlanar.Dichotomy

@[expose] public section

open SimpleGraph Papers.arxiv_2604_25829

namespace PlanarTuran
variable {V : Type*} {F : SimpleGraph V}

/-- Two pairs of consecutive positions, with an optional middle edge,
and a universal vertex at 0. -/
def fan (middle : Prop) : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨
    ((i.val+1 = j.val ∨ j.val+1 = i.val) ∧ (middle ∨ i.val+j.val ≠ 5)))
  symm := ⟨by intro i j h; exact ⟨h.1.symm,by rw [Nat.add_comm j.val i.val]; tauto⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

private lemma pairs {s : Set V} {f : V → ℕ} (hs : Small F s)
    (hf : ∀ x ∈ s, ∀ y ∈ s, F.Adj x y ↔ f x + 1 = f y ∨ f y + 1 = f x) :
    ∃ a b : ℕ, a+2 ≤ b ∧ ∀ x ∈ s, (a ≤ f x ∧ f x ≤ a+1) ∨ (b ≤ f x ∧ f x ≤ b+1) := by
  classical
  by_cases h : ∃ n, ∃ x ∈ s, f x = n
  · let a := Nat.find h
    obtain ⟨x,hx,ex⟩ := Nat.find_spec h
    have lo (u) (hu : u ∈ s) : a ≤ f u := Nat.find_min' h ⟨u,hu,rfl⟩
    by_cases k : ∃ n, ∃ y ∈ s, a+2 ≤ n ∧ f y = n
    · let b := Nat.find k
      obtain ⟨y,hy,hab,ey⟩ := Nat.find_spec k
      refine ⟨a,b,hab,?_⟩
      intro z hz
      have az := lo z hz
      by_cases hza : a+2 ≤ f z
      · have bz : b ≤ f z := Nat.find_min' k ⟨z,hz,hza,rfl⟩
        refine .inr ⟨bz,?_⟩
        by_contra! too
        change f x = a at ex
        change f y = b at ey
        change a+2 ≤ b at hab
        have xy : x ≠ y := by intro e; subst y; omega
        have xz : x ≠ z := by intro e; subst z; omega
        have yz : y ≠ z := by intro e; subst z; omega
        apply hs {x,y,z}
        · intro w hw
          simp at hw
          rcases hw with rfl|rfl|rfl <;> assumption
        refine ⟨?_,Finset.card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩⟩
        intro u hu v hv hne e
        simp at hu hv
        rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
          first | contradiction | (rw [hf _ (by assumption) _ (by assumption)] at e; omega)
      · exact .inl ⟨az,by omega⟩
    · refine ⟨a,a+2,le_rfl,fun x hx => .inl ⟨lo x hx,?_⟩⟩
      by_contra! he
      exact k ⟨_,x,hx,by omega,rfl⟩
  · exact ⟨0,2,le_rfl,fun x hx => (h ⟨_,x,hx,rfl⟩).elim⟩

theorem fan_embedding {v : V} (hv : Universal F v) (hl : LinearOn F {x | x ≠ v})
    (hs : Small F {x | x ≠ v}) : ∃ middle : Prop, F ⊴ fan middle := by
  classical
  obtain ⟨f,hi,hf⟩ := hl
  obtain ⟨a,b,hab,hp⟩ := pairs hs hf
  let g (x : V) := if x = v then 0 else if f x < b then f x - a + 1 else f x - b + 3
  have pos (x) (hx : x ≠ v) :
      (g x = 1 ∧ f x = a) ∨ (g x = 2 ∧ f x = a+1) ∨
      (g x = 3 ∧ f x = b) ∨ (g x = 4 ∧ f x = b+1) := by
    have := hp x hx
    simp only [g,ite_eq_right hx]
    split <;> omega
  have zero : g v = 0 := by simp [g]
  have bound (x) : g x < 5 := by
    by_cases h : x = v
    · subst x; omega
    have := pos x h
    omega
  let p : V → Fin 5 := fun x => ⟨g x,bound x⟩
  have inj : Function.Injective p := by
    intro x y h
    have eq : g x = g y := congrArg Fin.val h
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · subst x; have := pos y hy; omega
    · subst y; have := pos x hx; omega
    · have := pos x hx
      have := pos y hy
      exact hi hx hy (by omega)
  refine ⟨b = a+2,⟨⟨⟨p,inj⟩,?_⟩⟩⟩
  intro x y
  change (fan _).Adj (p x) (p y) ↔ _
  by_cases eq : x = y
  · subst y; simp
  have ne := inj.ne eq
  change (p x ≠ p y ∧ (g x = 0 ∨ g y = 0 ∨
    ((g x+1 = g y ∨ g y+1 = g x) ∧ (b = a+2 ∨ g x+g y ≠ 5)))) ↔ F.Adj x y
  rw [and_iff_right ne]
  by_cases hx : x = v
  · subst x; simp [zero,hv y (Ne.symm eq)]
  by_cases hy : y = v
  · subst y; simp [zero,(hv x hx).symm]
  rw [hf x hx y hy]
  have := pos x hx
  have := pos y hy
  omega

theorem gap_of_templates [Finite V]
    (paths : ∀ k ≥ 5, Gap (pathGraph k)) (fans : ∀ middle, Gap (fan middle))
    (h : InClass F) : Gap F := by
  have sub {W : Type} {H : SimpleGraph W} (he : F ⊴ H) (hg : Gap H) : Gap F := by
    obtain ⟨C,hC,hb⟩ := hg
    exact ⟨C,hC,fun n => (Nat.add_le_add_right
      (Nat.mul_le_mul_left C (inducedPlanarExtremalNumber_mono he)) _).trans (hb n)⟩
  rcases h with ⟨f,hi,hf⟩|⟨v,hv,hl,hs⟩
  · obtain ⟨k,hk⟩ := (Set.finite_range f).bddAbove
    have hb (x : V) : f x < k+5 := by
      have : f x ≤ k := hk (Set.mem_range_self x)
      omega
    apply sub _ (paths (k+5) (by omega))
    refine ⟨⟨⟨fun x => ⟨f x,hb x⟩,fun _ _ e =>
      hi (Set.mem_univ _) (Set.mem_univ _) (congrArg Fin.val e)⟩,?_⟩⟩
    intro x y
    rw [pathGraph_adj]
    exact (hf x trivial y trivial).symm
  · obtain ⟨m,he⟩ := fan_embedding hv hl hs
    exact sub he (fans m)

end PlanarTuran
