module
public import KSUrectStable

@[expose] public section

/-! A local test for an edge inside the terminal stable set. -/
namespace PSize
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology Filter ULocal
noncomputable section

variable {V : Type} {E H : V → V → Prop} {i j : V} {d t : ℕ}

def mixed (d : ℕ) (E : V → V → Prop) (i : V) :=
  test false d E i ∧ test true (d+1) E i

def extra (d : ℕ) (E : V → V → Prop) (i : V) :=
  root (d+1) E i ∧ ¬ root d E i

theorem mixed_local (h : ¬near E (d+1+1) i j) :
    mixed d E i ↔ mixed d (drop E j) i :=
  and_congr (test_local false (fun a => h (near_more a))) (test_local true h)

theorem extra_local (h : ¬near E (d+1) i j) :
    extra d E i ↔ extra d (drop E j) i :=
  and_congr (root_local h) (not_congr (root_local (fun a => h (near_more a))))

theorem odd_even (t : ℕ) (E : V → V → Prop) (i j : V) :
    signal (2*t+1) E i j → signal (2*t+1+1) E i j := by
  induction t generalizing E i j with
  | zero =>
    intro a k ne e _
    exact a k ne e trivial
  | succ t ih =>
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega]
    intro a k ne e h
    exact a k ne e (fun u nu g s => h u nu g (ih _ _ _ s))

theorem odd_root (t : ℕ) (E : V → V → Prop) (i : V) :
    root (2*t+1) E i → root (2*t+1+1) E i := by
  cases t with
  | zero =>
    intro a k e _
    exact a k e trivial
  | succ t =>
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega]
    intro a k e h
    exact a k e (fun u nu g s => h u nu g (odd_even _ _ _ _ s))

theorem even_down (t : ℕ) (E : V → V → Prop) (i j : V) :
    signal (2*t+1+1) E i j → signal (2*t) E i j := by
  induction t generalizing E i j with
  | zero => exact fun _ => trivial
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega]
    intro a k ne e h
    exact a k ne e (fun u nu g s => h u nu g (ih _ _ _ s))

theorem mixed_neighbor (sym : rev E = E) (h : mixed (2*t+1) E i) :
    ∃ j, E i j ∧ root (2*t+1+1) E j := by
  obtain ⟨x,y,ne,a,b,hx,hy⟩ := h.2
  refine ⟨x,a,?_⟩
  rw [sym] at hx hy
  intro k e g
  by_cases eq : k = i
  · subst k
    rw [sym] at g
    exact g y ne.symm b (by rw [sym]; exact even_down t _ _ _ hy)
  exact hx k eq e g

theorem persistent {T : V → Prop} (p : Peels E H d) (s : Stable E T)
    (r : Stable (rev E) T) (a : T i) (b : T j) (e : E i j) : H i j := by
  induction p with
  | refl => exact e
  | @step E H u v k l p ih =>
    have iu : i ≠ u := by
      rintro rfl
      rcases l.2 with x|x
      · obtain ⟨w,n,g,_⟩ := s i j e b
        exact n ((x _ g).trans (x _ e).symm)
      obtain ⟨w,n,g,_⟩ := r v i l.1 a
      exact n (x _ g)
    have jv : j ≠ v := by
      rintro rfl
      rcases l.2 with x|x
      · obtain ⟨w,n,g,_⟩ := s u j l.1 b
        exact n (x _ g)
      obtain ⟨w,n,g,_⟩ := r j i e a
      exact n ((x _ g).trans (x _ e).symm)
    refine ih ?_ ?_ ⟨e,iu,jv⟩
    · intro x y h t
      obtain ⟨w,n,g,q⟩ := s x y h.1 t
      refine ⟨w,n,⟨g,h.2.1,?_⟩,q⟩
      rintro rfl
      rcases l.2 with m | m
      · obtain ⟨z,zv,ez,_⟩ := s u w l.1 q
        exact zv (m _ ez)
      exact h.2.1 (m _ g)
    · intro x y h t
      obtain ⟨w,n,g,q⟩ := r x y h.1 t
      refine ⟨w,n,⟨g,?_,h.2.2⟩,q⟩
      rintro rfl
      rcases l.2 with m | m
      · exact h.2.2 (m _ g)
      obtain ⟨z,zu,ez,_⟩ := r v w l.1 q
      exact zu (m _ ez)

theorem stable_active (sym : rev E = E) {T : Finset V}
    (s : Stable E (· ∈ T)) (a : i ∈ T) (t : ℕ) : root (2*t+1+1) E i := by
  intro k e h
  have ke : E k i := by change rev E i k; rwa [sym]
  rw [sym] at h
  exact blocks E _ s (t+1) k i ke ((msg_signal _ _ _ _).mpr h) a

variable [Fintype V] [LinearOrder V]

theorem trim (sym : rev E = E) {T : Finset V}
    (s : Stable E (· ∈ T)) (t K : ℕ) :
    (active (mixed (2*t+1)) E).card ≤ (live (core E)).card + (URect.dirty E K 1).card +
    ((active (root (2*t+1+1)) E).card - T.card) * volume K 1 := by
  let M := active (root (2*t+1+1)) E \ T
  let B := fun x => ball (cap E (K+1)) 1 x
  have bd : (M.biUnion B).card ≤ M.card * volume K 1 := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => cap_card E (K+1) 1 i).trans ?_)
    simp [volume]
  have eq : M.card = (active (root (2*t+1+1)) E).card - T.card :=
    card_sdiff_of_subset (fun i h => mem_active.mpr (stable_active sym s h t))
  rw [← eq]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (add_le_add (card_union_le (live (core E)) (URect.dirty E K 1)) bd))
  intro i hi
  have m := mem_active.mp hi
  by_cases h : clean K 1 E i
  · have bad (x : V) (n : near E 1 i x) (hx : root (2*t+1+1) E x) (a : x ∉ T) :
        i ∈ M.biUnion B := mem_biUnion.mpr
      ⟨x,mem_sdiff.mpr ⟨mem_active.mpr hx,a⟩,mem_ball.mpr (near_symm (near_cap (clean_bounded h) n))⟩
    apply mem_union.mpr
    by_cases a : i ∈ T
    · obtain ⟨j,e,q⟩ := mixed_neighbor sym m
      by_cases b : j ∈ T
      · exact .inl (mem_union_left _ (mem_live.mpr ⟨j,persistent (run E).1 s
          (by rw [sym]; exact s) a b e⟩))
      exact .inr (bad j ⟨j,.inr (.inl e),rfl⟩ q b)
    exact .inr (bad i (near_refl _ _ _) m.1 a)
  exact mem_union_left _ (mem_union_right _ (URect.mem_dirty.mpr h))

end
end PSize
