module

public import Rainbow.Safety

@[expose] public section
open Finset
namespace Rainbow
noncomputable section
variable {A : Type*} [DecidableEq A]

/-- A set of at most as many constraints as vertices implies every agreement.
The decreasing quantity counts distinct evaluation functions on admissible labels. -/
lemma forest (C : Finset A) (R : A → A → Prop) :
    ∃ F : Finset (A × A), F.card ≤ C.card ∧
      (∀ z ∈ F, R z.1 z.2) ∧
      ∀ f : A → Bool, (∀ z ∈ F, f z.1 = f z.2) →
      ∀ x ∈ C, ∀ y ∈ C, R x y → f x = f y := by
  classical
  let ok := fun (F : Finset (A × A)) (f : A → Bool) => ∀ z ∈ F, f z.1 = f z.2
  let col := fun (F : Finset (A × A)) (x : A) (f : A → Bool) => if ok F f then f x else false
  let Q := fun F => C.image (col F)
  suffices aux : ∀ n : ℕ, ∀ F : Finset (A × A), (Q F).card ≤ n →
      F.card + (Q F).card ≤ C.card → (∀ z ∈ F, R z.1 z.2) →
      ∃ H : Finset (A × A), H.card ≤ C.card ∧ (∀ z ∈ H, R z.1 z.2) ∧
      ∀ f : A → Bool, ok H f → ∀ x ∈ C, ∀ y ∈ C, R x y → f x = f y from
    aux C.card ∅ card_image_le (by simpa using (show (Q ∅).card ≤ C.card from card_image_le))
      (by simp)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hn hc hr
    by_cases done : ∀ f : A → Bool, ok F f → ∀ x ∈ C, ∀ y ∈ C, R x y → f x = f y
    · exact ⟨F,by omega,hr,done⟩
    push_neg at done
    obtain ⟨f,hf,x,hx,y,hy,r,ne⟩ := done
    let H := insert (x,y) F
    let g := fun (a : (A → Bool) → Bool) (b : A → Bool) => if ok H b then a b else false
    have comp : g ∘ col F = col H := by
      funext v b
      have h : ok H b → ok F b := fun hh z hz => hh z (mem_insert_of_mem hz)
      by_cases hb : ok H b
      · simp [g,col,hb,h hb]
      · simp [g,col,hb]
    have eq : (Q F).image g = Q H := by unfold Q; rw [image_image,comp]
    have lt : (Q H).card < (Q F).card := by
      rw [← eq]
      apply lt_of_le_of_ne card_image_le
      intro he
      have heq : g (col F x) = g (col F y) := by
        funext b
        by_cases hb : ok H b
        · have hxy : b x = b y := hb _ (mem_insert_self _ _)
          simp [g,col,hxy]
        · simp [g,hb]
      have bad := (card_image_iff.mp he) (mem_image_of_mem (col F) hx)
        (mem_image_of_mem (col F) hy) heq
      exact ne (by simpa [col,hf] using congrFun bad f)
    apply ih (Q H).card (by omega) H le_rfl
    · have hh : H.card ≤ F.card + 1 := card_insert_le _ _
      omega
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · exact r
      · exact hr z h

lemma pack [Fintype A] (N : A → Finset A) (D : ℕ) :
    ∃ C : Finset A, C.card * D ≤ Fintype.card A ∧
      ∀ x, D < (N x).card → ∃ c ∈ C, ∃ z ∈ N x, z ∈ N c := by
  classical
  let P := fun C : Finset A => (∀ c ∈ C, D < (N c).card) ∧ (C : Set A).PairwiseDisjoint N
  have emp : P ∅ := by simp [P,Set.PairwiseDisjoint]
  obtain ⟨C,hC,hmax⟩ := (univ.filter P).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,emp⟩⟩
  obtain ⟨hc,hd⟩ := (mem_filter.mp hC).2
  refine ⟨C,?_,?_⟩
  · calc
      _ = ∑ _c ∈ C, D := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ c ∈ C, (N c).card := sum_le_sum fun c hh => (hc c hh).le
      _ ≤ _ := by rw [← card_biUnion hd]; exact card_le_univ _
  · intro x hx
    by_contra! h
    have dis (c) (hc : c ∈ C) : Disjoint (N x) (N c) := disjoint_left.mpr fun z hz => h c hc z hz
    have nx : x ∉ C := by
      intro h'
      obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hx)
      exact h x h' z hz hz
    have hp : P (insert x C) := by
      constructor
      · intro c h'
        rcases mem_insert.mp h' with rfl|h'
        · exact hx
        · exact hc _ h'
      · intro a ha b hb ne
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · exact (ne rfl).elim
        · exact dis _ hb'
        · exact (dis _ ha').symm
        · exact hd ha' hb' ne
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
    rw [card_insert_of_notMem nx] at this
    omega
