module

public import ThreeWise.Gap

@[expose] public section

open Finset
namespace ThreeWise

variable {n u k : ℕ} {E F G : Family (n+1)} {X : Finset (Fin n)}

def Down {m : ℕ} (A : Family m) := ∀ X ∈ A, ∀ Y ⊆ X, Y ∈ A

structure Normal {m : ℕ} (A : Family m) : Prop where
  right : Right A
  down : Down A
  empty : ∅ ∈ A

def liftSet (X : Finset (Fin n)) := X.map Fin.castSuccEmb
def withLast (X : Finset (Fin n)) := insert (Fin.last n) (liftSet X)
def lower (E : Family (n+1)) : Family n := univ.filter fun X => liftSet X ∈ E
def upper (E : Family (n+1)) : Family n := univ.filter fun X => withLast X ∈ E

@[simp] theorem mem_lower : X ∈ lower E ↔ liftSet X ∈ E := by simp [lower]
@[simp] theorem mem_upper : X ∈ upper E ↔ withLast X ∈ E := by simp [upper]

@[simp] theorem last_not (X : Finset (Fin n)) : Fin.last n ∉ liftSet X := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact (Fin.castSucc_lt_last i).ne hi

@[simp] theorem erase_last (X : Finset (Fin n)) :
    (withLast X).erase (Fin.last n) = liftSet X := erase_insert (last_not _)

theorem lift_inj : Function.Injective (liftSet (n := n)) := map_injective _

theorem withLast_inj : Function.Injective (withLast (n := n)) := by
  intro X Y e
  apply lift_inj
  simpa using congrArg (fun A => A.erase (Fin.last n)) e

theorem lift_of_absent (A : Finset (Fin (n+1))) (h : Fin.last n ∉ A) :
    ∃ X, liftSet X = A := by
  refine ⟨univ.filter fun i : Fin n => i.castSucc ∈ A,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp hj).2
  · intro hi
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last (show i ≠ Fin.last n by rintro rfl; contradiction)
    exact mem_map.mpr ⟨j,by simp [hi],rfl⟩

theorem lift_cases (A : Finset (Fin (n+1))) : (∃ X, liftSet X = A) ∨ ∃ X, withLast X = A := by
  by_cases h : Fin.last n ∈ A
  · obtain ⟨X,hx⟩ := lift_of_absent (A.erase (Fin.last n)) (notMem_erase _ _)
    exact Or.inr ⟨X,by rw [withLast,hx,insert_erase h]⟩
  exact Or.inl (lift_of_absent A h)

theorem upper_card (E : Family (n+1)) : (upper E).card = degree E (Fin.last n) := by
  unfold degree
  rw [← card_image_of_injective _ withLast_inj]
  congr 1
  ext A
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨X,hx,rfl⟩
    exact ⟨mem_upper.mp hx,mem_insert_self _ _⟩
  rintro ⟨ha,h⟩
  rcases lift_cases A with ⟨X,rfl⟩|⟨X,rfl⟩
  · exact (last_not X h).elim
  exact ⟨X,mem_upper.mpr ha,rfl⟩

theorem section_card (E : Family (n+1)) : (lower E).card + (upper E).card = E.card := by
  have h : (lower E).image liftSet = E.filter fun A => Fin.last n ∉ A := by
    ext A
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨X,hx,rfl⟩
      exact ⟨mem_lower.mp hx,last_not X⟩
    rintro ⟨ha,h⟩
    obtain ⟨X,rfl⟩ := lift_of_absent A h
    exact ⟨X,mem_lower.mpr ha,rfl⟩
  rw [upper_card,degree,← card_image_of_injective _ lift_inj,h,add_comm,
    card_filter_add_card_filter_not]

theorem upper_subset (h : Down E) : upper E ⊆ lower E :=
  fun _ hx => mem_lower.mpr (h _ (mem_upper.mp hx) _ (subset_insert _ _))

theorem lower_normal (h : Normal E) : Normal (lower E) where
  right := by
    intro X hx i hi j hij hj
    rw [mem_lower,liftSet,map_insert,map_erase]
    exact h.right _ (mem_lower.mp hx) _ ((mem_map' _).mpr hi) _
      (show i.castSucc < j.castSucc from hij) (mt (mem_map' _).mp hj)
  down := fun _ hx _ hs => mem_lower.mpr (h.down _ (mem_lower.mp hx) _ (map_subset_map.mpr hs))
  empty := by simpa [liftSet] using h.empty

theorem upper_right (h : Right E) : Right (upper E) := by
  intro X hx i hi j hij hj
  have h1 : i.castSucc ∈ withLast X := mem_insert_of_mem ((mem_map' Fin.castSuccEmb).mpr hi)
  have h2 : j.castSucc ∉ withLast X := fun ht =>
    hj ((mem_map' Fin.castSuccEmb).mp ((mem_insert.mp ht).resolve_left (Fin.castSucc_lt_last j).ne))
  have hh := h _ (mem_upper.mp hx) _ h1 j.castSucc (by exact hij) h2
  rw [mem_upper,withLast,liftSet,map_insert,map_erase]
  rw [withLast,erase_insert_of_ne (Fin.castSucc_lt_last i).ne.symm,insert_comm] at hh
  exact hh

theorem upper_down (h : Down E) : Down (upper E) :=
  fun _ hx _ hs => mem_upper.mpr (h _ (mem_upper.mp hx) _ (insert_subset_insert _ (map_subset_map.mpr hs)))

theorem upper_normal (h : Normal E) (he : (upper E).Nonempty) : Normal (upper E) := by
  obtain ⟨X,hx⟩ := he
  exact ⟨upper_right h.right,upper_down h.down,upper_down h.down X hx _ (empty_subset _)⟩

theorem section_union (X Y Z : Finset (Fin n)) :
    (withLast X ∪ liftSet Y ∪ liftSet Z).card = (X ∪ Y ∪ Z).card + 1 := by
  have e : withLast X ∪ liftSet Y ∪ liftSet Z = withLast (X ∪ Y ∪ Z) := by
    simp [withLast,liftSet,map_union]
  rw [e,withLast,card_insert_of_notMem (last_not _),liftSet,card_map]

theorem section_cross (hc : Cross (u+1) E F G) : Cross u (upper E) (lower F) (lower G) := by
  intro X hx Y hy Z hz
  have hh := hc _ (mem_upper.mp hx) _ (mem_lower.mp hy) _ (mem_lower.mp hz)
  rw [section_union] at hh
  omega

@[simp] theorem initial_full (n : ℕ) : initial n n = univ := by ext; simp [initial]

theorem initial_card (h : k ≤ n) : (initial n k).card = k := by
  conv_rhs => rw [← card_range k]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    simpa [initial] using hi
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    rw [mem_range] at hi
    exact ⟨⟨i,by omega⟩,by simp [initial,hi],rfl⟩

theorem free_lift {a : ℕ} (hk : k ≤ n)
    (h : lower E = ball (initial n k) a) (he : upper E = lower E) :
    E = ball (initial (n+1) k) a := by
  have hi : initial (n+1) k = liftSet (initial n k) := by
    ext i
    by_cases hh : i = Fin.last n
    · subst i
      simp [initial,show ¬n < k by omega]
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hh
    rw [show j.castSucc = Fin.castSuccEmb j by rfl,liftSet,mem_map']
    simp [initial]
  ext A
  rcases lift_cases A with ⟨X,rfl⟩|⟨X,rfl⟩
  · rw [← mem_lower,h,mem_ball,mem_ball,hi,liftSet,liftSet,← map_inter,card_map]
  rw [← mem_upper,he,h,mem_ball,mem_ball,hi]
  have eq : withLast X ∩ liftSet (initial n k) = liftSet X ∩ liftSet (initial n k) := by
    ext i
    simp only [withLast,mem_inter,mem_insert]
    have := last_not (initial n k)
    grind
  rw [eq,liftSet,liftSet,← map_inter,card_map]

end ThreeWise
