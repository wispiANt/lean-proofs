module

public import LST.CoreReduction
public import LST.Levels

@[expose] public section

namespace LST
open Finset
variable {n m t : ℕ} {A B : Family n} {a b : Point n} {i : Fin n}

def first (hm : m ≤ n) : Point n := univ.map (Fin.castLEEmb hm)
def traceAt (hm : m ≤ n) (A : Family n) (a : Point n) : Family m :=
  univ.filter fun x => x.map (Fin.castLEEmb hm) ∪ a ∈ A

variable {hm : m ≤ n}
@[simp] theorem trace_mem {x : Point m} :
    x ∈ traceAt hm A a ↔ x.map (Fin.castLEEmb hm) ∪ a ∈ A := by simp [traceAt]

theorem in_first (hm : m ≤ n) (j : Fin m) : Fin.castLEEmb hm j ∈ first hm :=
  mem_map.mpr ⟨j,mem_univ _,rfl⟩

theorem member_first (hm : m ≤ n) (x : Point m) : x.map (Fin.castLEEmb hm) ⊆ first hm :=
  map_subset_map.mpr (subset_univ _)

theorem trace_eq (hm : m ≤ n) (A : Family n) (a : Point n) :
    traceAt hm A a = restrictTo (Fin.castLEEmb hm) (slice (first hm) A a) := by
  ext x
  simp [member_first]

theorem trace_mass (hm : m ≤ n) (A : Family n) (a : Point n) (p : ℝ) :
    μ p (traceAt hm A a) = mass p (first hm) (slice (first hm) A a) := by
  rw [trace_eq,restrict_mass]
  have e : slice (first hm) (slice (first hm) A a) ∅ = slice (first hm) A a := by
    ext; simp
  exact congrArg (mass p (first hm)) e

theorem trace_inc (hm : m ≤ n) (ha : Increasing A) (a : Point n) :
    Increasing (traceAt hm A a) := by
  intro x hx y hy
  exact trace_mem.mpr (ha _ (trace_mem.mp hx) _
    (union_subset_union (map_subset_map.mpr hy) (Subset.refl _)))

theorem trace_mono (hm : m ≤ n) (ha : Increasing A) (hab : a ⊆ b) :
    traceAt hm A a ⊆ traceAt hm A b :=
  fun _ hx => trace_mem.mpr (ha _ (trace_mem.mp hx) _ (union_subset_union (Subset.refl _) hab))

theorem trace_shift (hs : Shifted A) (ha : a ⊆ (first hm)ᶜ) :
    Shifted (traceAt hm A a) := by
  intro x hx i j hij hi hj
  have ei : Fin.castLEEmb hm i ∉ a := fun e => mem_compl.mp (ha e) (in_first hm i)
  have ej : Fin.castLEEmb hm j ∉ a := fun e => mem_compl.mp (ha e) (in_first hm j)
  have he := hs _ (trace_mem.mp hx) (Fin.castLEEmb hm i) (Fin.castLEEmb hm j)
    ((Fin.castLE_lt_castLE_iff hm).mpr hij) (by simp only [mem_union,mem_map',hi,ei,or_self,not_false_eq_true])
    (mem_union_left _ ((mem_map' _).mpr hj))
  have eq : ∀ c : Point n, (c ∪ a).erase (Fin.castLEEmb hm j) =
      c.erase (Fin.castLEEmb hm j) ∪ a := by
    intro c
    ext k
    by_cases e : k = Fin.castLEEmb hm j
    · subst k; simp only [mem_erase,mem_union,ej,ne_eq,not_true_eq_false,false_and,or_self]
    · simp only [mem_erase,mem_union,ne_eq,e,not_false_eq_true,true_and]
  rwa [trace_mem,map_insert,map_erase,insert_union,← eq]

theorem trace_cross (h : Cross t A B) (ha : a ⊆ (first hm)ᶜ) :
    Cross t (traceAt hm A a) (traceAt hm B ((first hm)ᶜ \ a)) := by
  rw [trace_eq,trace_eq]
  exact restrict_cross (slice_cross h ha) _

theorem before_tail (hi : i ∈ (first hm)ᶜ) (j : Fin m) : Fin.castLEEmb hm j < i := by
  have hmi : m ≤ i.val := by
    by_contra! hn
    exact mem_compl.mp hi (in_first hm ⟨i.val,hn⟩)
  change j.val < i.val
  exact lt_of_lt_of_le j.isLt hmi

theorem trace_extends (hs : Shifted A) (ha : a ⊆ (first hm)ᶜ)
    (hi : i ∈ (first hm)ᶜ) (hn : i ∉ a) :
    Extends (traceAt hm A a) (traceAt hm A (insert i a)) := by
  intro x hx j hj
  rw [trace_mem,union_insert] at hx
  have ei : i ∉ x.map (Fin.castLEEmb hm) := fun e => mem_compl.mp hi (member_first hm x e)
  have ej : Fin.castLEEmb hm j ∉ a := fun e => mem_compl.mp (ha e) (in_first hm j)
  have he := hs _ hx _ _ (before_tail hi j)
    (by simp only [mem_insert,mem_union,true_and,not_or,not_false_eq_true,(before_tail hi j).ne,ej,mem_map',hj]) (mem_insert_self _ _)
  rw [erase_insert (by simp [ei,hn])] at he
  rwa [trace_mem,map_insert,insert_union]

def Nearest (t : ℕ) (hm : m ≤ n) (A : Family n) (a : Point n) (d : ℕ) : Prop :=
  d ≤ t ∧ (∀ b ∈ A, d ≤ (b \ (first hm ∪ a)).card) ∧
    (d = t ∨ ∃ b ∈ A, (b \ (first hm ∪ a)).card = d)

theorem nearest_exists (t : ℕ) (hm : m ≤ n) (an : A.Nonempty) (a : Point n) :
    ∃ d, Nearest t hm A a d := by
  obtain ⟨b,hb,he⟩ := exists_min_image A (fun b => (b \ (first hm ∪ a)).card) an
  let k := (b \ (first hm ∪ a)).card
  refine ⟨min t k,min_le_left _ _,fun c hc => (min_le_right _ _).trans (he c hc),?_⟩
  rcases le_total t k with h|h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr ⟨b,hb,(min_eq_right h).symm⟩

variable {d e : ℕ}
theorem Nearest.zero (hd : Nearest t hm A a d) (ht : 0 < t) (ha : Increasing A) :
    d = 0 ↔ (traceAt hm A a).Nonempty := by
  constructor
  · intro h
    rcases hd.2.2 with he|⟨b,hb,he⟩
    · omega
    rw [h] at he
    exact ⟨univ,trace_mem.mpr (ha _ hb _ (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)))⟩
  · rintro ⟨x,hx⟩
    have he := hd.2.1 _ (trace_mem.mp hx)
    rw [sdiff_eq_empty_iff_subset.mpr (union_subset_union (member_first hm x) (Subset.refl _)),
      card_empty] at he
    omega

theorem Nearest.adjacent (hd : Nearest t hm A a d) (he : Nearest t hm A (insert i a) e) :
    d ≤ e+1 := by
  rcases he.2.2 with ht|⟨b,hb,hb'⟩
  · have := hd.1; omega
  rw [union_insert,sdiff_insert] at hb'
  have h := hd.2.1 b hb
  by_cases hi : i ∈ b \ (first hm ∪ a)
  · rw [card_erase_of_mem hi] at hb'
    omega
  · rw [erase_eq_of_notMem hi] at hb'
    omega

theorem Nearest.opposite (hd : Nearest t hm A a d) (h : Cross t A B) :
    traceAt hm B ((first hm)ᶜ \ a) ⊆ threshold m (t-d) := by
  intro x hx
  rw [mem_threshold]
  rcases hd.2.2 with ht|⟨b,hb,he⟩
  · omega
  have hi := h b hb _ (trace_mem.mp hx)
  have sub : b ∩ (x.map (Fin.castLEEmb hm) ∪ ((first hm)ᶜ \ a)) ⊆
      x.map (Fin.castLEEmb hm) ∪ (b \ (first hm ∪ a)) := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    rcases mem_union.mp h₂ with h₂|h₂
    · exact mem_union_left _ h₂
    obtain ⟨hj,hja⟩ := mem_sdiff.mp h₂
    exact mem_union_right _ (mem_sdiff.mpr ⟨h₁,by simp [mem_compl.mp hj,hja]⟩)
  have hc := (hi.trans (card_le_card sub)).trans (card_union_le _ _)
  rw [card_map,he] at hc
  omega
end LST
