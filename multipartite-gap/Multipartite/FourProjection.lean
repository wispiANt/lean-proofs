module
public import Multipartite.FourCheck
/-!
For each coordinate the first anchor carrying a letter names that
letter. Unseen letters all have index `A.length`. Two equal indices
give a possible agreement. Only equal indices below `A.length` can
contribute to the upper bound on certain agreements.

The soundness proof decodes each proposed label at its named anchor.
Only valid indices are admitted. No injectivity of the projection on
the whole vertex set is assumed.
-/
@[expose] public section
namespace Gap.Four.Project
open Finset
open scoped Classical
abbrev Code := Fin 4 → ℕ
abbrev Tag := ℕ × Code
abbrev Test := List (Fin 4 × ℕ)

/-- Old letters are identified by the first anchor at which they
occur. The common star is the number of anchors. -/
def compatible (star limit : ℕ) (u v : Tag) : Bool :=
  u.1 == v.1 ||
  ((List.finRange 4).any (fun i => u.2 i == v.2 i) &&
   decide ((univ.filter (fun i => u.2 i = v.2 i ∧ u.2 i < star)).card ≤ limit))

def pool (star limit b : ℕ) (tests : List Test) : Check.Pool Tag Test where
  tests := tests.filter fun t => decide (t.length ≤ b) && t.all (fun q => decide (q.2 < star))
  avoids := fun t p => t.all fun q => p.2 q.1 != q.2
  compat := compatible star limit

def domain (letters : Fin 4 → List ℕ) : List Code :=
  (letters 0).flatMap fun a => (letters 1).flatMap fun b =>
    (letters 2).flatMap fun c => (letters 3).map fun d => ![a,b,c,d]

theorem domain_mem {L : Fin 4 → List ℕ} {w : Code} (h : ∀ i, w i ∈ L i) :
    w ∈ domain L := by
  refine List.mem_flatMap.mpr ⟨_,h 0,List.mem_flatMap.mpr ⟨_,h 1,
    List.mem_flatMap.mpr ⟨_,h 2,List.mem_map.mpr ⟨_,h 3,?_⟩⟩⟩⟩
  funext i
  fin_cases i <;> rfl

def letters (F : List Tag) (i : Fin 4) : List ℕ :=
  (F.length :: F.map fun p => p.2 i).eraseDups

def candidates (k limit : ℕ) (F : List Tag) : List Tag :=
  ((List.range k) ×ˢ domain (letters F)).filter fun p =>
    F.all (compatible F.length limit p)

variable {k : ℕ} (G : Graph k 4) (A : List G.V)

noncomputable def code (x : G.V) : Tag :=
  ((G.part x).val, fun i => (A.map (G.rep i)).idxOf (G.rep i x))

noncomputable def frame := A.map (code G A)

noncomputable def decode (x : G.V) (q : Fin 4 × ℕ) :=
  (q.1,(A.map (G.rep q.1))[q.2]?.getD x)

noncomputable def labels (x : G.V) (t : Test) : Finset (Fin 4 × G.V) :=
  (t.map (decode G A x)).toFinset

theorem decode_code (x y : G.V) (i : Fin 4) (h : (code G A y).2 i < A.length) :
    decode G A x (i,(code G A y).2 i) = (i,G.rep i y) := by
  have hh : (A.map (G.rep i)).idxOf (G.rep i y) < (A.map (G.rep i)).length := by
    rw [List.length_map]
    exact h
  simp only [decode,code,List.getElem?_eq_getElem hh,List.getElem_idxOf hh,Option.getD_some]

def Limit (l : ℕ) := ∀ x y, G.part x ≠ G.part y → (G.word x ∩ G.word y).card ≤ l

variable {l b : ℕ}

theorem compat (hl : Limit G l) (x y : G.V) :
    compatible A.length l (code G A x) (code G A y) = true := by
  by_cases h : G.part x = G.part y
  · simp [compatible,code,h]
  apply Bool.or_eq_true_iff.mpr
  right
  apply Bool.and_eq_true_iff.mpr
  constructor
  · let c := G.color x y
    have e : G.rep c x = G.rep c y := G.rep_eq (.single ⟨h,rfl⟩)
    exact List.any_eq_true.mpr ⟨c,List.mem_finRange c,by simp [code,e]⟩
  apply decide_eq_true
  let f : Fin 4 → Fin 4 × G.V := fun i => (i,G.rep i x)
  rw [← card_image_of_injective _ (show Function.Injective f from
    fun _ _ e => congrArg Prod.fst e)]
  apply le_trans _ (hl x y h)
  apply card_le_card
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨e,t⟩ := (mem_filter.mp hi).2
  have he : G.rep i x = G.rep i y := by
    have a := decode_code G A x x i t
    rw [e, decode_code G A x y i (by rwa [← e])] at a
    exact congrArg Prod.snd a.symm
  exact mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,
    mem_image.mpr ⟨i,mem_univ _,Prod.ext rfl he.symm⟩⟩

theorem inside (hl : Limit G l) (x : G.V) :
    code G A x ∈ candidates k l (frame G A) := by
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_product.mpr
    refine ⟨List.mem_range.mpr (G.part x).isLt,domain_mem ?_⟩
    intro i
    simp only [letters, List.mem_eraseDups, List.mem_cons, frame,List.length_map]
    by_cases h : G.rep i x ∈ A.map (G.rep i)
    · obtain ⟨y,hy,e⟩ := List.mem_map.mp h
      right
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨y,hy,rfl⟩,by simp [code,e]⟩
    · left
      simpa [code] using List.idxOf_eq_length_iff.mpr h
  · apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
    simpa [frame] using compat G A hl x y

theorem realizes (hl : Limit G l) (x : G.V) (tests : List Test) :
    Check.Realizes (pool A.length l b tests) G (code G A) (labels G A x) b := by
  constructor
  · intro t ht
    have he : t.length ≤ b := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp ht).2).1
    exact (List.toFinset_card_le _).trans (by simpa using he)
  · intro t ht y hy
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ hij
    apply bne_iff_ne.mpr
    change (code G A y).2 i ≠ j
    rintro rfl
    by_cases old : (code G A y).2 i < A.length
    · exact hy ⟨_,mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_,hij,decode_code G A x y i old⟩),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩
    -- Tests must use only old letters.
    exact old (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp ht).2).2 _ hij))
  · exact compat G A hl

def refutes (k l b n : ℕ) (tests : List Test) (F : List Tag) :=
  Check.blocked (pool F.length l b tests) n (candidates k l F)

theorem sound (hl : Limit G l) (x : G.V) (n : ℕ) (tests : List Test)
    (h : refutes k l b n tests (frame G A) = true) : G.cost ≤ b := by
  apply Check.sound _ G (realizes G A hl x tests) n _ (inside G A hl)
  unfold refutes at h
  rwa [show (frame G A).length = A.length by simp [frame]] at h

end Gap.Four.Project
