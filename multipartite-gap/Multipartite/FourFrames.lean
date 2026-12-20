module
public import Multipartite.FourProjection
@[expose] public section
namespace Gap.Four.Project
open Finset
open scoped Classical

def acceptable (l : ℕ) (F : List Tag) (p : Tag) : Bool :=
  F.all fun q => if p.1 == q.1 then (List.finRange 4).all (fun i => p.2 i != q.2 i)
    else compatible F.length l p q

def extend (l : ℕ) (Fs : List (List Tag)) (part : ℕ) : List (List Tag) :=
  Fs.flatMap fun F =>
    ((domain (letters F)).filter (fun w => acceptable l F (part,w))).map fun w =>
      F ++ [(part,w)]

def enumerate (l : ℕ) (schedule : List ℕ) := schedule.foldl (extend l) [[]]

variable {k l b : ℕ} (G : Graph k 4) (A : List G.V)

theorem code_stable (x y : G.V) (hx : x ∈ A) :
    code G (A ++ [y]) x = code G A x := by
  refine Prod.ext rfl ?_
  funext i
  simp only [code,List.map_append]
  exact List.idxOf_append_of_mem (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem frame_snoc (y : G.V) : frame G (A ++ [y]) = frame G A ++ [code G A y] := by
  have hy : code G (A ++ [y]) y = code G A y := by
    refine Prod.ext rfl ?_
    funext i
    simp only [code,List.map_append]
    by_cases h : G.rep i y ∈ A.map (G.rep i)
    · exact List.idxOf_append_of_mem h
    rw [List.idxOf_append_of_notMem h,List.idxOf_eq_length_iff.mpr h]
    simp
  unfold frame
  rw [List.map_append,List.map_singleton,hy,List.map_congr_left (code_stable G A · y)]

def Separate (x y : G.V) :=
  G.part x = G.part y → ¬(G.word x ∩ G.word y).Nonempty

theorem normalized (hl : Limit G l) (h : A.Pairwise (Separate G)) :
    frame G A ∈ enumerate l (A.map fun x => (G.part x).val) := by
  induction A using List.reverseRecOn with
  | nil => simp [frame,enumerate]
  | append_singleton A x ih =>
    obtain ⟨ha,_,hs⟩ := List.pairwise_append.mp h
    rw [frame_snoc,List.map_append,enumerate,List.foldl_append]
    apply List.mem_flatMap.mpr
    refine ⟨_,ih ha,List.mem_map.mpr ⟨(code G A x).2, List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
    · exact (List.mem_product.mp (List.mem_filter.mp (inside G A hl x)).1).2
    · apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      change (if (G.part x).val == (G.part y).val then _ else _) = true
      split
      next e =>
        apply List.all_eq_true.mpr
        intro i _
        apply bne_iff_ne.mpr
        intro eq
        have old : (code G A y).2 i < A.length := by
          simpa [code] using List.idxOf_lt_length_iff.mpr
            (List.mem_map.mpr ⟨y,hy,rfl⟩ : G.rep i y ∈ A.map (G.rep i))
        have he := decode_code G A x x i (by rwa [eq])
        rw [eq,decode_code G A x y i old] at he
        exact hs y hy x (by simp) (Fin.ext (eq_of_beq e).symm)
          ⟨_,mem_inter.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,mem_image.mpr ⟨i,mem_univ _,he.symm⟩⟩⟩
      next =>
        rw [show (frame G A).length = A.length by simp [frame]]
        exact compat G A hl x y

theorem via_frames (hl : Limit G l) (h : A.Pairwise (Separate G)) (x : G.V)
    (tests : List Tag → List Test) (n : ℕ)
    (cert : (enumerate l (A.map fun z => (G.part z).val)).all
      (fun F => refutes k l b n (tests F) F) = true) : G.cost ≤ b :=
  sound G A hl x n _ (List.all_eq_true.mp cert _ (normalized G A hl h))

end Gap.Four.Project
