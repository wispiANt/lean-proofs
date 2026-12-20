module
public import Multipartite.Arrange
public import Multipartite.Mask
@[expose] public section
namespace Gap.Four.Fast
open Project Mask

/-- Ordered to match the input certificate arrays. The kernel checks
that the list includes every normalized sorted root. -/
def roots : ℕ → List (List Tag)
  | 1 =>
    [[(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,1,2,2]),(1,![1,0,3,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,1,2,2]),(1,![1,3,0,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,1,2,2]),(1,![3,0,1,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,1,2,2]),(1,![3,3,0,1])]]
  | 2 =>
    [[(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,1]),(1,![1,1,0,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,1]),(1,![1,1,0,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,1]),(1,![1,3,0,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,1]),(1,![1,3,0,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,1,0,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,1,0,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,1,3,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,3,0,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,3,0,1])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,3,0,3])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![1,3,3,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,1,2]),(1,![3,3,0,1])]]
  | 3 =>
    [[(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,0,1]),(1,![1,1,1,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,0,1]),(1,![1,1,3,0])],
     [(0,![0,0,0,0]),(0,![1,1,1,1]),(1,![0,0,0,1]),(1,![1,3,3,0])]]
  | _ => []

theorem ix_mono {k : ℕ} (G : Graph k 4) (A : List G.V) (z w : G.V) :
    ix (code G A w).2 ≤ ix (code G (A ++ [z]) w).2 := by
  classical
  have h (i : Fin 4) : (code G A w).2 i ≤ (code G (A ++ [z]) w).2 i := by
    simp only [Project.code,List.map_append,List.idxOf_append]
    split
    next => exact le_rfl
    next t => rw [List.idxOf_eq_length_iff.mpr t]; omega
  unfold ix
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  omega

def increasing (f : Code) : Bool :=
  f 0 ≤ f 1 && f 1 ≤ f 2 && f 2 ≤ f 3

def initial (l : ℕ) : List Tag → Bool
  | [x,_,y] => increasing y.2 && decide (agreement x.2 y.2 = l)
  | _ => false

def ordered : List Tag → Bool
  | [_,_,y,v] => increasing (fun i => y.2 i * 9 + v.2 i)
  | _ => false


def covered (l : ℕ) : Bool :=
  ((enumerate l [0,0,1]).filter (initial l)).all fun F =>
    ((extend l [F] 1).filter ordered).all fun S => decide (S ∈ roots l)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem covered_all (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 3) : covered l = true := by
  rcases (show l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl <;> decide +kernel

open scoped Classical
theorem increasing_of_mono {f : Code} (h : Monotone f) : increasing f = true := by
  simp only [increasing, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h (by decide),h (by decide)⟩,h (by decide)⟩

theorem root_mem {k l : ℕ} (G : Graph k 4) (x u y v : G.V)
    (hl : 1 ≤ l) (hl' : l ≤ 3) (hlim : Limit G l)
    (hpart : ([x,u,y,v].map fun z => (G.part z).val) = [0,0,1,1])
    (sep : [x,u,y,v].Pairwise (Separate G))
    (he : (G.word x ∩ G.word y).card = l)
    (hs : sorted (code G [x,u,y,v] y).2 (code G [x,u,y,v] v).2) :
    frame G [x,u,y,v] ∈ roots l := by
  classical
  have hmono : Monotone (code G [x,u,y] y).2 := by
    have hp : code G [x,u,y,v] y = code G [x,u,y] y :=
      code_stable G [x,u,y] y v (by simp)
    rw [hp] at hs
    intro i j hij
    have hv : (code G [x,u,y,v] v).2 j ≤ 4 := by
      simpa only [Project.code,List.length_map,List.length_cons,List.length_nil] using
        (List.idxOf_le_length (a := G.rep j v) (l := [x,u,y,v].map (G.rep j)))
    have h := hs hij
    dsimp only at h
    omega
  have hc : agreement (code G [x,u,y] x).2 (code G [x,u,y] y).2 = l := by
    rw [← he,← agreement_pair G x y []]
    unfold agreement
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp only [Project.code]
    rw [List.idxOf_inj (show G.rep i x ∈ [x,u,y].map (G.rep i) from List.mem_map.mpr ⟨x,by simp,rfl⟩),
      List.idxOf_inj (show G.rep i x ∈ [x,y].map (G.rep i) from List.mem_map.mpr ⟨x,by simp,rfl⟩)]
  have hi : initial l (frame G [x,u,y]) = true :=
    Bool.and_eq_true_iff.mpr ⟨increasing_of_mono hmono,decide_eq_true hc⟩
  have ho : ordered (frame G [x,u,y,v]) = true := increasing_of_mono hs
  have mem := normalized G _ hlim sep
  rw [hpart] at mem
  change frame G ([x,u,y] ++ [v]) ∈ extend l (enumerate l [0,0,1]) 1 at mem
  rw [frame_snoc] at mem
  obtain ⟨F,hF,hh⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp hh
  have hfix : F = frame G [x,u,y] := List.append_inj_left' eq rfl
  subst F
  have hm : frame G [x,u,y,v] ∈ extend l [frame G [x,u,y]] 1 := by
    change frame G ([x,u,y] ++ [v]) ∈ _
    rw [frame_snoc]
    exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,List.mem_map.mpr ⟨w,hw,eq⟩⟩
  have H := List.all_eq_true.mp (covered_all l hl hl') _ (List.mem_filter.mpr ⟨hF,hi⟩)
  exact of_decide_eq_true (List.all_eq_true.mp H _ (List.mem_filter.mpr ⟨hm,ho⟩))

end Gap.Four.Fast
