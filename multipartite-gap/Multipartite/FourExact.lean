module
public import Multipartite.FourRename
@[expose] public section
namespace Gap.Four.Project
open Finset
open scoped Classical
variable {k l b : ℕ} (G : Graph k 4)

def agreement (u v : Code) := (univ.filter fun i => u i = v i).card

theorem agreement_pair (x y : G.V) (A : List G.V) :
    agreement (code G (x::y::A) x).2 (code G (x::y::A) y).2 = (G.word x ∩ G.word y).card := by
  let f := fun i => (i,G.rep i x)
  unfold agreement
  rw [← card_image_of_injective _ (show Function.Injective f from fun _ _ h => congrArg Prod.fst h)]
  congr 1
  ext ⟨i,p⟩
  simp [Graph.word,f,code,List.idxOf_cons, Prod.mk.injEq]
  grind

theorem max_pair (hk : 2 ≤ k) (bad : b < G.cost) :
    ∃ x y, G.part x ≠ G.part y ∧ ∃ m, 1 ≤ m ∧ b + m < 8 ∧
      Limit G m ∧ (G.word x ∩ G.word y).card = m := by
  let _ := Fintype.ofFinite G.V
  let S := (univ : Finset (G.V × G.V)).filter fun p => G.part p.1 ≠ G.part p.2
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := G.onto ⟨0,by omega⟩
    obtain ⟨y,hy⟩ := G.onto ⟨1,by omega⟩
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,by simp [hx,hy]⟩⟩
  obtain ⟨⟨x,y⟩,h,hmax⟩ := exists_max_image S
    (fun p => (G.word p.1 ∩ G.word p.2).card) ne
  have hxy : G.part x ≠ G.part y := (mem_filter.mp h).2
  refine ⟨x,y,hxy,_,card_pos.mpr (G.meet hxy),?_,?_,rfl⟩
  · have := G.endpoints hxy
    omega
  exact fun a b hab => hmax (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)

theorem canonical (hk : 2 ≤ k) (bad : b < G.cost) :
    ∃ H : Graph k 4, b < H.cost ∧ ∃ x y, H.part x = ⟨0,by omega⟩ ∧
      H.part y = ⟨1,by omega⟩ ∧ ∃ m, 1 ≤ m ∧ b + m < 8 ∧
      Limit H m ∧ (H.word x ∩ H.word y).card = m := by
  obtain ⟨x,y,h,m,lo,hi,hl,he⟩ := max_pair G hk bad
  obtain ⟨e,hx,hy⟩ := move_pair hk _ _ h
  refine ⟨rename G e,by rwa [cost_eq],x,y,hx,hy,m,lo,hi,?_,?_⟩
  · intro u v huv
    rw [word_eq G e u,word_eq G e v]
    exact hl u v (fun t => huv (congrArg e t))
  · rwa [word_eq,word_eq]

theorem mate (bad : b < G.cost) (hb : 4 ≤ b) (x : G.V) :
    ∃ y, G.part y = G.part x ∧ Separate G x y := by
  obtain ⟨y,h,e⟩ := Check.mate G bad x ∅ (by simpa using hb)
  rw [union_empty] at e
  exact ⟨y,h.symm,fun _ => e⟩

def meetsLimit (l : ℕ) : List Tag → Bool
  | x::y::_ => decide (agreement x.2 y.2 = l)
  | _ => false

theorem meets (x y : G.V) (A : List G.V) (h : (G.word x ∩ G.word y).card = l) :
    meetsLimit l (frame G (x::y::A)) = true := by
  exact decide_eq_true ((agreement_pair G x y A).trans h)

abbrev Exception := List Tag → Code

def forced (guess : Exception) (F : List Tag) : Bool :=
  let initF := F.take 5
  let w := guess initF
  (List.finRange 4).all fun i =>
    decide (w i < 5) && (F[5]?.any fun p => p.2 i == w i)

theorem same_code (A : List G.V) (ha : A.length = 5) (x y : G.V) (guess : Exception)
    (hx : forced guess (frame G (A ++ [x]))) (hy : forced guess (frame G (A ++ [y]))) :
    G.word x = G.word y := by
  have hf : (frame G A).length = 5 := by simp [frame,ha]
  have property (z : G.V) (h : forced guess (frame G (A ++ [z]))) (i : Fin 4) :
      (code G A z).2 i = guess (frame G A) i ∧ (code G A z).2 i < A.length := by
    rw [frame_snoc] at h
    have a := List.all_eq_true.mp h i (List.mem_finRange i)
    simp only [← hf, List.take_left, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at a
    rw [a.2,ha,← hf]
    exact ⟨rfl,a.1⟩
  unfold Graph.word
  congr 1
  funext i
  obtain ⟨ex,tx⟩ := property x hx i
  obtain ⟨ey,ty⟩ := property y hy i
  have t := decode_code G A x x i tx
  rw [ex,← ey,decode_code G A x y i ty] at t
  exact t.symm

abbrev Tests := List Tag → List Test

def checkThree (l i j m n : ℕ) (tests : Tests) (guess : Exception) : Bool :=
  (enumerate l [i,j,j,m,m,i]).all fun F =>
    !meetsLimit l F || refutes 3 l 5 n (tests F) F || forced guess F

def checkFour (l i j m r n : ℕ) (tests : Tests) : Bool :=
  (enumerate l [i,j,j,m,m,r,r,i]).all fun F =>
    !meetsLimit l F || refutes 4 l 4 n (tests F) F

theorem three (cert : ∀ l : ℕ, 1 ≤ l → l ≤ 2 →
    ∃ n tests guess, checkThree l 0 1 2 n tests guess = true)
    (G₀ : Graph 3 4) : G₀.cost ≤ 5 := by
  by_contra! bad₀
  obtain ⟨H,bad,x,y,hx,hy,l,hl,hu,hlim,he⟩ := canonical G₀ (by decide) bad₀
  change H.part x = 0 at hx
  change H.part y = 1 at hy
  obtain ⟨n,tests,guess,good⟩ := cert l hl (by omega)
  obtain ⟨z,hz⟩ := H.onto 2
  obtain ⟨v,hv,sv⟩ := mate H bad (by decide) y
  obtain ⟨w,hw,sw⟩ := mate H bad (by decide) z
  let A := [x,y,v,z,w]
  have ff : ∀ u, H.part x = H.part u → ¬(H.word x ∩ H.word u).Nonempty →
      forced guess (frame H (A ++ [u])) = true := by
    intro u eu du
    have sep : (A ++ [u]).Pairwise (Separate H) := by
      have vv := sv hv.symm
      have ww := sw hw.symm
      simp at vv ww du
      simp [A,Separate,← eu,hv,hw,hx,hy,hz,vv,ww,du]
    have mem := normalized H _ hlim sep
    simp only [A,List.cons_append,List.nil_append,List.map_cons,List.map_nil,hv,hw,hz,← eu,hx,hy] at mem
    have a := List.all_eq_true.mp good _ mem
    have hm := meets H x y [v,z,w,u] he
    change (!meetsLimit l (frame H (A ++ [u])) ||
      refutes 3 l 5 n (tests (frame H (A ++ [u]))) (frame H (A ++ [u])) ||
      forced guess (frame H (A ++ [u]))) = true at a
    have hh : meetsLimit l (frame H (A ++ [u])) = true := hm
    simp only [hh,Bool.not_true,Bool.false_or,Bool.or_eq_true] at a
    exact a.resolve_left fun h => bad.not_ge (sound H _ hlim x n _ h)
  apply bad.not_ge
  apply Check.unique_mate H x
  intro u t eu et du dt
  exact same_code H A rfl u t guess (ff u eu du) (ff t et dt)

theorem four (cert : ∀ l : ℕ, 1 ≤ l → l ≤ 3 →
    ∃ n tests, checkFour l 0 1 2 3 n tests = true)
    (G₀ : Graph 4 4) : G₀.cost ≤ 4 := by
  by_contra! bad₀
  obtain ⟨H,bad,x,y,hx,hy,l,hl,hu,hlim,he⟩ := canonical G₀ (by decide) bad₀
  change H.part x = 0 at hx
  change H.part y = 1 at hy
  obtain ⟨n,tests,good⟩ := cert l hl (by omega)
  obtain ⟨z,hz⟩ := H.onto 2
  obtain ⟨t,ht⟩ := H.onto 3
  obtain ⟨u,hu,su⟩ := mate H bad (by decide) x
  obtain ⟨v,hv,sv⟩ := mate H bad (by decide) y
  obtain ⟨w,hw,sw⟩ := mate H bad (by decide) z
  obtain ⟨q,hq,sq⟩ := mate H bad (by decide) t
  let A := [x,y,v,z,w,t,q,u]
  have sep : A.Pairwise (Separate H) := by
    have uu := su hu.symm
    have vv := sv hv.symm
    have ww := sw hw.symm
    have qq := sq hq.symm
    simp at uu vv ww qq
    simp [A,Separate,hu,hv,hw,hq,hx,hy,hz,ht,uu,vv,ww,qq]
  have mem := normalized H _ hlim sep
  simp only [A,List.map_cons,List.map_nil,hv,hw,hz,hu,hq,ht,hx,hy] at mem
  have a := List.all_eq_true.mp good _ mem
  have hm := meets H x y [v,z,w,t,q,u] he
  simp only [hm,Bool.not_true,Bool.false_or] at a
  exact bad.not_ge (sound H _ hlim x n _ a)
end Gap.Four.Project
