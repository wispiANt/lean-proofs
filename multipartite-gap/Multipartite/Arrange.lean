module
public import Multipartite.FourExact
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
namespace Gap.Four.Fast
open Finset Project
open scoped Classical

def sorted (y v : Code) : Prop := Monotone (fun i => y i * 9 + v i)

def Balanced (l : ℕ) (F : List Tag) : Prop :=
  ∀ i : Fin 4, ∀ a ∈ F, (F.filter fun p => p.2 i = a.2 i).length = l+1

variable {k l : ℕ} (G : Graph k 4) (σ : Equiv.Perm (Fin 4))

/-- Coordinate i in the rearranged graph names the old color σ i. -/
abbrev reorder : Graph k 4 where
  V := G.V
  part := G.part
  onto := G.onto
  color x y := σ.symm (G.color x y)
  symm x y := congrArg σ.symm (G.symm x y)

theorem reorder_reach (i : Fin 4) :
    (reorder G σ).Reach i = G.Reach (σ i) := by
  have ha : (reorder G σ).Adj i = G.Adj (σ i) := by
    funext x y
    exact propext (and_congr Iff.rfl (σ.symm_apply_eq))
  unfold Graph.Reach
  rw [ha]

theorem reorder_rep (i : Fin 4) : (reorder G σ).rep i = G.rep (σ i) := by
  funext x
  unfold Graph.rep
  congr 1
  rw [reorder_reach]

theorem reorder_cost : G.cost ≤ (reorder G σ).cost := by
  obtain ⟨S,hS,hc⟩ := (reorder G σ).exists_min (by decide)
  rw [← hc]
  let f (p : Fin 4 × G.V) := (σ p.1,p.2)
  refine le_trans (G.cost_le (S := S.image f) ?_) card_image_le
  intro x
  obtain ⟨p,hp,hr⟩ := hS x
  rw [reorder_reach] at hr
  exact ⟨f p,mem_image_of_mem _ hp,hr⟩

theorem reorder_code (A : List G.V) (x : G.V) (i : Fin 4) :
    (code (reorder G σ) A x).2 i = (code G A x).2 (σ i) := by
  simp only [Project.code,reorder_rep]

theorem reorder_inter (x y : G.V) :
    ((reorder G σ).word x ∩ (reorder G σ).word y).card = (G.word x ∩ G.word y).card := by
  rw [← agreement_pair (reorder G σ) x y [], ← agreement_pair G x y []]
  apply card_equiv σ
  intro i
  simp only [mem_filter,mem_univ,reorder_code]

theorem reorder_limit (hl : Limit G l) : Limit (reorder G σ) l := by
  intro x y h
  rw [reorder_inter]
  exact hl _ _ h

theorem reorder_separate : Separate (reorder G σ) = Separate G := by
  funext x y
  unfold Separate
  rw [← card_pos,← card_pos,reorder_inter]

theorem arrange (A : List G.V) (y v : G.V) :
    ∃ π : Equiv.Perm (Fin 4),
      sorted (code (reorder G π) A y).2 (code (reorder G π) A v).2 := by
  let f := fun i => (code G A y).2 i * 9 + (code G A v).2 i
  refine ⟨Tuple.sort f, ?_⟩
  unfold sorted
  simp only [reorder_code]
  exact Tuple.monotone_sort f

def rank (w : Code) := w 0 + 9*w 1 + 81*w 2 + 729*w 3

/-- The multiplicities in a balanced frame count actual component representatives,
independently of the permutation used to sort its colors. -/
def Uniform (l : ℕ) (A : List G.V) : Prop :=
  ∀ i : Fin 4, ∀ x ∈ A, A.countP (fun y => G.rep i y = G.rep i x) = l+1

theorem uniform_of_balanced (A : List G.V) (h : Balanced l (frame (reorder G σ) A)) :
    Uniform G l A := by
  intro i x hx
  obtain ⟨j,rfl⟩ := σ.surjective i
  have hh := h j (code (reorder G σ) A x) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  unfold frame at hh
  rw [List.filter_map,List.length_map] at hh
  rw [List.countP_eq_length_filter, ← hh]
  apply congrArg List.length
  apply List.filter_congr
  intro y hy
  simp only [Function.comp_apply,reorder_rep,Project.code,
    List.idxOf_inj (List.mem_map.mpr ⟨y,hy,rfl⟩ : G.rep (σ j) y ∈ A.map (G.rep (σ j)))]

/-- Replacing a single anchor in a uniform frame leaves its word fixed.
A positive number of other anchors have its representative in every color. -/
theorem replacement (hl : 1 ≤ l) (x u t : G.V) (A : List G.V)
    (hu : Uniform G l (x::u::A)) (ht : Uniform G l (x::t::A)) :
    G.word u = G.word t := by
  unfold Graph.word
  congr 1
  funext i
  refine Prod.ext rfl ?_
  change G.rep i u = G.rep i t
  let f (a : G.V) := decide (G.rep i a = G.rep i u)
  have h₁ := hu i u (by simp)
  change (x::u::A).countP f = l+1 at h₁
  have h₂ : (x::A).countP f = l := by
    simp only [List.countP_cons] at h₁ ⊢
    rw [ite_eq_left (show f u = true from decide_eq_true rfl)] at h₁
    omega
  obtain ⟨a,ha,he⟩ := List.countP_pos_iff.mp (show 0 < (x::A).countP f by omega)
  have ha' : a ∈ x::t::A := by simp at ha ⊢; tauto
  have h₃ := ht i a ha'
  rw [of_decide_eq_true he] at h₃
  change (x::t::A).countP f = l+1 at h₃
  simp only [List.countP_cons] at h₂ h₃
  have hft : f t = true := by by_contra h; rw [ite_eq_right h] at h₃; omega
  exact (of_decide_eq_true hft).symm

theorem Uniform.perm {A B : List G.V} (hu : Uniform G l A) (h : A.Perm B) :
    Uniform G l B := by
  intro i x hx
  have hh := hu i x (h.mem_iff.mpr hx)
  rw [List.countP_eq_length_filter] at hh ⊢
  exact (h.filter _).length_eq.symm.trans hh

theorem code_prefix (A B : List G.V) (x : G.V) (h : x ∈ A) :
    code G (A ++ B) x = code G A x := by
  refine Prod.ext rfl ?_
  funext i
  simp only [Project.code,List.map_append]
  exact List.idxOf_append_of_mem (List.mem_map.mpr ⟨x,h,rfl⟩)

theorem sorted_append (A B : List G.V) (y v : G.V) (hy : y ∈ A) (hv : v ∈ A)
    (h : sorted (code G A y).2 (code G A v).2) :
    sorted (code G (A ++ B) y).2 (code G (A ++ B) v).2 := by
  rwa [code_prefix G A B y hy,code_prefix G A B v hv]

theorem order_mates (A : List G.V) (z w : G.V)
    (h : G.part w = G.part z) (s : Separate G z w) :
    ∃ a b, G.part a = G.part z ∧ G.part b = G.part z ∧ Separate G a b ∧
      rank (code G A a).2 ≤ rank (code G A b).2 ∧ [a,b].Perm [z,w] := by
  rcases le_total (rank (code G A z).2) (rank (code G A w).2) with he|he
  · exact ⟨z,w,rfl,h,s,he,.refl _⟩
  · exact ⟨w,z,h,rfl,fun e => by rw [inter_comm]; exact s e.symm,he,.swap _ _ _⟩

def ThreeCert : Prop :=
  ∀ H : Graph 3 4, ∀ l : ℕ, 1 ≤ l → l ≤ 2 → Limit H l →
    ∀ x u y v z w : H.V,
    let A := [x,u,y,v,z,w]
    (A.map fun a => (H.part a).val) = [0,0,1,1,2,2] →
    A.Pairwise (Separate H) → (H.word x ∩ H.word y).card = l →
    sorted (code H A y).2 (code H A v).2 →
    rank (code H [x,u,y,v] z).2 ≤ rank (code H [x,u,y,v] w).2 →
    H.cost ≤ 5 ∨ Balanced l (frame H A)

def FourCert : Prop :=
  ∀ H : Graph 4 4, ∀ l : ℕ, 1 ≤ l → l ≤ 3 → Limit H l →
    ∀ x u y v z w t : H.V,
    let A := [x,u,y,v,z,w,t]
    (A.map fun a => (H.part a).val) = [0,0,1,1,2,2,3] →
    A.Pairwise (Separate H) → (H.word x ∩ H.word y).card = l →
    sorted (code H A y).2 (code H A v).2 →
    rank (code H [x,u,y,v] z).2 ≤ rank (code H [x,u,y,v] w).2 →
    H.cost ≤ 4

theorem three (cert : ThreeCert) (G₀ : Graph 3 4) : G₀.cost ≤ 5 := by
  by_contra! bad₀
  obtain ⟨H,bad,x,y,hx,hy,l,hl,hu,hlim,he⟩ := canonical G₀ (by decide) bad₀
  change H.part x = 0 at hx
  change H.part y = 1 at hy
  obtain ⟨z,hz⟩ := H.onto 2
  obtain ⟨v,hv,sv⟩ := mate H bad (by decide) y
  obtain ⟨w,hw,sw⟩ := mate H bad (by decide) z
  have ff : ∀ u, H.part x = H.part u → ¬(H.word x ∩ H.word u).Nonempty →
      Uniform H l [x,u,y,v,z,w] := by
    intro u eu du
    obtain ⟨π,hπ⟩ := arrange H [x,u,y,v] y v
    obtain ⟨a,b,ha,hb,hs,hr,hp⟩ :=
      order_mates (reorder H π) [x,u,y,v] z w hw (by rwa [reorder_separate])
    change H.part a = H.part z at ha
    change H.part b = H.part z at hb
    rw [reorder_separate] at hs
    have sep : [x,u,y,v,a,b].Pairwise (Separate H) := by
      have vv := sv hv.symm
      have ww := hs (ha.trans hb.symm)
      simp at vv ww du
      simp [Separate,← eu,hv,ha,hb,hx,hy,hz,vv,ww,du]
    have schedule : ([x,u,y,v,a,b].map fun p => (H.part p).val) = [0,0,1,1,2,2] := by
      simp [← eu,hv,ha,hb,hx,hy,hz]
    have res := cert (reorder H π) l hl (by omega) (reorder_limit H π hlim)
      x u y v a b schedule (by rwa [reorder_separate]) ((reorder_inter H π x y).trans he)
      (sorted_append (reorder H π) [x,u,y,v] [a,b] y v (by simp) (by simp) hπ) hr
    have bal := res.resolve_left (fun h => bad.not_ge ((reorder_cost H π).trans h))
    exact Uniform.perm H (uniform_of_balanced H π _ bal)
      (hp.append_left [x,u,y,v])
  apply bad.not_ge
  apply Check.unique_mate H x
  intro u t eu et du dt
  exact replacement H hl x u t [y,v,z,w] (ff u eu du) (ff t et dt)

theorem four (cert : FourCert) (G₀ : Graph 4 4) : G₀.cost ≤ 4 := by
  by_contra! bad₀
  obtain ⟨H,bad,x,y,hx,hy,l,hl,hu,hlim,he⟩ := canonical G₀ (by decide) bad₀
  change H.part x = 0 at hx
  change H.part y = 1 at hy
  obtain ⟨z,hz⟩ := H.onto 2
  obtain ⟨t,ht⟩ := H.onto 3
  obtain ⟨u,eu,su⟩ := mate H bad (by decide) x
  obtain ⟨v,hv,sv⟩ := mate H bad (by decide) y
  obtain ⟨w,hw,sw⟩ := mate H bad (by decide) z
  obtain ⟨π,hπ⟩ := arrange H [x,u,y,v] y v
  obtain ⟨a,b,ha,hb,hs,hr,_⟩ :=
    order_mates (reorder H π) [x,u,y,v] z w hw (by rwa [reorder_separate])
  change H.part a = H.part z at ha
  change H.part b = H.part z at hb
  rw [reorder_separate] at hs
  have sep : [x,u,y,v,a,b,t].Pairwise (Separate H) := by
    have uu := su eu.symm
    have vv := sv hv.symm
    have ww := hs (ha.trans hb.symm)
    simp at vv ww uu
    simp [Separate,eu,hv,ha,hb,hx,hy,hz,ht,vv,ww,uu]
  have schedule : ([x,u,y,v,a,b,t].map fun p => (H.part p).val) = [0,0,1,1,2,2,3] := by
    simp [eu,hv,ha,hb,hx,hy,hz,ht]
  have res := cert (reorder H π) l hl (by omega) (reorder_limit H π hlim)
    x u y v a b t schedule (by rwa [reorder_separate]) ((reorder_inter H π x y).trans he)
    (sorted_append (reorder H π) [x,u,y,v] [a,b,t] y v (by simp) (by simp) hπ) hr
  exact bad.not_ge ((reorder_cost H π).trans res)
end Gap.Four.Fast
