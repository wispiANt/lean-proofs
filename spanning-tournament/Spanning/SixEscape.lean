module

public import Spanning.FiveTight

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T D : Digraph n} {s F A R H : List (Fin n)} {X : Fin n → Prop}

/-- A flexible path from a vertex winning once on the source side
can end on the other side only at a vertex with at most four losses there. -/
private theorem path_cap {x y : Fin n} (m : Minimum T D) (hs : s.length < 6)
    (cut : Sep T s X) (ma : ∀ v, v ∈ A ↔ v ∉ s ∧ X v) (nd : A.Nodup)
    (hx : x ∉ s) (xx : X x) (win : (winsIn T s X x).length = 1)
    (hy : y ∉ s) (ny : ¬ X y) (path : Reach (Flex T D) [] x y) :
    (lossesIn T s X y).length ≤ 4 := by
  let P (v) := (List.finRange n).filter fun u => decide (T u v)
  have mem (u v) : u ∈ P v ↔ T u v := by simp [P,List.mem_finRange]
  have size (v) : (P v).length = indeg T v := (indeg_eq_filter T v).symm
  have both : (x :: (winsIn T s X x ++ P x)).Nodup := by
    have fresh : x ∉ winsIn T s X x := fun e => m.1.1.1 x (win_mem.mp e).2.2
    refine List.nodup_cons.mpr ⟨by simp [fresh,mem,m.1.1.1],List.nodup_append.mpr
      ⟨(List.nodup_finRange n).filter _,(List.nodup_finRange n).filter _,?_⟩⟩
    intro i hi j hj eq
    subst j
    exact m.1.2 x i (win_mem.mp hi).2.2 ((mem _ _).mp hj)
  have sub : x :: (winsIn T s X x ++ P x) ⊆ A ++ s := by
    intro i hi
    rw [List.mem_append]
    simp only [List.mem_cons,List.mem_append,mem,win_mem] at hi
    rcases hi with rfl|w|e
    · exact .inl ((ma _).mpr ⟨hx,xx⟩)
    · exact .inl ((ma _).mpr ⟨w.1,w.2.1⟩)
    by_cases si : i ∈ s
    · exact .inr si
    exact .inl ((ma _).mpr ⟨si,Classical.byContradiction fun ni =>
      m.1.2 x i (cut x i hx si xx ni) e⟩)
  have dis : (A ++ lossesIn T s X y).Nodup := by
    refine List.nodup_append.mpr ⟨nd,(List.nodup_finRange n).filter _,?_⟩
    intro i hi j hj eq
    subst j
    exact (loss_mem.mp hj).2.1 ((ma i).mp hi).2
  have incl : A ++ lossesIn T s X y ⊆ P y := by
    intro i hi
    apply (mem _ _).mpr
    rcases List.mem_append.mp hi with a|e
    · obtain ⟨si,xi⟩ := (ma i).mp a
      exact cut i y si hy xi ny
    · exact (loss_mem.mp e).2.2
  have upper := both.length_le_of_subset sub
  have lower := dis.length_le_of_subset incl
  have := reachable_bound m path
  simp only [List.length_cons,List.length_append,size] at upper lower
  omega

/-- Mark each head with an exterior predecessor. One unit of the bound
is also saved at each of the original heads F. -/
private theorem mass (nr : R.Nodup) (inY : ∀ u ∈ R, u ∉ s ∧ ¬ X u)
    (upper : ∀ y ∈ R, (lossesIn T s X y).length ≤ 4)
    (cap : ∀ y ∈ F, (lossesIn T s X y).length ≤ 3)
    (entry : ∀ y ∈ H, ∃ v, v ∉ R ∧ v ∉ s ∧ ¬ X v ∧ T v y)
    (L : List (Fin n)) (sub : L ⊆ R) :
    (L.map (entries T R)).sum + (L.filter fun y => decide (y ∈ H)).length +
      (L.filter fun y => decide (y ∈ F)).length ≤ 4 * L.length := by
  induction L with
  | nil => simp
  | cons y l ih =>
    have prev := ih (fun _ hi => sub (List.mem_cons_of_mem _ hi))
    let B := R.filter fun u => decide (T u y)
    have nd : B.Nodup := nr.filter _
    have incl : B ⊆ lossesIn T s X y := by
      intro u hu
      obtain ⟨ur,e⟩ := List.mem_filter.mp hu
      exact loss_mem.mpr ⟨(inY u ur).1,(inY u ur).2,of_decide_eq_true e⟩
    have low : entries T R y ≤ (lossesIn T s X y).length := nd.length_le_of_subset incl
    have gain (hy : y ∈ H) : entries T R y + 1 ≤ (lossesIn T s X y).length := by
      obtain ⟨v,vr,vs,nv,e⟩ := entry y hy
      have fresh : v ∉ B := fun b => vr (List.mem_filter.mp b).1
      have ext : v :: B ⊆ lossesIn T s X y := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|b
        · exact loss_mem.mpr ⟨vs,nv,e⟩
        · exact incl b
      exact (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset ext
    have hi := upper y (sub (by simp))
    have tighter := cap y
    by_cases h : y ∈ H <;> by_cases f : y ∈ F <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,h,f,decide_true,decide_false,
        Bool.false_eq_true,ite_true,ite_false,List.length_cons,Nat.mul_succ] <;>
      first | omega | (specialize gain h; omega) | (specialize tighter f; omega) |
        (specialize gain h; specialize tighter f; omega)

private theorem marked (L : List (Fin n)) (nd : L.Nodup) (sub : L ⊆ R) :
    L.length ≤ (R.filter fun y => decide (y ∈ L)).length :=
  nd.length_le_of_subset fun _ h => List.mem_filter.mpr ⟨sub h,decide_eq_true h⟩

/-- The mass inequality forces at most seven reachable vertices and
strictly fewer than six distinct exterior entry heads. -/
private theorem bounds (t : Tournament T) (nr : R.Nodup) (nf : F.Nodup)
    (nh : H.Nodup) (len : 6 ≤ F.length) (fr : F ⊆ R) (hr : H ⊆ R)
    (inY : ∀ u ∈ R, u ∉ s ∧ ¬ X u)
    (upper : ∀ y ∈ R, (lossesIn T s X y).length ≤ 4)
    (cap : ∀ y ∈ F, (lossesIn T s X y).length ≤ 3)
    (entry : ∀ y ∈ H, ∃ v, v ∉ R ∧ v ∉ s ∧ ¬ X v ∧ T v y) :
    R.length ≤ 7 ∧ H.length < 6 := by
  have count := internal_count t nr
  have lo := nf.length_le_of_subset fr
  have mf := marked F nf fr
  have mh := marked H nh hr
  have sum := mass nr inY upper cap entry R (fun _ h => h)
  have small : R.length ≤ 7 := by
    apply Nat.le_of_not_lt
    intro large
    have prod := Nat.mul_le_mul_right (R.length - 1) (show 8 ≤ R.length by omega)
    simp only [Nat.mul_sub,Nat.mul_one] at prod
    omega
  refine ⟨small,?_⟩
  have cases : R.length = 6 ∨ R.length = 7 := by omega
  rcases cases with e|e <;> rw [e] at count sum <;> omega

/-- A proper reachable region has at least six entry heads. Otherwise
deleting s and all such heads isolates the surviving source vertices. -/
private theorem no_entry (h : Strong D 11) (hs : s.length < 6)
    (left : ∃ x, x ∉ s ∧ X x) (small : H.length < 6)
    (outside : ∃ i, i ∉ s ∧ ¬ X i ∧ i ∉ R)
    (hit : ∀ i ∈ H, i ∈ R ∧ ¬ X i)
    (back : ∀ i j, i ∉ s → ¬ X i → i ∉ R → j ∉ s → X j → D i j → False)
    (enters : ∀ i j, i ∉ s → ¬ X i → i ∉ R → j ∈ R → D i j → j ∈ H) : False := by
  let r := (List.finRange n).filter fun y => decide (y ∈ s ++ H)
  have mem (y) : y ∈ r ↔ y ∈ s ∨ y ∈ H := by simp [r,List.mem_finRange]
  have nd : r.Nodup := (List.nodup_finRange n).filter _
  have sub : r ⊆ s ++ H := fun y hy => List.mem_append.mpr ((mem _).mp hy)
  have le := nd.length_le_of_subset sub
  rw [List.length_append] at le
  obtain ⟨i,si,ni,ri⟩ := outside
  obtain ⟨x,sx,xx⟩ := left
  have live : i ∉ r := by
    rw [mem]
    exact fun e => ri (hit i (e.resolve_left si)).1
  have source : x ∉ r := by
    rw [mem]
    exact fun e => (hit x (e.resolve_left sx)).2 xx
  obtain ⟨u,v,hu,hv,out,inside,e⟩ := (strong_iff_cuts.mp h).2 r nd (by omega)
    (fun y => ¬ X y ∧ y ∉ R) i x live source ⟨ni,ri⟩ (fun f => f.1 xx)
  simp only [mem,not_or] at hu hv
  have nv : ¬ X v := fun xv => back u v hu.1 out.1 out.2 hv.1 xv e
  have rv : v ∈ R := Classical.byContradiction fun f => inside ⟨nv,f⟩
  exact hv.2 (enters u v hu.1 out.1 out.2 rv e)

/-- At six, if every source vertex has a single internal win, the flexible
heads cannot all have at most three internal losses on the opposite side. -/
theorem six_escape (hn : 16 ≤ n) (h : Strong D 11) (m : Minimum T D)
    (hs : s.length < 6) (cut : Sep T s X) (left : ∃ x, x ∉ s ∧ X x)
    (tri : ∀ x, x ∉ s → X x → (winsIn T s X x).length = 1)
    (nf : F.Nodup) (len : 6 ≤ F.length)
    (mem : ∀ y, y ∈ F ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ D y x)
    (cap : ∀ y ∈ F, (lossesIn T s X y).length ≤ 3) : False := by
  let A := (List.finRange n).filter fun x => decide (x ∉ s ∧ X x)
  have ma (x) : x ∈ A ↔ x ∉ s ∧ X x := by simp [A,List.mem_finRange]
  have na : A.Nodup := (List.nodup_finRange n).filter _
  have la : A.length ≤ 3 := by
    apply few_wins m.1 na
    intro x hx a ha b hb xa xb
    apply Classical.byContradiction
    intro ne
    obtain ⟨sx,xx⟩ := (ma x).mp hx
    have nd : [a,b].Nodup := by simp [ne]
    have sub : [a,b] ⊆ winsIn T s X x := by
      intro v hv
      simp at hv
      rcases hv with rfl|rfl
      · exact win_mem.mpr ⟨((ma _).mp ha).1,((ma _).mp ha).2,xa⟩
      · exact win_mem.mpr ⟨((ma _).mp hb).1,((ma _).mp hb).2,xb⟩
    have le := nd.length_le_of_subset sub
    simp [tri x sx xx] at le
  let R := (List.finRange n).filter fun y => decide
    (y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ Reach (Flex T D) [] x y)
  have mr (y) : y ∈ R ↔ y ∉ s ∧ ¬ X y ∧ ∃ x, x ∉ s ∧ X x ∧ Reach (Flex T D) [] x y := by
    simp [R,List.mem_finRange]
  have nr : R.Nodup := (List.nodup_finRange n).filter _
  have inY (y) (hy : y ∈ R) : y ∉ s ∧ ¬ X y :=
    ⟨((mr y).mp hy).1,((mr y).mp hy).2.1⟩
  have fr : F ⊆ R := by
    intro y fy
    obtain ⟨sy,ny,x,sx,xx,e⟩ := (mem y).mp fy
    exact (mr y).mpr ⟨sy,ny,x,sx,xx,.step (.refl (by simp)) ⟨cut x y sx sy xx ny,e⟩ (by simp)⟩
  have upper (y) (hy : y ∈ R) : (lossesIn T s X y).length ≤ 4 := by
    obtain ⟨sy,ny,x,sx,xx,path⟩ := (mr y).mp hy
    exact path_cap m hs cut ma na sx xx (tri x sx xx) sy ny path
  let H := R.filter fun y => decide (∃ v, v ∉ R ∧ v ∉ s ∧ ¬ X v ∧ T v y)
  have mh (y) : y ∈ H ↔ y ∈ R ∧ ∃ v, v ∉ R ∧ v ∉ s ∧ ¬ X v ∧ T v y := by simp [H]
  have nh : H.Nodup := nr.filter _
  have hr : H ⊆ R := fun y h => ((mh y).mp h).1
  obtain ⟨lr,lh⟩ := bounds m.1 nr nf nh len fr hr inY upper cap (fun y hy => ((mh y).mp hy).2)
  have outside : ∃ i, i ∉ s ∧ ¬ X i ∧ i ∉ R := by
    apply Classical.byContradiction
    intro bad
    have sub : List.finRange n ⊆ s ++ A ++ R := by
      intro i _
      simp only [List.mem_append]
      by_cases si : i ∈ s
      · exact .inl (.inl si)
      by_cases xi : X i
      · exact .inl (.inr ((ma i).mpr ⟨si,xi⟩))
      exact .inr (Classical.byContradiction fun ri => bad ⟨i,si,xi,ri⟩)
    have le := (List.nodup_finRange n).length_le_of_subset sub
    simp only [List.length_append,List.length_finRange] at le
    omega
  apply no_entry h hs left lh outside (fun i hi => ⟨hr hi,(inY i (hr hi)).2⟩)
  · exact fun i j si ni ri sj xj e => ri (fr ((mem i).mpr ⟨si,ni,j,sj,xj,e⟩))
  · intro i j si ni ri rj e
    have ne : i ≠ j := fun eq => ri (eq.symm ▸ rj)
    have ij : T i j := by
      apply (m.1.1.2 i j ne).resolve_right
      intro ji
      obtain ⟨_,_,x,sx,xx,p⟩ := (mr j).mp rj
      exact ri ((mr i).mpr ⟨si,ni,x,sx,xx,.step p ⟨ji,e⟩ (by simp)⟩)
    exact (mh j).mpr ⟨rj,i,ri,si,ni,ij⟩

end Spanning
