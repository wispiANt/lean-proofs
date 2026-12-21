module

public import TreeSwitchZero.Enumeration

@[expose] public section


/-! Sort siblings and choose a centroid by minimizing the sum of distances.
The numeric tie breaker only affects duplication, never coverage. -/
namespace TreeSwitchZero.Enumeration
open Finset SimpleGraph Shape

def weight : Shape → ℕ
  | tip => 0
  | fork a b => weight a + order a + weight b

def tag : Shape → ℕ
  | tip => 0
  | fork a b => 4 ^ (order a + order b - 1) + tag a * 2 ^ (2 * order b - 1) + tag b

def key (a : Shape) : ℕ ×ₗ ℕ := toLex (order a, tag a)

def first : Shape → ℕ ×ₗ ℕ
  | tip => toLex (0,0)
  | fork a _ => key a

def Sorted : Shape → Prop
  | tip => True
  | fork a b => Sorted a ∧ Sorted b ∧ first b ≤ key a

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {a b c : Shape} {u r : V} {A B : Finset V}

theorem Realizes.swap (p : Realizes G (Shape.fork a (Shape.fork b c)) r A) :
    Realizes G (Shape.fork b (Shape.fork a c)) r A := by
  cases p with
  | @fork _ _ u _ U _ pa p d e =>
    cases p with
    | @fork _ _ v _ W R pb pc d' e' =>
      obtain ⟨du,dv⟩ := disjoint_union_right.mp d
      rw [union_left_comm]
      refine .fork pb (.fork pa pc dv (fun i hi j hj => e i hi j (mem_union_right _ hj)))
        (disjoint_union_right.mpr ⟨du.symm,d'⟩) ?_
      intro i hi j hj
      rcases mem_union.mp hj with hj|hj
      · have ne : i ≠ r := fun h => disjoint_left.mp d' hi (h.symm ▸ pc.root)
        have ne' : j ≠ r := fun h => disjoint_left.mp dv hj (h.symm ▸ pc.root)
        rw [adj_comm, e j hj i (mem_union_left _ hi)]
        simp [ne,ne']
      · exact e' i hi j hj

theorem Realizes.flip (p : Realizes G (Shape.fork a b) r A) :
    ∃ v, Realizes G (Shape.fork b a) v A := by
  cases p with
  | fork pa pb d e =>
    rw [union_comm]
    exact ⟨_,.fork pb pa d.symm (by
      intro i hi j hj
      rw [adj_comm, e j hj i hi, and_comm])⟩

private theorem insert_sorted (p : Realizes G (fork a b) r A)
    (sa : Sorted a) (sb : Sorted b) :
    ∃ t, Realizes G t r A ∧ Sorted t ∧ weight t = weight (fork a b) ∧
      first t = max (key a) (first b) := by
  induction b generalizing A with
  | tip =>
    have h : first tip ≤ key a := Prod.Lex.toLex_le_toLex.mpr (Or.inl (positive a))
    exact ⟨_,p,⟨sa,sb,h⟩,rfl,(max_eq_left h).symm⟩
  | fork b c _ ih =>
    by_cases h : first (fork b c) ≤ key a
    · exact ⟨_,p,⟨sa,sb,h⟩,rfl,(max_eq_left h).symm⟩
    have le : key a ≤ key b := le_of_not_ge h
    obtain ⟨hb,hc,hd⟩ := sb
    cases p.swap with
    | fork pb pac d e =>
      obtain ⟨t,pt,st,wt,ft⟩ := ih pac hc
      refine ⟨fork b t,.fork pb pt d e,⟨hb,st,?_⟩,?_,(max_eq_right le).symm⟩
      · rw [ft]
        exact max_le le hd
      · simp only [weight, wt]
        omega

theorem Realizes.sort (p : Realizes G a r A) :
    ∃ t, Realizes G t r A ∧ Sorted t ∧ weight t = weight a := by
  induction p with
  | tip => exact ⟨Shape.tip,.tip _,trivial,rfl⟩
  | fork pa pb d e ia ib =>
    obtain ⟨x,px,sx,wx⟩ := ia
    obtain ⟨y,py,sy,wy⟩ := ib
    obtain ⟨t,pt,st,wt,_⟩ := insert_sorted (.fork px py d e) sx sy
    exact ⟨t,pt,st,by rw [wt,weight,weight,wx,wy,← px.card,pa.card]⟩

theorem centroid [Fintype V] (ht : G.IsTree) :
    ∃ t r, Realizes G t r univ ∧ Sorted t ∧ 2 * (ofLex (first t)).1 ≤ order t := by
  classical
  let P (d : ℕ) := ∃ t r, Realizes G t r univ ∧ weight t = d
  obtain ⟨v⟩ := ht.connected.nonempty
  obtain ⟨a,pa⟩ := encode ht v
  have ex : ∃ d, P d := ⟨_,a,v,pa,rfl⟩
  obtain ⟨b,r,pb,hb⟩ := Nat.find_spec ex
  obtain ⟨t,pt,st,wt⟩ := pb.sort
  refine ⟨t,r,pt,st,?_⟩
  cases t with
  | tip => exact Nat.zero_le _
  | fork x y =>
    obtain ⟨w,p⟩ := pt.flip
    have le : Nat.find ex ≤ weight (fork y x) := Nat.find_min' ex ⟨_,w,p,rfl⟩
    change 2 * order x ≤ order x + order y
    rw [weight] at wt le
    omega

end TreeSwitchZero.Enumeration
