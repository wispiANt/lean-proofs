module

public import Spanning.UniformCharge

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n} {R Z G : List (Fin n)}

/-- The closure cannot attain the extremal regular order because a source
vertex has degree strictly below the cap. -/
theorem upper_order (t : Tournament T) (nr : R.Nodup) (cap : ∀ i ∈ R, indeg T i ≤ k+2)
    (low : ∃ i ∈ R, indeg T i < k+2) : R.length ≤ 2*k+4 := by
  have sub (i) : entries T R i ≤ indeg T i := by
    rw [indeg_eq_filter]
    exact entries_le T nr (X := List.finRange n) (fun j _ => List.mem_finRange j) i
  obtain ⟨le,reg⟩ := score_limit t nr (g := k+2) (fun i hi => Nat.le_trans (sub i) (cap i hi))
  obtain ⟨i,hi,small⟩ := low
  have := sub i
  by_cases eq : R.length = 2*(k+2)+1
  · have := reg eq i hi
    omega
  omega

theorem upper_charge (hk : 13 ≤ k) (hn : 4*k ≤ n+8)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (t : Tournament T)
    (nr : R.Nodup) (nz : Z.Nodup) (zr : Z ⊆ R)
    (closed : ∀ i ∈ R, ∀ j, Flex T D i j → j ∈ R)
    (cap : ∀ i ∈ R, indeg T i ≤ k+2) (size : R.length ≤ 2*k+4) :
    let p := (Z.filter fun i => decide (indeg T i ≠ k+2)).length
    (Z.map (entries T R)).sum + 2*k*Z.length + p ≤ (k+2+R.length)*Z.length ∧
    (Z.map (entries T R)).sum + Z.length + p ≤ (k+2)*Z.length + (R.length-(2*k-1)) ∧
    (Z.map (entries T R)).sum + p ≤ (k+2)*Z.length := by
  let P := fun x => decide (∃ y, y ∉ R ∧ D y x)
  let Q := fun x => decide (indeg T x ≠ k+2)
  have charge (L : List (Fin n)) (sub : L ⊆ R) :
      (L.map (entries T R)).sum + 2*k*L.length + (L.filter Q).length ≤ (k+2+R.length)*L.length ∧
      (L.map (entries T R)).sum + (L.filter P).length + (L.filter Q).length ≤ (k+2)*L.length := by
    induction L with
    | nil => simp
    | cons a l ih =>
      have ar := sub (List.mem_cons_self ..)
      obtain ⟨one,two⟩ := retained_row (by omega) d h t nr nz zr closed a ar
      have le := cap a ar
      have score : entries T R a ≤ indeg T a := by
        rw [indeg_eq_filter]
        exact entries_le T nr (X := List.finRange n) (fun j _ => List.mem_finRange j) a
      have recs := ih (fun _ e => sub (List.mem_cons.mpr (.inr e)))
      have low : Q a = true → indeg T a < k+2 := by simp [Q]; omega
      by_cases hit : P a = true
      · have := two (of_decide_eq_true hit)
        by_cases q : Q a = true <;> simp [hit,q,Nat.mul_succ] at low ⊢ <;> omega
      by_cases q : Q a = true <;> simp [hit,q,Nat.mul_succ] at low ⊢ <;> omega
  obtain ⟨first,second⟩ := charge Z zr
  refine ⟨first,?_,?_⟩
  · change _ + _ + (Z.filter Q).length ≤ _
    by_cases large : (2*k-1) ≤ R.length
    · have outside : ∃ y, y ∉ R := by
        apply Classical.byContradiction
        intro no
        have sub : List.finRange n ⊆ R :=
          fun y _ => Classical.byContradiction fun yr => no ⟨y,yr⟩
        have := (List.nodup_finRange n).length_le_of_subset sub
        rw [List.length_finRange] at this
        omega
      have heads : (2*k-1) ≤ (R.filter P).length := boundary_heads h nr large outside
      have sub : Z.filter (fun x => !P x) ⊆ R.filter (fun x => !P x) := by
        intro x hx
        obtain ⟨xc,p⟩ := List.mem_filter.mp hx
        exact List.mem_filter.mpr ⟨zr xc,p⟩
      have nd : (Z.filter (fun x => !P x)).Nodup := nz.filter _
      have bound := nd.length_le_of_subset sub
      have splitZ := (List.filter_append_perm P Z).length_eq
      have splitR := (List.filter_append_perm P R).length_eq
      rw [List.length_append] at splitZ splitR
      omega
    have := Nat.mul_le_mul_right Z.length (show R.length+1 ≤ 2*k by omega)
    rw [Nat.add_mul,Nat.one_mul] at this
    rw [Nat.add_mul (k+2)] at first
    omega
  change _ + (Z.filter Q).length ≤ _
  omega

end Spanning
