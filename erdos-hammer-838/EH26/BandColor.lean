module

public import EH26.BandMass

/-! Use greedy coloring instead of independent sampling. Bound the
incoming mass from the chosen color at each new point. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Geo Geo.Thin Splice

variable {xs ys : List Point} {v : Point} {D w : Nat}

def before (ys : List Point) (v : Point) := ys.filter fun u => decide (u.x < v.x)

def colors (D w : Nat) := 4*(D+1)*2^w

theorem colors_pos (D w : Nat) : 0 < colors D w :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.pow_pos (by decide))

theorem paint (h : Valid xs) (bd : (cost xs).log2 ≤ D) (hw : w ≤ D)
    (ys : List Point) (sy : ys.reverse.Sublist xs) :
    ∃ c : Point → Nat, (∀ v ∈ ys.reverse, c v < colors D w) ∧
      ∀ v ∈ ys.reverse, sum (before (fiber ys.reverse c (c v)) v)
        (fun u => 2^(D-gap xs u v)) ≤ 2^(D-w) := by
  classical
  induction ys with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons v ys ih =>
    rw [List.reverse_cons] at sy ⊢
    have s : ys.reverse.Sublist xs := (List.sublist_append_left ..).trans sy
    have mv : v ∈ xs := sy.subset (by simp)
    have lt : ∀ u ∈ ys.reverse, u.x < v.x := by
      have o := (List.pairwise_append.mp (h.sub sy).order).2.2
      exact fun u hu => o u hu v (by simp)
    have neq (u) (hu : u ∈ ys.reverse) : u ≠ v :=
      fun e => Rat.ne_of_lt (lt u hu) (congrArg Point.x e)
    obtain ⟨c,small,good⟩ := ih s
    have t := mass h s mv lt D bd
    have e : colors D w * 2^(D-w) = 4*(D+1)*2^D := by
      rw [colors,Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hw]
    obtain ⟨i,hi,b⟩ := choose _ _ _ _ (2^(D-w)) (colors_pos D w) small (e.symm ▸ t)
    let c' := fun u => if u = v then i else c u
    have same (u) (hu : u ∈ ys.reverse) : c' u = c u := if_neg (neq u hu)
    have cv : c' v = i := if_pos rfl
    refine ⟨c',?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · rw [same _ hu]; exact small _ hu
      · rw [List.mem_singleton.mp hu,cv]; exact hi
    intro u hu
    have no : ¬v.x < u.x := by
      rcases List.mem_append.mp hu with hu|hu
      · have := lt u hu; grind
      · rw [List.mem_singleton.mp hu]; grind
    have eq : before (fiber (ys.reverse ++ [v]) c' (c' u)) u =
        before (fiber ys.reverse c (c' u)) u := by
      have same' : fiber ys.reverse c' (c' u) = fiber ys.reverse c (c' u) := by
        apply List.filter_congr
        intro y hy
        rw [same y hy]
      unfold fiber at same'
      unfold before fiber
      rw [List.filter_append,same',List.filter_append]
      simp [List.filter_cons,no]
    rw [eq]
    rcases List.mem_append.mp hu with hu|hu
    · rw [same u hu]; exact good u hu
    · rw [List.mem_singleton.mp hu,cv]
      exact Nat.le_trans (sum_filter _) b

theorem thin (h : Valid xs) (bd : (cost xs).log2 ≤ D) (hw : w ≤ D) (p : 0 < xs.length) :
    ∃ ys, ys.Sublist xs ∧ xs.length ≤ colors D w * ys.length ∧
      ∀ v ∈ ys, sum (before ys v) (fun u => 2^(D-gap xs u v)) ≤ 2^(D-w) := by
  obtain ⟨c,small,good⟩ := paint h bd hw xs.reverse (by simp)
  rw [List.reverse_reverse] at small good
  obtain ⟨i,_,m⟩ := frequent xs c (List.range (colors D w))
    (fun u hu => List.mem_range.mpr (small u hu)) p
  rw [List.length_range] at m
  refine ⟨fiber xs c i,List.filter_sublist,m,?_⟩
  intro v hv
  obtain ⟨mv,eq⟩ := List.mem_filter.mp hv
  rw [← eq_of_beq eq]
  exact good v mv

theorem apart (h : sum (before ys v) (fun u => 2^(D-gap xs u v)) ≤ 2^(D-w))
    (hw : w ≤ D) {u : Point} (hu : u ∈ ys) (lt : u.x < v.x) : w ≤ gap xs u v := by
  have mem : u ∈ before ys v := List.mem_filter.mpr ⟨hu,decide_eq_true lt⟩
  have t := log_mono (Nat.le_trans (single mem _) h)
  rw [Nat.log2_two_pow,Nat.log2_two_pow] at t
  omega

theorem sparse (h : sum (before ys v) (fun u => 2^(D-gap xs u v)) ≤ 2^(D-w))
    (j : Nat) : (earlier ys (gap xs) v j).length ≤ 2^j := by
  classical
  let zs := earlier ys (gap xs) v j
  let f := fun u => 2^(D-gap xs u v)
  have e : zs = (before ys v).filter (fun u => decide (gap xs u v < j)) := by
    simp [zs,earlier,before,List.filter_filter,Bool.and_comm]
  have low : sum zs (fun _ => 2^(D-j)) ≤ sum zs f := by
    apply sum_le
    intro u hu
    rw [e] at hu
    have := of_decide_eq_true (List.mem_filter.mp hu).2
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [const] at low
  have up : sum zs f ≤ 2^(D-w) := by rw [e]; exact Nat.le_trans (sum_filter _) h
  have t := Nat.le_trans low up
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(D-j) from Nat.pow_pos (by decide))
  rw [← Nat.pow_add]
  exact Nat.le_trans t (Nat.pow_le_pow_right (by decide) (by omega))

end EH26.Band
