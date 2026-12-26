module

public import ChanPak.QueryOrder

@[expose] public section


/-! The decision procedure checks bounds and equality, then searches the
adjacency bitmap for the unique edge with the given rank. -/
open Computability
namespace ChanPak.Counting.Rank
open Node
noncomputable section

def touches (k r s : ℕ) : Bool :=
  decide (s = r / (k*k) % k) || decide (s = k + r/k%k) || decide (s = 2*k + r%k)

theorem touches_iff {k : ℕ} (e : Triple k) (s : Slots k) :
    touches k (idx e) (loc s) = true ↔ incident e s := by
  obtain ⟨_,h1,h2,h3⟩ := idx_spec e
  rcases e with ⟨x,y,z⟩
  simp only [touches,Bool.or_eq_true,decide_eq_true_eq,h1,h2,h3]
  rcases s with (i|i|i) <;> simp only [loc,incident,Fin.ext_iff] <;> omega

def cross (H : ThreeDMHypergraph) (t i j : ℕ) : Bool :=
  (List.range (cube H.k)).any fun r =>
    bit H r && decide (j = 3*H.k*t + prefixCount H r) && touches H.k r (i/t)

theorem cross_iff (H : ThreeDMHypergraph) (t i j : ℕ) :
    cross H t i j = true ↔ ∃ a : ↥H.edges, j = 3*H.k*t + before H (idx a.val) ∧
      touches H.k (idx a.val) (i/t) = true := by
  simp only [cross, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r,hr,⟨hbit,hj⟩,ht⟩
    rw [prefixCount,before_count _ _ hr.le] at hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ((bit_spec H r hr).mp hbit)
    exact ⟨⟨e,he⟩,hj,ht⟩
  · rintro ⟨a,hj,ht⟩
    have hr := (idx_spec a.val).1
    exact ⟨idx a.val,hr,⟨(bit_spec H _ hr).mpr (slot_mem a), by
      rwa [prefixCount,before_count _ _ hr.le]⟩,ht⟩

def test (H : ThreeDMHypergraph) (t i j : ℕ) : Bool :=
  decide (i < 3*H.k*t+H.edges.card) && decide (j < 3*H.k*t+H.edges.card) &&
    (decide (i=j) || (decide (i < 3*H.k*t) && cross H t i j))

theorem on_labels {H : ThreeDMHypergraph} {t : ℕ} (x y : Query H t) :
    test H t (num x) (num y) = true ↔ x ≤ y := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    num_lt x,num_lt y,true_and,num_inj.eq_iff,cross_iff]
  change _ ↔ rel _ _ x y
  cases x with
  | edge a =>
    have h : ¬num (edge a : Query H t) < 3*H.k*t := Nat.not_lt.mpr (Nat.le_add_right _ _)
    cases y <;> simp [h,rel]
  | vertex v =>

    cases y with
    | vertex w =>
      have hl := code_lt w
      have ne (a : ↥H.edges) : code w ≠ 3*H.k*t + before H (idx a.val) := by omega
      simp [num,ne,rel]
    | edge a =>
      simp only [code_lt v,true_and,reduceCtorEq,false_or,rel,num,code_div,touches_iff,copies]
      constructor
      · rintro ⟨b,he,hb⟩
        have hab : a = b := Subtype.ext (inj (eq_before (slot_mem a) (slot_mem b)
          (Nat.add_left_cancel he)))
        exact hab.symm ▸ hb
      · exact fun ha => ⟨a,rfl,ha⟩

theorem test_eq (H : ThreeDMHypergraph) (t i j : ℕ) :
    test H t i j = (queryPresentation H t).rel i j := by
  classical
  unfold Presentation.rel queryPresentation
  dsimp only
  split
  next hi =>
    split
    next hj =>
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      have he (a : Fin (3*H.k*t+H.edges.card)) : num ((indexEquiv H t).symm a) = a.val :=
        congrArg Fin.val ((indexEquiv H t).apply_symm_apply a)
      simpa only [he] using on_labels ((indexEquiv H t).symm ⟨i,hi⟩)
        ((indexEquiv H t).symm ⟨j,hj⟩)
    next hj => simp [test,hj]
  next hi => simp [test,hi]

end
end ChanPak.Counting.Rank
