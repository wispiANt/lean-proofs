module

public import EH26.SpeedTable

/-!
For a four-set in horizontal order the four triple signs have at most
one change in lexicographic order. When the third or fourth sign is
chosen, all earlier signs in that four-set are already available.
-/

@[expose] public section
namespace EH26.Speed
open EH25.Opt

abbrev Slice := Nat → Nat → Bool
abbrev Signs := Nat → Slice

/-- On bits a,b,c,d these implications are the single-change test. -/
def Packet (r : Nat) (f : Signs) : Prop :=
  ∀ w x y z, w < x → x < y → y < z → z ≤ r →
    (f w x y = f w x z ∨ f w y z = f w x z) ∧
    (f w x y = f w y z ∨ f x y z = f w y z)

def check (p : Signs) (x : Nat) (q : Slice) (y z : Nat) (b : Bool) : Bool :=
  if x < y ∧ y < z then
    ((List.range y).all fun v => decide (v ≤ x) || q v y == q v z || b == q v z) &&
    ((List.range x).all fun w => p w x y == p w y z || b == p w y z)
  else true

def rows (r : Nat) (p : Signs) (x : Nat) (q : Slice) (y : Nat) :=
  tables false (fun z => (Code.flags x y z).filter (check p x q y z)) (List.range (r+1))

def slices (r : Nat) (p : Signs) (x : Nat) :=
  guided (fun _ => false) (rows r p x) (fun _ _ => false) (List.range (r+1))

def signs (r : Nat) :=
  guided (fun _ _ => false) (slices r) (fun _ _ _ => false) (List.range (r+1))

theorem signs_sublist (r : Nat) : (signs r).Sublist (Code.signs r) := by
  apply guided_sublist
  intro p x
  apply guided_sublist
  intro q y
  unfold rows
  induction List.range (r+1) with
  | nil => exact List.Sublist.refl _
  | cons i is ih =>
    rw [tables,tables]
    exact flat_sublist List.filter_sublist (fun x => ih.map _)

private theorem choices (r : Nat) (f : Signs) :
    f ∈ signs r ↔
      f ∈ Code.signs r ∧
      ∀ x < r+1, ∀ y < r+1, ∀ z < r+1,
        check (earlier (fun _ _ _ => false) f (List.range (r+1)) x) x
          (earlier (fun _ _ => false) (f x) (List.range (r+1)) y) y z (f x y z) = true := by
  simp only [signs,slices,rows,Code.signs,guided_mem _ _ _ _ _ List.pairwise_lt_range,
    tables_iff _ _ _ List.nodup_range,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨⟨fun x hx => ⟨fun y hy =>
      ⟨fun z hz => ((((s x hx).1 y hy).1 z hz).1), ((s x hx).1 y hy).2⟩,
        (s x hx).2⟩,h⟩,fun x hx y hy z hz => (((s x hx).1 y hy).1 z hz).2⟩
  · rintro ⟨⟨s,h⟩,c⟩
    exact ⟨fun x hx => ⟨fun y hy =>
      ⟨fun z hz => ⟨(((s x hx).1 y hy).1 z hz),c x hx y hy z hz⟩, ((s x hx).1 y hy).2⟩,
        (s x hx).2⟩,h⟩

theorem signs_iff (r : Nat) (f : Signs) :
    f ∈ signs r ↔ f ∈ Code.signs r ∧ Packet r f := by
  rw [choices]
  apply and_congr_right
  intro _
  constructor
  · intro c w x y z wx xy yz zr
    have a := c w (by omega) y (by omega) z (by omega)
    have b := c x (by omega) y (by omega) z (by omega)
    simp only [check,if_pos (show w < y ∧ y < z by omega),if_pos (And.intro xy yz),
      Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
      decide_eq_true_eq,beq_iff_eq] at a b
    have u := a.1 x xy
    have v := b.2 w wx
    rw [before (by omega) xy] at u
    rw [before (by omega) wx] at v
    grind
  · intro h x hx y hy z hz
    unfold check
    split
    · next o =>
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,
        Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
      constructor
      · intro v hv
        rw [before hy hv]
        by_cases e : v ≤ x
        · exact Or.inl (Or.inl e)
        have := (h x v y z (by omega) hv o.2 (by omega)).1
        grind
      · intro w hw
        rw [before hx hw]
        exact (h w x y z hw o.1 o.2 (by omega)).2
    · rfl

def codes (k B : Nat) : List Code :=
  (List.range B).flatMap fun r =>
    (tables 0 (fun _ => Code.stages k) (List.range r)).flatMap fun c =>
      (signs r).map fun f => ⟨r,c,f⟩

theorem codes_sublist (k B : Nat) : (codes k B).Sublist (Code.codes k B) :=
  flat_sublist (List.Sublist.refl _) fun r =>
    flat_sublist (List.Sublist.refl _) fun _ => (signs_sublist r).map _

theorem codes_iff (k B : Nat) (a : Code) :
    a ∈ codes k B ↔ a ∈ Code.codes k B ∧ Packet a.last a.sign := by
  cases a with
  | mk r c f =>
    simp only [codes,Code.codes,List.mem_flatMap,List.mem_map,Code.mk.injEq,signs_iff]
    grind

end EH26.Speed
