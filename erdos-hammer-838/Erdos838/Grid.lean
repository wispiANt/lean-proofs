module

public import Erdos838.Entropy

@[expose] public section
namespace Erdos838.Core

/-- Coordinates excluding the slack coordinate. The omitted count is
J minus the sum of the coordinates. -/
def lattice : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, J => (List.range (J+1)).flatMap fun k => (lattice n (J-k)).map (k :: ·)

theorem lattice_iff (n J : Nat) (xs : List Nat) :
    xs ∈ lattice n J ↔ xs.length = n ∧ xs.sum ≤ J := by
  induction n generalizing xs J with
  | zero => cases xs <;> simp [lattice]
  | succ n ih =>
    cases xs with
    | nil => simp [lattice]
    | cons x xs =>
      simp [lattice, List.mem_flatMap, List.mem_range, ih]
      omega

def truncateCounts (J : Nat) (xs : List Rat) :=
  xs.map fun (x : Rat) => (x*J).floor.toNat

theorem one_floor (x : Rat) (J : Nat) (hx : 0 ≤ x) :
    ((x*J).floor.toNat : Rat) ≤ x*J ∧ x*J < ((x*J).floor.toNat : Rat) + 1 := by
  have a := Rat.mul_nonneg hx (Rat.natCast_nonneg (a:=J))
  have h : (0:Int) ≤ (x*J).floor := (Rat.le_floor_iff).mpr (by simpa using a)
  have b := Rat.floor_le (x*J)
  have c := Rat.lt_floor_add_one (x*J)
  rw [Rat.intCast_add, Rat.intCast_one, ← Int.toNat_of_nonneg h, Rat.intCast_natCast] at c
  rw [← Int.toNat_of_nonneg h, Rat.intCast_natCast] at b
  exact ⟨b,c⟩

theorem truncate_bounds (xs : List Rat) (J : Nat) (hx : ∀ x ∈ xs, 0 ≤ x) :
    ((truncateCounts J xs).sum : Rat) ≤ xs.sum * J ∧
    xs.sum * J ≤ ((truncateCounts J xs).sum : Rat) + (xs.length : Rat) := by
  induction xs with
  | nil => simp [truncateCounts]; grind
  | cons x xs ih =>
    obtain ⟨a,b⟩ := one_floor x J (hx x (by simp))
    obtain ⟨c,d⟩ := ih (fun y hy => hx y (by simp [hy]))
    unfold truncateCounts at *
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add,
      Rat.natCast_ofNat]
    grind


variable {ι : Type}

def down (J : Nat) (x : Rat) := ((x*J).floor.toNat : Rat) / J

theorem down_bounds (J : Nat) (hj : 0 < J) (x : Rat) (hx : 0 ≤ x) :
    0 ≤ down J x ∧ down J x ≤ x ∧ x ≤ down J x + 1/J := by
  have hp := Rat.natCast_pos.mpr hj
  have hj' := Rat.ne_of_gt hp
  obtain ⟨a,b⟩ := one_floor x J hx
  unfold down
  have c : 0 ≤ ((x*J).floor.toNat : Rat) := Rat.natCast_nonneg
  have d := Rat.div_mul_cancel (a := ((x*J).floor.toNat : Rat)) hj'
  have e := Rat.div_mul_cancel (a := 1) hj'
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [d, Rat.zero_mul]
    exact c
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hp
    rwa [d]
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [Rat.add_mul, d, e]
    exact Rat.le_of_lt b

theorem total_map (is : List ι) (x : ι → Rat) : (is.map x).sum = total is x := by
  induction is <;> simp_all [total]

theorem round_mem (is : List ι) (x : ι → Rat) (J : Nat)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1) :
    truncateCounts J (is.map x) ∈ lattice is.length J := by
  rw [lattice_iff]
  refine ⟨by simp [truncateCounts], Rat.natCast_le_natCast.mp ?_⟩
  have a := (truncate_bounds (is.map x) J (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact hx i hi)).1
  rw [total_map] at a
  have b := Rat.mul_le_mul_of_nonneg_right ht (Rat.natCast_nonneg (a:=J))
  grind

theorem round_total (is : List ι) (x : ι → Rat) (J : Nat)
    (hj : 0 < J) (hx : ∀ i ∈ is, 0 ≤ x i) :
    total is (down J ∘ x) ≤ total is x ∧
    total is x ≤ total is (down J ∘ x) + (is.length : Rat)*(1/J) := by
  refine ⟨total_le _ _ _ (fun i hi => (down_bounds J hj _ (hx i hi)).2.1), ?_⟩
  have e := total_le is x (fun i => (down J ∘ x) i + 1/J)
    (fun i hi => (down_bounds J hj _ (hx i hi)).2.2)
  rw [total_add, total_const] at e
  exact e


def normalize (J : Nat) (ks : List Nat) := ks.map fun (k : Nat) => (k : Rat) / J

theorem normalize_round (is : List ι) (x : ι → Rat) (J : Nat) :
    normalize J (truncateCounts J (is.map x)) = is.map (down J ∘ x) := by
  simp [normalize, truncateCounts, List.map_map, Function.comp_def, down]

def padded (is : List ι) := none :: is.map some

def pad (is : List ι) (x : ι → Rat) : Option ι → Rat
  | none => 1 - total is x
  | some i => x i

private theorem total_comp (is : List ι) {β : Type} (f : ι → β) (g : β → Rat) :
    total (is.map f) g = total is (g ∘ f) := by
  induction is <;> simp_all [total]

theorem pad_total (is : List ι) (x : ι → Rat) :
    total (padded is) (pad is x) = 1 := by
  unfold padded
  rw [total, total_comp]
  change 1 - total is x + total is x = 1
  grind

theorem round_tv (is : List ι) (x : ι → Rat) (J : Nat)
    (hj : 0 < J) (hx : ∀ i ∈ is, 0 ≤ x i) :
    TV (padded is) (pad is x) (pad is (down J ∘ x)) ≤ (is.length : Rat)*(1/J) := by
  obtain ⟨ha,hb⟩ := round_total is x J hj hx
  have z : total is (fun i => pos (down J (x i) - x i)) ≤ 0 := by
    have a := total_le is (fun i => pos (down J (x i) - x i)) (fun _ => 0) (by
      intro i hi
      have h := (down_bounds J hj _ (hx i hi)).2.1
      change pos (down J (x i) - x i) ≤ (0:Rat)
      unfold pos
      split <;> grind)
    rwa [total_const, Rat.mul_zero] at a
  unfold TV padded
  rw [total, total_comp]
  change pos ((1-total is (down J ∘ x)) - (1-total is x)) +
    total is (fun i => pos (down J (x i) - x i)) ≤ _
  rw [show pos ((1-total is (down J ∘ x)) - (1-total is x)) =
    (1-total is (down J ∘ x)) - (1-total is x) from if_pos (by grind)]
  grind

theorem tv_balance (is : List ι) (x y : ι → Rat) :
    TV is x y - TV is y x = total is y - total is x := by
  induction is with
  | nil => unfold TV; simp only [total]
  | cons i is ih =>
    unfold TV at *
    simp only [total]
    unfold pos at *
    split <;> split <;> grind


variable {β : Type} [DecidableEq β]

def merge (is : List ι) (g : ι → β) (x : ι → Rat) (b : β) :=
  total is fun i => if g i = b then x i else 0

omit [DecidableEq β] in
private theorem exchange (is : List ι) (bs : List β) (f : ι → β → Rat) :
    total bs (fun b => total is (fun i => f i b)) =
      total is (fun i => total bs (f i)) := by
  induction is with
  | nil => simp [total, total_const]
  | cons i is ih =>
    simp only [total, total_add, ih]

private theorem unit_total (bs : List β) (b : β) (v : Rat)
    (hu : bs.Nodup) (hb : b ∈ bs) :
    total bs (fun c => if b = c then v else 0) = v := by
  induction bs with
  | nil => simp at hb
  | cons c bs ih =>
    obtain ⟨hc,hu'⟩ := List.nodup_cons.mp hu
    rw [total]
    by_cases h : b = c
    · rw [if_pos h]
      have hz : total bs (fun z => if b = z then v else 0) = 0 := by
        clear ih hb hu hu'
        induction bs with
        | nil => rfl
        | cons z bs ih =>
          simp only [List.mem_cons, not_or] at hc
          rw [total, if_neg (show b ≠ z by grind), ih hc.2, Rat.zero_add]
      rw [hz, Rat.add_zero]
    · rw [if_neg h, Rat.zero_add]
      exact ih hu' (by simpa [h] using hb)

private theorem total_congr (is : List ι) (f g : ι → Rat)
    (h : ∀ i ∈ is, f i = g i) : total is f = total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [total, total, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem merge_total (is : List ι) (bs : List β) (g : ι → β) (x : ι → Rat)
    (hu : bs.Nodup) (hg : ∀ i ∈ is, g i ∈ bs) :
    total bs (merge is g x) = total is x := by
  unfold merge
  rw [exchange is bs (fun i b => if g i = b then x i else 0)]
  apply total_congr
  exact fun i hi => unit_total bs (g i) (x i) hu (hg i hi)

theorem merge_tv (is : List ι) (bs : List β) (g : ι → β) (x y : ι → Rat)
    (hu : bs.Nodup) (hg : ∀ i ∈ is, g i ∈ bs) :
    TV bs (merge is g x) (merge is g y) ≤ TV is x y := by
  unfold TV
  rw [← merge_total is bs g (fun i => pos (y i - x i)) hu hg]
  apply total_le
  intro b _
  change pos (merge is g y b - merge is g x b) ≤ _
  unfold merge
  rw [← total_sub]
  unfold pos
  split
  · apply total_le
    intro i _
    by_cases h : g i = b
    · simp only [if_pos h]
      split <;> grind
    · simp only [if_neg h]
      grind
  · apply Rat.le_trans (b:=total is (fun _ => 0))
    · rw [total_const, Rat.mul_zero]; exact Rat.le_refl
    apply total_le
    intro i _
    simp only
    split
    · split <;> grind
    · exact Rat.le_refl


theorem merge_range (is : List ι) (g : ι → β) (x : ι → Rat)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1) (b : β) :
    0 ≤ merge is g x b ∧ merge is g x b ≤ 1 := by
  unfold merge
  constructor
  · apply Rat.le_trans (b:=total is (fun _ => 0))
    · rw [total_const, Rat.mul_zero]; exact Rat.le_refl
    apply total_le
    intro i hi
    split
    · exact hx i hi
    · exact Rat.le_refl
  · refine Rat.le_trans ?_ ht
    apply total_le
    intro i hi
    split
    · exact Rat.le_refl
    · exact hx i hi

theorem pad_nonneg (is : List ι) (x : ι → Rat)
    (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1) :
    ∀ i ∈ padded is, 0 ≤ pad is x i := by
  intro i hi
  cases i with
  | none => unfold pad; grind
  | some j =>
    have a : j ∈ is := by simpa [padded] using hi
    exact hx j a

def partitionH (is : List ι) (bs : List β) (g : Option ι → β) (h : Rat → Rat)
    (x : ι → Rat) := entropy bs h (merge (padded is) g (pad is x))

theorem partition_round (is : List ι) (bs : List β) (g : Option ι → β)
    (hu : bs.Nodup) (hg : ∀ i ∈ padded is, g i ∈ bs)
    (x : ι → Rat) (hx : ∀ i ∈ is, 0 ≤ x i) (ht : total is x ≤ 1)
    {h : Rat → Rat} {c L slack δ : Rat} (hh : AtomBound h c L slack) (hl : 0 ≤ L)
    (hb : (bs.length : Rat)*slack ≤ 2*δ) (J : Nat) (hj : 0 < J)
    (hd : (is.length : Rat)*(1/J) ≤ δ) :
    partitionH is bs g h (down J ∘ x) - partitionH is bs g h x ≤ δ*(L+2) ∧
    partitionH is bs g h x - partitionH is bs g h (down J ∘ x) ≤ δ*(L+2) := by
  let X := pad is x
  let Y := pad is (down J ∘ x)
  have tx : total (padded is) X = 1 := pad_total _ _
  have ty : total (padded is) Y = 1 := pad_total _ _
  have px := pad_nonneg is x hx ht
  have py := pad_nonneg is (down J ∘ x) (fun i hi => (down_bounds J hj _ (hx i hi)).1)
    (Rat.le_trans (round_total is x J hj hx).1 ht)
  have rx := merge_range (padded is) g X px (by rw [tx]; exact Rat.le_refl)
  have ry := merge_range (padded is) g Y py (by rw [ty]; exact Rat.le_refl)
  have mx := merge_total (padded is) bs g X hu hg
  have my := merge_total (padded is) bs g Y hu hg
  have eq := mx.trans (tx.trans (ty.symm.trans my.symm))
  have a : TV (padded is) X Y ≤ δ := Rat.le_trans (round_tv is x J hj hx) hd
  have b : TV (padded is) Y X ≤ δ := by
    have b₁ := tv_balance (padded is) X Y
    rw [tx,ty] at b₁
    grind
  exact ⟨entropy_change bs _ _ hh hl (fun i _ => rx i) (fun i _ => ry i) eq
      (Rat.le_trans (merge_tv _ _ _ X Y hu hg) a) hb,
    entropy_change bs _ _ hh hl (fun i _ => ry i) (fun i _ => rx i) eq.symm
      (Rat.le_trans (merge_tv _ _ _ Y X hu hg) b) hb⟩

end Erdos838.Core
