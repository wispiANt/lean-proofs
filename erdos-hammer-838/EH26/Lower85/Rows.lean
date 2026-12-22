module

public import EH26.ExtractSelect
public import EH26.Lower85.Column

/-! From the counting theorem on each type to one inequality for a marked
family: a weighted sum of stage charges against the bill at prices j/k. -/

@[expose] public section
namespace Connect
open Erdos838.Core EH25.Opt EH25.Opt.Log EH26.Extract EH26.Geo.Words.Game

/-- The counting statement for stage weights G j on stage j+1. -/
def Counts (G : Nat → Nat → Rat) (R : Nat) : Prop :=
  ∀ {ι β : Type} [DecidableEq β] {A B K : Nat} {is : List ι} {bs : List β}
    {block : Nat → ι → β} {w : ι → Rat} {y : ι → Nat → Nat},
    Count.Column A B K is bs block w y → R ≤ K →
    Below (fun n => total (List.range K) fun j =>
        G R j * (Count.level is bs block w j n - Count.level is bs block w (j+1) n))
      (fun _ => (R:Rat) * ((A+B : Nat) : Rat))

/-- Charge of stage j+1 for suffix sums W. There is no stage below 1. -/
def inc (W : Nat → Rat) (j : Nat) : Rat := W (j+1) - if j = 0 then 0 else W j

section Row
variable {k : Nat} {r : Row}

theorem Row.support (v : r.Valid k) : ∀ j, r.code.last ≤ j → r.law j = 0 := by
  intro j hj
  by_cases h : j ∈ letters k
  · have := List.all_eq_true.mp v.2.2 j h
    simp only [Bool.or_eq_true,decide_eq_true_eq] at this
    rcases this with h|h
    · omega
    · exact h
  · exact v.2.1.2.2 j h

theorem block_zero {a : Code} {k B : Nat} (l : a.Legal k B) {x : Nat} (h : x ≤ a.last) :
    a.block 0 x = x := by
  cases x with
  | zero => rfl
  | succ i => rw [Code.block,if_pos (show 0 < a.cut i from (l.2 i (by omega)).1)]

/-- The finest level is the law itself. -/
theorem level_zero (v : r.Valid k) (n : Nat) :
    partitionH (letters k) (padded (letters k)) (r.code.prior 0) (atom n) r.law =
      partitionH (letters k) (padded (letters k)) id (atom n) r.law := by
  unfold partitionH
  congr 1
  funext b
  unfold merge
  apply EH26.Compress.total_eq
  intro x hx
  by_cases z : Code.rank x ≤ r.code.last
  · have e : r.code.prior 0 x = x := by
      rw [Code.prior,block_zero v.legal z]
      cases x <;> rfl
    rw [e]; rfl
  · cases x with
    | none => exact absurd (Nat.zero_le _) z
    | some j =>
      have : pad (letters k) r.law (some j) = 0 :=
        Row.support v j (by simp only [Code.rank] at z; omega)
      rw [this]; simp

/-- Entropy of one stage as a difference of the charges used in the extraction. -/
theorem level_inc (v : r.Valid k) (n j : Nat) :
    let P := padded (letters k)
    let w := pad (letters k) r.law
    Count.level P P r.code.prior w j n - Count.level P P r.code.prior w (j+1) n =
      inc (fun i => stat k n i r) j := by
  intro P w
  have e (i : Nat) : Count.level P P r.code.prior w i n =
    partitionH (letters k) P (r.code.prior i) (atom n) r.law := rfl
  rw [e,e]
  unfold inc stat
  dsimp only
  rw [if_neg (Nat.succ_ne_zero j)]
  by_cases h : j = 0
  · subst h
    rw [level_zero v]
    simp only [if_pos]
    grind
  · rw [if_neg h,if_neg h]
    grind

theorem row_count {G : Nat → Nat → Rat} {R : Nat} (c : Counts G R) (v : r.Valid k)
    (g : Homog r.code) (hR : R ≤ k-1) (hk : 0 < k) :
    Below (fun n => unit k * total (List.range (k-1)) fun j => G R j * inc (fun i => stat k n i r) j)
      (fun _ => (R:Rat) * tariff k r) := by
  have h := c (column g v.legal v.2.1 (Row.support v)) hR
  have u : 0 ≤ unit k := by
    unfold unit
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hk))
  have s := h.scale u
  refine cast (congr (congrArg Below ?_) ?_) s
  · funext n
    congr 1
    exact EH26.Compress.total_eq fun j _ => congrArg (G R j * ·) (level_inc v n j)
  · funext _
    rw [tariff_top]
    grind
end Row

theorem below_total {ι : Type} (is : List ι) (w : ι → Rat) (f g : ι → Nat → Rat)
    (nn : ∀ i ∈ is, 0 ≤ w i) (h : ∀ i ∈ is, Below (f i) (g i)) :
    Below (fun n => total is fun i => w i * f i n) (fun n => total is fun i => w i * g i n) := by
  induction is with
  | nil => exact below fun _ _ => Rat.le_refl
  | cons i is ih =>
    exact ((h i (by simp)).scale (nn i (by simp))).add
      (ih (fun j hj => nn j (by simp [hj])) (fun j hj => h j (by simp [hj])))

theorem swap {ι κ : Type} (is : List ι) (js : List κ) (f : ι → κ → Rat) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil => simp only [total]; rw [total_const,Rat.mul_zero]
  | cons i is ih => simp only [total,ih,← total_add]

section Family
variable {k : Nat} {u : Family} {p : Point}

theorem entry_valid (hu : u ∈ Family.all k) (hp : u.menu.Domain p) (i : Nat)
    (hi : i ∈ u.menu.d.entries) : (readRow u.entry p i).Valid k := by
  obtain ⟨rfl,sub,_⟩ := (Family.all_iff _ _).mp hu
  have h := hp.2.1 i hi
  exact ⟨sub.subset (u.entry_mem i (List.mem_range.mp hi)),h.1,h.2⟩

/-- Weighted stage charges of a marked family are at most R times the bill, up to C/n. -/
theorem family_count {G : Nat → Nat → Rat} {R : Nat} (c : Counts G R) (hu : u ∈ Family.all k)
    (m : Marked u) (hp : u.menu.Domain p) (hR : R ≤ k-1) (hk : 0 < k) :
    Below (fun n => unit k * total (List.range (k-1)) fun j =>
        G R j * inc (fun i => u.menu.d.charge (atom n) p i) j)
      (fun _ => (R:Rat) * bill u p) := by
  have eqk : u.k = k := ((Family.all_iff _ _).mp hu).1
  have h := below_total u.menu.d.entries p.w _ _ hp.1.1 (fun i hi =>
    row_count c (entry_valid hu hp i hi)
      (marked_homog m _ (u.entry_mem i (List.mem_range.mp hi))) hR hk)
  have ch (n j : Nat) : u.menu.d.charge (atom n) p j =
      total u.menu.d.entries fun i => p.w i * stat k n j (readRow u.entry p i) := by
    rw [← eqk]; rfl
  have left : (fun n => unit k * total (List.range (k-1)) fun j =>
      G R j * inc (fun i => u.menu.d.charge (atom n) p i) j) =
      fun n => total u.menu.d.entries fun i => p.w i * (unit k * total (List.range (k-1)) fun j =>
        G R j * inc (fun l => stat k n l (readRow u.entry p i)) j) := by
    funext n
    have a : (fun i => p.w i * (unit k * total (List.range (k-1)) fun j =>
        G R j * inc (fun l => stat k n l (readRow u.entry p i)) j)) =
        fun i => total (List.range (k-1)) fun j =>
          (unit k * G R j) * (p.w i * inc (fun l => stat k n l (readRow u.entry p i)) j) := by
      funext i
      rw [← total_mul,← total_mul]
      congr 1; funext j; grind
    rw [a,swap,← total_mul]
    congr 1
    funext j
    rw [total_mul]
    have b : inc (fun i => u.menu.d.charge (atom n) p i) j =
        total u.menu.d.entries fun i => p.w i * inc (fun l => stat k n l (readRow u.entry p i)) j := by
      unfold inc
      by_cases z : j = 0
      · simp only [if_pos z,ch]
        rw [show ∀ x : Rat, x - 0 = x from fun x => by grind]
        congr 1; funext i; grind
      · simp only [if_neg z,ch]
        rw [← total_sub]
        congr 1; funext i; grind
    rw [b]
    grind
  have right : (fun _ : Nat => (R:Rat) * bill u p) =
      fun _ => total u.menu.d.entries fun i => p.w i * ((R:Rat) * tariff k (readRow u.entry p i)) := by
    funext _
    have : bill u p = total u.menu.d.entries fun i => p.w i * tariff k (readRow u.entry p i) := by
      rw [← eqk]; rfl
    rw [this,← total_mul]
    congr 1; funext i; grind
  rw [left,right]
  exact h
end Family

end Connect
