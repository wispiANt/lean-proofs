module

public import Joined.PartnerBridge
public import Joined.Window.Basic

@[expose] public section

open Finset Window

namespace WindowRanks

abbrev PartnerRows (M k q : ℕ) := Fin q → ↥(Window.slice M k)

def partnerHistory {M k q : ℕ} (X : PartnerRows M k q) (y : ℕ) :
    Fin q → Row M :=
  fun i => (X i).val ∩ initialSegment M y

def partnerColumnCount {M k q : ℕ} (X : PartnerRows M k q) (y : ℕ) : ℝ :=
  ∑ i, ((partnerHistory X y i).card : ℝ)

open Classical in
noncomputable def historyFiber {M k q : ℕ} (y : ℕ) (H : Fin q → Row M) :
    Finset (PartnerRows M k q) :=
  univ.filter fun X => partnerHistory X y = H

theorem mem_historyFiber {M k q : ℕ} {y : ℕ} {H : Fin q → Row M}
    {X : PartnerRows M k q} :
    X ∈ historyFiber y H ↔ partnerHistory X y = H := by
  classical
  simp only [historyFiber, mem_filter, mem_univ, true_and]

theorem sliceWithPrefix_prefix_mem {M : ℕ} {I H X : Row M} {k : ℕ} :
    X ∈ sliceWithPrefix I Iᶜ H k ↔ X ∈ Window.slice M k ∧ X ∩ I = H := by
  simp only [sliceWithPrefix, mem_filter, union_compl, Window.slice]

/-- A history fiber of the product experiment is the product of its
conditioned row slices, one for each independent partner. -/
noncomputable def historyFiberEquiv {M k q : ℕ} (y : ℕ) (H : Fin q → Row M) :
    ↥(historyFiber (k := k) y H) ≃
      ∀ i, ↥(sliceWithPrefix (initialSegment M y) (initialSegment M y)ᶜ (H i) k) where
  toFun X i :=
    ⟨(X.val i).val, sliceWithPrefix_prefix_mem.mpr
      ⟨(X.val i).property, congrFun (mem_historyFiber.mp X.property) i⟩⟩
  invFun Y :=
    ⟨fun i => ⟨(Y i).val, (sliceWithPrefix_prefix_mem.mp (Y i).property).1⟩,
      mem_historyFiber.mpr (funext fun i => (sliceWithPrefix_prefix_mem.mp (Y i).property).2)⟩
  left_inv := by
    intro X
    apply Subtype.ext
    ext i
    rfl
  right_inv := by
    intro X
    funext i
    rfl

theorem history_eq_earlier {M k q : ℕ} {X Y : PartnerRows M k q} {z y : ℕ}
    (hz : z ≤ y) (h : partnerHistory X y = partnerHistory Y y) :
    partnerHistory X z = partnerHistory Y z := by
  have hm : initialSegment M z ⊆ initialSegment M y :=
    fun _ hx => mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le hz)
  funext i
  have hi := congrFun h i
  have he (T : Row M) : T ∩ initialSegment M y ∩ initialSegment M z = T ∩ initialSegment M z := by
    rw [inter_assoc, inter_eq_right.mpr hm]
  change (X i).val ∩ initialSegment M y = (Y i).val ∩ initialSegment M y at hi
  change (X i).val ∩ initialSegment M z = (Y i).val ∩ initialSegment M z
  simpa only [he] using congrArg (fun T => T ∩ initialSegment M z) hi

theorem partner_count_eq_of_history {M k q : ℕ} {X Y : PartnerRows M k q} {z y : ℕ}
    (hz : z ≤ y) (h : partnerHistory X y = partnerHistory Y y) :
    partnerColumnCount X z = partnerColumnCount Y z := by
  unfold partnerColumnCount
  rw [history_eq_earlier hz h]

private theorem prefix_step {M y : ℕ} (hy : y < M) (X : Row M) :
    ((X ∩ initialSegment M (y + 1)).card : ℝ) =
      ((X ∩ initialSegment M y).card : ℝ) + boolCount (decide (⟨y, hy⟩ ∈ X)) := by
  classical
  let x : Fin M := ⟨y, hy⟩
  have hI : initialSegment M (y + 1) = insert x (initialSegment M y) := by
    ext i
    simp only [mem_initialSegment, mem_insert]
    have h : i = x ↔ i.val = y := Fin.ext_iff
    rw [h]
    omega
  have hx : x ∉ X ∩ initialSegment M y := by simp [x, mem_initialSegment]
  rw [hI]
  by_cases h : x ∈ X
  · change ((X ∩ insert x (initialSegment M y)).card : ℝ) =
      ((X ∩ initialSegment M y).card : ℝ) + boolCount (decide (x ∈ X))
    rw [inter_insert_of_mem h, card_insert_of_notMem hx]
    simp [boolCount, h]
  · change ((X ∩ insert x (initialSegment M y)).card : ℝ) =
      ((X ∩ initialSegment M y).card : ℝ) + boolCount (decide (x ∈ X))
    rw [inter_insert_of_notMem h]
    simp [boolCount, h]

theorem partner_count_succ {M k q : ℕ} (X : PartnerRows M k q) {y : ℕ} (hy : y < M) :
    partnerColumnCount X (y + 1) = partnerColumnCount X y +
      ∑ i, boolCount (decide (⟨y, hy⟩ ∈ (X i).val)) := by
  unfold partnerColumnCount partnerHistory
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => prefix_step hy (X i).val

end WindowRanks
