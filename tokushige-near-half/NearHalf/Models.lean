module

public import NearHalf.Challenge
public import EF.Single

@[expose] public section

/-! Exact layer counts by the missing trace and the tail. -/
open EF Finset
namespace NearHalf
variable {n r t a k : ℕ}

@[simp] theorem mem_layer {C X : PointSet n} :
    X ∈ layer C a k ↔ (C \ X).card ≤ a ∧ X.card = k := by
  simp [layer,omissions]

theorem uniform_antichain {F : Family n} (h : Uniform k F) : Antichain F :=
  fun X hx Y hy hs => eq_of_subset_of_card_le hs (by rw [h X hx,h Y hy])

def parts (C X : PointSet n) := (C \ X, X \ C)
def assemble (C : PointSet n) (W : PointSet n × PointSet n) := (C \ W.1) ∪ W.2

@[simp] theorem assemble_parts (C X : PointSet n) : assemble C (parts C X) = X := by
  ext i; simp [assemble,parts]; tauto

theorem parts_assemble {C : PointSet n} {W : PointSet n × PointSet n}
    (h : W.1 ⊆ C) (g : W.2 ⊆ Cᶜ) : parts C (assemble C W) = W := by
  apply Prod.ext <;> ext i
  all_goals
    have h₁ : i ∈ W.1 → i ∈ C := fun hi => h hi
    have h₂ : i ∈ W.2 → i ∉ C := fun hi => mem_compl.mp (g hi)
    simp [parts,assemble]; tauto

theorem parts_card (C X : PointSet n) :
    X.card = C.card - (C \ X).card + (X \ C).card := by
  have h := card_sdiff_add_card_inter C X
  have g := card_sdiff_add_card_inter X C
  rw [inter_comm X C] at g
  omega

theorem count_layer (C : PointSet n) (hc : C.card = t+r*a) :
    (layer C a k).card = size r t n k a := by
  have maps : (↑(layer C a k) : Set (PointSet n)).MapsTo
      (fun X => (C \ X).card) (range (a+1)) :=
    fun _ hx => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_layer.mp hx).1)
  rw [card_eq_sum_card_fiberwise maps]
  unfold size
  dsimp only
  refine sum_congr rfl fun j hj => ?_
  have ja : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
  let D := (layer C a k).filter fun X => (C \ X).card = j
  split
  next h =>
    let W := C.powersetCard j ×ˢ (Cᶜ).powersetCard (k-(t+r*a-j))
    have eq : D.image (parts C) = W := by
      ext w
      simp only [W,mem_product,mem_powersetCard,mem_image,D,mem_filter,mem_layer]
      constructor
      · rintro ⟨X,⟨⟨_,hk⟩,he⟩,rfl⟩
        refine ⟨⟨sdiff_subset,he⟩,fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2,?_⟩
        change (X \ C).card = _
        have := parts_card C X
        omega
      · rintro ⟨⟨h₁,e₁⟩,h₂,e₂⟩
        have he := parts_assemble (W := w) h₁ h₂
        have p₁ : (C \ assemble C w).card = j :=
          (congrArg (fun z => z.1.card) he).trans e₁
        have p₂ : (assemble C w \ C).card = k-(t+r*a-j) :=
          (congrArg (fun z => z.2.card) he).trans e₂
        refine ⟨assemble C w,⟨⟨by omega,?_⟩,p₁⟩,he⟩
        rw [parts_card C,p₁,p₂,hc]; omega
    have inj : Function.Injective (parts C) :=
      Function.LeftInverse.injective (f := parts C) (g := assemble C) (assemble_parts C)
    change D.card = _
    rw [← card_image_of_injective D inj,eq]
    simp only [W,card_product,card_powersetCard,card_compl,Fintype.card_fin,hc]
  next h =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    have := parts_card C X
    have hk := (mem_layer.mp hx).2
    omega

theorem realized (fit : t+r*a ≤ n) : Realized r t n k a := by
  refine ⟨fit,fun C hc => ?_⟩
  have hs : Shape r t a (omissions C a) := ⟨C,hc,rfl⟩
  have hu : Uniform k (layer C a k) := fun _ hx => (mem_layer.mp hx).2
  exact ⟨fun X hx => hs.cross (by omega) X (fun i => (mem_filter.mp (hx i)).1),
    hu,uniform_antichain hu,count_layer C hc⟩

end NearHalf
