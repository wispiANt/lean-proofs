module

public import Myers.RetainScan

@[expose] public section

open Finset
namespace Myers.Retain
variable {n : ℕ} (π : Equiv.Perm (Fin n))

def ending (v : Fin n) := ch (Red π) 2 univ v + ch (Blue π) 2 univ v

theorem early (v : Fin n) : ending π v ≤ v.val.choose 2 := by
  have aux : ending π v ≤ ∑ x ∈ Iio v, x.val := by
    unfold ending
    rw [ch,ch,sum_filter,sum_filter, ← sum_add_distrib]
    have e : Iio v = univ.filter (fun x => x < v) := by ext; simp
    rw [e,sum_filter]
    refine sum_le_sum fun x _ => ?_
    simp only [ch_one]
    have h : deg (Red π) univ x + deg (Blue π) univ x = x.val := (ranks π x).1
    unfold Red Blue at *
    split_ifs <;> grind
  have hj : ∀ x ∈ Iio v, x.val ∈ range v.val := fun _ hx => mem_range.mpr (Fin.lt_def.mp (mem_Iio.mp hx))
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  refine aux.trans ?_
  rw [← sum_image (f := fun i => i) (s := Iio v) (g := Fin.val) (by exact Fin.val_injective.injOn)]
  exact sum_le_sum_of_subset (image_subset_iff.mpr hj)

def keep (t : ℕ) : Finset (Fin n) := {v | ending π v ≤ t.choose 2}

/-- Compress the retained list together with the entire terminal segment. -/
def aug (W : Finset (Fin n)) : Finset (Fin n) := {v | v ∈ W ∨ ∀ w ∈ W, w ≤ v}

theorem sub_aug (W : Finset (Fin n)) : W ⊆ aug W :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,Or.inl hx⟩

theorem deg_restrict (r : Fin n → Fin n → Prop) [DecidableRel r]
    (hr : ∀ x y, r x y → x < y) (W U : Finset (Fin n))
    (v : Fin n) (hs : W ⊆ U) (he : ∀ x ∈ U, x < v → x ∈ W) :
    deg r W v = deg r U v := by
  unfold deg
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨hs h.1,h.2⟩,fun h => ⟨he x h.1 (hr x v h.2),h.2⟩⟩

theorem remove_early (t : ℕ) (v : Fin n) :
    valAt π univ t v ≤ valAt π (aug (keep π t)) t v := by
  let V := aug (keep π t)
  have first (x : Fin n) (hx : x.val < t) : x ∈ V :=
    sub_aug _ (mem_filter.mpr ⟨mem_univ _,(early π x).trans (Nat.choose_le_choose _ hx.le)⟩)
  by_cases hv : v.val < t
  · have he : ∀ x ∈ univ, x < v → x ∈ V := fun x _ h => first x (lt_trans h hv)
    exact le_of_eq (by
      unfold valAt
      rw [deg_restrict (Red π) (fun _ _ h => h.1) V univ v (subset_univ _) he,
          deg_restrict (Blue π) (fun _ _ h => h.1) V univ v (subset_univ _) he])
  have size : t ≤ deg (Red π) V v + deg (Blue π) V v := by
    rw [deg_sum]
    let y : Fin n := ⟨t,by omega⟩
    have e : #(Iio y) = t := Fin.card_Iio y
    exact e.ge.trans (card_le_card fun x hx => mem_filter.mpr
      ⟨first x (Fin.lt_def.mp (mem_Iio.mp hx : x < y)), lt_of_lt_of_le (mem_Iio.mp hx) (show y ≤ v by exact le_of_not_gt hv)⟩)
  have le (r : Fin n → Fin n → Prop) [DecidableRel r] : deg r V v ≤ deg r univ v :=
    card_le_card (filter_subset_filter _ (subset_univ V))
  have ha := le (Red π)
  have hb := le (Blue π)
  change valAt π univ t v ≤ valAt π V t v
  unfold valAt bonus
  omega

theorem aug_eq (W : Finset (Fin n)) :
    ∑ x ∈ aug W, valAt π (aug W) (#W/2) x = ∑ x ∈ W, valAt π W (#W/2) x := by
  rw [← sum_subset (sub_aug W)]
  · refine sum_congr rfl fun v hv => ?_
    have he : ∀ x ∈ aug W, x < v → x ∈ W := by
      intro x hx h
      exact (mem_filter.mp hx).2.resolve_right (fun p => h.not_ge (p v hv))
    unfold valAt
    rw [deg_restrict (Red π) (fun _ _ h => h.1) W (aug W) v (sub_aug W) he,
        deg_restrict (Blue π) (fun _ _ h => h.1) W (aug W) v (sub_aug W) he]
  · intro v hv h
    have size : #W ≤ deg (Red π) (aug W) v + deg (Blue π) (aug W) v := by
      rw [deg_sum]
      refine card_le_card fun x hx => mem_filter.mpr ⟨sub_aug W hx, ?_⟩
      exact lt_of_le_of_ne ((mem_filter.mp hv).2.resolve_left h x hx) (fun e => h (e ▸ hx))
    unfold valAt bonus
    omega

theorem list_bound (t : ℕ) :
    #(keep π t) * t.choose 2 + (∑ x ∈ aug (keep π t), valAt π univ t x) ≤
    mono π 2 (keep π t) + 4 * (t+1).choose 3 := by
  have a := sum_le_sum (s := aug (keep π t)) (fun x _ => remove_early π t x)
  have b := extra π (aug (keep π t)) (#(keep π t)/2) t
  rw [aug_eq] at b
  have c := scan π (keep π t)
  have d := gap #(keep π t) t
  omega

end Myers.Retain
