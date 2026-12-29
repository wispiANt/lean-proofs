module

public import Myers.TriangleInterior
public import Myers.TriangleEdges

@[expose] public section

open Finset
namespace Myers.Three
namespace Tri

variable {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]

theorem bound (Y : Finset (Fin n)) (a d : Fin n → ℤ) (h k : ℤ)
    (hr : ∀ x y, r x y → ¬r y x)
    (hw : ∀ W : Finset (Fin n), (∀ x ∈ W, ∀ y ∈ W, ¬ r x y) → #W ≤ n/3)
    (hn : 37 ≤ n) (hs : (#Y:ℤ)+h+k ≤ n)
    (hh : 1 ≤ h ∧ h ≤ (n/3 : ℕ)- (3:ℤ))
    (hk : h ≤ k ∧ k ≤ (n/3 : ℕ))
    (ha : ∀ x, a x = 1 ∨ a x = h) (hd : ∀ x, d x = 1 ∨ d x = k) :
    gain r Y a d ≤ (triangleCap (n/3) (n%3) : ℤ) := by
  let C := full Y a d
  have hC : C ⊆ Y := filter_subset _ _
  have hq : 12 ≤ n/3 := by omega
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℤ) by decide)
  rw [cap_expr _ _ hq]
  refine scalar (n := (n:ℤ)) (h := h) (k := k) (c := #C) (p := pairs r C)
    (by omega) (by omega) (by omega) hh hk (by positivity) ?_ (pairs_lower r C _ hw) ?_ ?_
  · rw [pair_count]
    positivity
  · intro e
    have emp : C = ∅ := by
      ext x
      simp only [C,full,mem_filter,notMem_empty,iff_false]
      have := ha x
      omega
    simp [emp,pairs,edges]
  · have a1 := vertex Y a d h k hh.1 hk.1 ha hd
    have a2 := penalty r Y a d h k hh.1 hk.1 ha hd
    have e := pair_total r Y hr
    have e' := pair_total r C hr
    have l := pairs_mono (miss r) Y hC
    have hm : 0 ≤ ((n:ℤ)-h-#Y-k)*((n:ℤ)-h+#Y+k-1) :=
      mul_nonneg (by omega) (by omega)
    unfold gain val
    unfold C at *
    linarith only [a1,a2,e,e',l,hm]

theorem oriented [IsTrans (Fin n) r] [Std.Irrefl r]
    [IsTrans (Fin n) (fl r)] [Std.Irrefl (fl r)]
    (hw : ∀ W : Finset (Fin n), (∀ x ∈ W, ∀ y ∈ W, ¬ r x y) → #W ≤ n/3)
    (hn : 37 ≤ n) (hh : #(border r) ≤ n/3 - 3)
    (hk : #(border r) ≤ #(border (fl r))) :
    tot r 2 univ ≤ tot r 3 univ + triangleCap (n/3) (n%3) := by
  have e := interior r
  by_cases he : (inside r).Nonempty
  · obtain ⟨x,hx⟩ := he
    have ha := ends_bound r hx
    have hd (v) (hv : v ∈ inside r) := ends_bound (fl r) (v := v) (by rwa [rev_inside])
    obtain ⟨a,d,h1,h2,le⟩ := endpoints r (inside r) (ends r) (ends (fl r))
      #(border r) #(border (fl r)) (fun _ h => ends_bound r h) hd
    have upper : #(border (fl r)) ≤ n/3 := by
      refine hw _ fun u hu v hv huv => ?_
      have hp : 0 < L (fl r) u := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,huv⟩⟩
      exact hp.ne (mem_filter.mp hu).2.1.symm
    have hsize := size r
    have b := bound r (inside r) a d #(border r) #(border (fl r))
      (fun u v huv hvu => irrefl_of r u (_root_.trans huv hvu)) hw hn
      (by omega) (by omega) (by omega) h1 h2
    omega
  · rw [not_nonempty_iff_eq_empty.mp he] at e
    simp only [gain,edges,sum_empty] at e
    omega

end Tri
open Tri
variable {n : ℕ} (π : Equiv.Perm (Fin n))

theorem triangles (hn : 37 ≤ n) (hf : First π)
    (hb : min #{v : Fin n | deg (Blue π) univ v = 0}
              #{v : Fin n | deg (fl (Blue π)) univ v = 0} ≤ n/3 - 3) :
    tot (Blue π) 2 univ ≤ tot (Blue π) 3 univ + triangleCap (n/3) (n%3) := by
  have sub (r : Fin n → Fin n → Prop) [DecidableRel r] :
      #(border r) ≤ #{v : Fin n | deg r univ v = 0} :=
    card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩
  have h1 := sub (Blue π)
  have h2 := sub (fl (Blue π))
  have width := hf.width π (by omega)
  rcases le_total #(border (Blue π)) #(border (fl (Blue π))) with h|h
  · exact oriented (Blue π) width hn (by omega) h
  · rw [← tot_flip (Blue π) 2,← tot_flip (Blue π) 3]
    exact oriented (fl (Blue π))
      (fun W hw => width W fun x hx y hy => hw y hy x hx) hn (by omega) h

end Myers.Three
