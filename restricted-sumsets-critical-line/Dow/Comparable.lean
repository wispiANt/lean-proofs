module

public import Dow.Period

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
open scoped Pointwise
namespace Dow.Comparable
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def bad (A B H : Finset G) : Finset (G × G) :=
  (A ×ˢ B).filter fun x => x.1+x.2 ∉ H

def row (B H : Finset G) (x : G) := #(B.filter fun y => x+y ∉ H)

lemma count (A B H : Finset G) : #(bad A B H) = ∑ x ∈ A, row B H x := by
  simp only [bad, row, card_filter, sum_product]

lemma count' (A B H : Finset G) : #(bad A B H) = ∑ y ∈ B, row A H y := by
  rw [count]
  simp only [row,card_filter]
  rw [sum_comm]
  simp [add_comm]

lemma discard (A B H : Finset G) (l t : ℕ) :
    #(A.filter fun x => t < l * row B H x) * t ≤ l * #(bad A B H) := by
  rw [count,mul_sum]
  calc
    _ = ∑ _x ∈ A.filter (fun x => t < l * row B H x), t := by simp
    _ ≤ ∑ x ∈ A.filter (fun x => t < l * row B H x), l * row B H x :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma diff (U V : Finset G) :
    #(U-V) * (#U * #V) ≤ #(U+V)^3 := by
  have h := ruzsa_triangle_inequality_sub_add_add U U V
  have h' := ruzsa_triangle_inequality_add_add_add U V U
  rw [add_comm V U] at h h'
  calc
    _ = #(U-V) * #U * #V := by ring
    _ ≤ #(U+U) * #(U+V) * #V := Nat.mul_le_mul_right _ h
    _ = #(U+U) * #V * #(U+V) := by ring
    _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right #(U+V) h'

lemma triple (A B C H : Finset G) {r : ℕ}
    (hr : ∀ x ∈ A, row B H x ≤ r) (hb : 8*r ≤ #B)
    (hc : ∀ y ∈ C, 4*row A H y ≤ #A) :
    #(A + C) * (#A * #B) ≤ 2 * #H ^ 3 := by
  let T := H ×ˢ (H ×ˢ H)
  let f := fun t : G × G × G => t.1 - t.2.1 + t.2.2
  have h (z : G) (hz : z ∈ A+C) : #A * #B ≤ 2 * #(T.filter fun t => f t = z) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    let R := A ×ˢ (B.filter fun b => x+b ∉ H)
    let S := (A.filter fun a => y+a ∉ H) ×ˢ B
    let W := (A ×ˢ B) \ (bad A B H ∪ R ∪ S)
    have hin : #W ≤ #(T.filter fun t => f t = x+y) := by
      apply card_le_card_of_injOn (fun t => (x+t.2,t.1+t.2,t.1+y))
      · rintro ⟨a,b⟩ ht
        simp only [W, bad, R, S, mem_coe, mem_sdiff, mem_union, mem_product, mem_filter] at ht
        simp only [T, f, mem_coe, mem_filter, mem_product]
        exact ⟨⟨by tauto, by tauto, by rw [add_comm]; tauto⟩, by abel⟩
      · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ he
        simp at he
        simp [he.1,he.2.2]
    have h₁ : #(bad A B H) ≤ #A*r := by
      rw [count]
      simpa using sum_le_sum hr
    have h₂ : #R ≤ #A*r := by
      rw [show #R = #A * row B H x by simp [R,row]]
      exact Nat.mul_le_mul_left _ (hr x hx)
    have h₃ : 4 * #S ≤ #A * #B := by
      rw [show #S = row A H y * #B by simp [S,row], ← mul_assoc]
      exact Nat.mul_le_mul_right _ (hc y hy)
    have hu := card_le_card_sdiff_add_card (s := A ×ˢ B) (t := bad A B H ∪ R ∪ S)
    rw [card_product] at hu
    have hm := Nat.mul_le_mul_left #A hb
    have := card_union_le (bad A B H) R
    have := card_union_le (bad A B H ∪ R) S
    unfold W at hin
    rw [← mul_assoc, mul_comm #A 8, mul_assoc] at hm
    omega
  calc
    _ = ∑ _z ∈ A+C, #A * #B := by simp
    _ ≤ ∑ z ∈ A+C, 2 * #(T.filter fun t => f t = z) := sum_le_sum h
    _ ≤ 2 * #T := by
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      simp only [card_filter]
      rw [sum_comm]
      calc
        _ ≤ ∑ _t ∈ T, 1 := by
          apply sum_le_sum
          intro t ht
          simp; split <;> simp
        _ = _ := by simp
    _ = _ := by simp [T,pow_succ,mul_assoc]

def overlap (U V : Finset G) (t : G) := U.filter fun x => x-t ∈ V

lemma moment [Fintype G] (U V : Finset G) :
    ∑ t ∈ U-V, #(overlap U V t) * (#U - #(overlap U V t)) =
      ∑ x ∈ U, ∑ y ∈ U, loss V (y-x) := by
  have ht (t : G) : #(overlap U V t) * (#U - #(overlap U V t)) =
      ∑ x ∈ U, ∑ y ∈ U, (if x-t ∈ V ∧ y-t ∉ V then 1 else 0 : ℕ) := by
    unfold overlap
    rw [← Nat.eq_sub_of_add_eq' (U.card_filter_add_card_filter_not (fun x => x-t ∈ V))]
    simp only [card_filter]
    rw [sum_mul]
    simp only [mul_sum]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    by_cases h : x-t ∈ V <;> simp [h]
  rw [sum_subset (subset_univ (U-V)) (f := fun t => #(overlap U V t) * (#U - #(overlap U V t))) (by
    intro t _ ht'
    have he : overlap U V t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact ht' (mem_sub.mpr ⟨x,h₁,x-t,h₂,by abel⟩)
    simp [he])]
  simp_rw [ht]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← card_filter]
  unfold loss
  apply card_bij' (fun t _ => x-t) (fun v _ => x-v)
  · intro t ht
    simpa [show x-t+(y-x) = y-t by abel] using ht
  · intro v hv
    simp only [mem_filter] at hv
    simp [show y-(x-v) = v+(y-x) by abel, hv]
  · intros; abel
  · intros; abel

variable {p : ℕ} [Fact p.Prime]
lemma moment_lb (U V : Finset (ZMod p)) (hu : 100 ≤ #U) (hv : #U ≤ #V)
    (hp : #U + 2 * #V ≤ 2*p) :
    #U^3 ≤ 200 * ∑ t ∈ U-V, #(overlap U V t) * (#U - #(overlap U V t)) := by
  rw [moment, mul_sum]
  have aux (x : ZMod p) : #U * #U ≤ 200 * ∑ y ∈ U, loss V (y-x) := by
    let w := #U/100
    have ht := card_nearPeriods V (w := w) (by unfold w; omega)
      (by unfold w; omega) (by unfold w; omega)
    let L := U.filter fun y => loss V (y-x) ≤ w
    have hl : #L ≤ #(nearPeriods V w) := by
      apply card_le_card_of_injOn (fun y => y-x)
      · exact fun _ hy => mem_nearPeriods.mpr (mem_filter.mp hy).2
      · exact fun _ _ _ _ he => sub_left_inj.mp he
    have he := card_sdiff_add_card_eq_card (show L ⊆ U from filter_subset _ _)
    have hs : #(U \ L) * (w+1) ≤ ∑ y ∈ U, loss V (y-x) := by
      calc
        _ = ∑ _y ∈ U \ L, (w+1) := by simp
        _ ≤ ∑ y ∈ U \ L, loss V (y-x) := by
          apply sum_le_sum
          intro y hy
          obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
          exact Nat.lt_of_not_ge fun e => hz (mem_filter.mpr ⟨hy,e⟩)
        _ ≤ _ := sum_le_sum_of_subset sdiff_subset
    have ha : #U ≤ 2 * #(U \ L) := by unfold w at *; omega
    have hb : #U ≤ 100 * (w+1) := by unfold w; omega
    exact (Nat.mul_le_mul ha hb).trans (by nlinarith only [hs])
  simpa [pow_succ, mul_assoc] using sum_le_sum (s := U) (fun x _ => aux x)

lemma step (U V : Finset (ZMod p)) (hu : 100 ≤ #U) (hv : #U ≤ #V)
    (hp : #U + 2 * #V ≤ 2*p) {q : ℕ} (hs : #(U+V) ≤ q * #U) :
    ∃ t, #(overlap U V t) < #U ∧ #U ≤ 400 * q^3 * #(overlap U V t) := by
  have hu' : 0 < #U := by omega
  have hd : #(U-V) ≤ q^3 * #U := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < #U * #U by positivity)
    calc
      _ ≤ #(U-V) * (#U * #V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)
      _ ≤ _ := diff U V
      _ ≤ (q * #U)^3 := Nat.pow_le_pow_left hs _
      _ = _ := by ring
  by_contra! hf
  let f := fun t => #(overlap U V t) * (#U - #(overlap U V t))
  have he : 400 * q^3 * ∑ t ∈ U-V, f t ≤ #(U-V) * (#U * #U) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _t ∈ U-V, #U * #U := by
        apply sum_le_sum
        intro t _
        dsimp [f]
        by_cases hlt : #(overlap U V t) < #U
        · rw [← mul_assoc]
          exact Nat.mul_le_mul (hf t hlt).le (Nat.sub_le _ _)
        · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hlt)]
      _ = _ := by simp
  have hq : 0 < q := by
    have hs' := card_pos.mpr ((card_pos.mp hu').add (card_pos.mp (hu'.trans_le hv)))
    by_contra! h
    rw [show q = 0 by omega,zero_mul] at hs
    omega
  have h := Nat.mul_le_mul_left (2*q^3) (moment_lb U V hu hv hp)
  have h' := he.trans (Nat.mul_le_mul_right _ hd)
  unfold f at h'
  nlinarith only [h,h', show 0 < q^3 * #U^3 by positivity]

/-- Shift the union back after the intersection-union operation. This keeps H fixed. -/
lemma transform (U V H : Finset G) (t : G) :
    ∃ W, #(overlap U V t) + #W = #U + #V ∧
      overlap U V t + W ⊆ U + V ∧ #(bad (overlap U V t) W H) ≤ #(bad U V H) := by
  let W := U.image (·-t) ∪ V
  have hw (y : G) (hy : y ∈ W) (h : y ∉ V) : y+t ∈ U := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp hy).resolve_right h)
    simpa using hx
  refine ⟨W,?_,?_,?_⟩
  · have he : #(overlap U V t) = #(U.image (·-t) ∩ V) := by
      apply card_bij' (fun x _ => x-t) (fun y _ => y+t)
      · intro x hx
        obtain ⟨hx,hxt⟩ := mem_filter.mp hx
        exact mem_inter.mpr ⟨mem_image_of_mem _ hx,hxt⟩
      · intro y hy
        obtain ⟨hy,hv⟩ := mem_inter.mp hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨by simpa using hx,by simpa using hv⟩
      · simp
      · simp
    rw [he,add_comm,card_union_add_card_inter,card_image_of_injective]
    exact fun _ _ he => sub_left_inj.mp he
  · intro s hs
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hs
    obtain ⟨hx,hxt⟩ := mem_filter.mp hx
    by_cases h : y ∈ V
    · exact mem_add.mpr ⟨x,hx,y,h,rfl⟩
    · exact mem_add.mpr ⟨y+t,hw y hy h,x-t,hxt,by abel⟩
  · apply card_le_card_of_injOn (fun z => if z.2 ∈ V then z else (z.2+t,z.1-t))
    · rintro ⟨x,y⟩ hz
      obtain ⟨h,hz⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp h
      obtain ⟨hx,hxt⟩ := mem_filter.mp hx
      by_cases h : y ∈ V
      · simp only [h,ite_true]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,h⟩,hz⟩
      · simp only [h,ite_false]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hw y hy h,hxt⟩,by
          change y+t+(x-t) ∉ H
          rw [show y+t+(x-t)=x+y by abel]
          exact hz⟩
    · rintro ⟨x,y⟩ hz ⟨a,b⟩ hw he
      have hu : x-t ∈ V := (mem_filter.mp (mem_product.mp (mem_filter.mp hz).1).1).2
      have hv : a-t ∈ V := (mem_filter.mp (mem_product.mp (mem_filter.mp hw).1).1).2
      dsimp at he
      split_ifs at he with hy hb hb
      · exact he
      · exfalso
        apply hb
        rw [show b = x-t by simp [(Prod.mk.inj he).1]]
        exact hu
      · exfalso
        apply hy
        rw [show y = a-t by simp [← (Prod.mk.inj he).1]]
        exact hv
      · simpa [and_comm] using he

lemma shrink (H : Finset (ZMod p)) {k r : ℕ} (hk : 10^650 * (r+1) ≤ k)
    (U V : Finset (ZMod p)) (hlo : k ≤ 10^625 * #U) (hle : #U ≤ #V)
    (hp : 3*(#U + #V) ≤ 2*p+8*r+8) (hs : #(U+V) ≤ 10^100*k) :
    ∃ A B, #A + #B = #U + #V ∧ #(bad A B H) ≤ #(bad U V H) ∧
    k ≤ 10^625 * #A ∧ 10^50 * #A < k := by
  by_cases hstop : 10^50 * #U < k
  · exact ⟨U,V,rfl,le_rfl,hlo,hstop⟩
  have hsize : #U + 2 * #V ≤ 2*p := by omega
  obtain ⟨t,ht,hbig⟩ := step U V (by omega) hle hsize (q := 10^150) (by omega)
  obtain ⟨W,he,hs',hb⟩ := transform U V H t
  obtain ⟨A,B,he',hb',ha,hA⟩ := shrink H hk (overlap U V t) W (by omega)
    (by omega) (by omega) ((card_le_card hs').trans hs)
  exact ⟨A,B,he'.trans he,hb'.trans hb,ha,hA⟩
termination_by U.card

lemma close (V H : Finset G) (x y : G) :
    loss H (x-y) + #V ≤ #H + row V H x + row V H y := by
  let L := V.filter fun v => y+v ∈ H
  let R := L.filter fun v => x+v ∈ H
  have hl : #L + row V H y = #V := card_filter_add_card_filter_not _
  have hr : #R + #(L.filter fun v => x+v ∉ H) = #L := card_filter_add_card_filter_not _
  have hx : #(L.filter fun v => x+v ∉ H) ≤ row V H x :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hm : #R ≤ #(H.filter fun z => z+(x-y) ∈ H) := by
    apply card_le_card_of_injOn (fun v => y+v)
    · intro v hv
      obtain ⟨hl,hh⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_filter.mp hl).2, by
        rw [show y+v+(x-y)=x+v by abel]
        exact hh⟩
    · exact fun _ _ _ _ h => add_left_cancel h
  have := H.card_filter_add_card_filter_not (fun z => z+(x-y) ∈ H)
  unfold loss
  omega

/-- The small shrinking side provides many simultaneous near periods. -/
lemma near (U V H : Finset G) {k r : ℕ} (hr : 0 < r) (hk : 10^1500*r ≤ k)
    (hu : k ≤ 10^625 * #U) (ht : 10^50 * #U < k)
    (hh : #H ≤ #U + #V + 4*r) (hb : #(bad U V H) ≤ 10^25*k*r) :
    ∃ F : Finset G, 2 ≤ #F ∧ 10^50 * #F < k ∧
      ∀ x ∈ F, ∀ y ∈ F, 1000 * loss H (x-y) ≤ 1002 * (#F - 1) := by
  let F := U.filter fun x => 10000 * row V H x ≤ #U
  have hF : #F + #(U.filter fun x => #U < 10000 * row V H x) = #U := by
    simpa [F] using U.card_filter_add_card_filter_not (fun x => 10000 * row V H x ≤ #U)
  have hsmall : 10^8 * #(bad U V H) ≤ #U * #U := by
    have h₁ : 10^658 * r ≤ #U := by omega
    calc
      _ ≤ 10^8 * (10^25*k*r) := Nat.mul_le_mul_left _ hb
      _ = k * (10^33*r) := by ring
      _ ≤ 10^625 * #U * (10^33*r) := Nat.mul_le_mul_right _ hu
      _ = #U * (10^658*r) := by rw [mul_comm (10^625),mul_assoc,← mul_assoc (10^625),← pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ h₁
  have hgood : 9999 * #U ≤ 10000 * #F := by
    have h := discard U V H 10000 #U
    have he : 10000 * #(U.filter fun x => #U < 10000 * row V H x) ≤ #U := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < #U by omega)
      rw [mul_assoc]
      omega
    omega
  refine ⟨F,by omega,by omega,?_⟩
  intro x hx y hy
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have := close V H x y
  omega

lemma prepare (A B H : Finset (ZMod p)) {k r : ℕ}
    (hr : 0 < r) (hk : 10^1500*r ≤ k) (ha : k ≤ #A) (hb : k ≤ #B)
    (ha' : #A ≤ 10^25*k) (hb' : #B ≤ 10^25*k)
    (hh : #H + 2*r+2 = #A + #B) (hgap : #H + max #A #B ≤ p)
    (hrow : ∀ x ∈ A, row B H x ≤ r) :
    ∃ F : Finset (ZMod p), 2 ≤ #F ∧ 10^50 * #F < k ∧
      ∀ x ∈ F, ∀ y ∈ F, 1000 * loss H (x-y) ≤ 1002 * (#F - 1) := by
  let C := B.filter fun y => 4 * row A H y ≤ #A
  have hbad : #(bad A B H) ≤ #A*r := by rw [count]; simpa using sum_le_sum hrow
  have hc : #B ≤ #C + 4*r := by
    have ht := discard B A H 4 #A
    rw [count, ← count'] at ht
    have he : #C + #(B.filter fun y => #A < 4 * row A H y) = #B := by
      simpa [C] using B.card_filter_add_card_filter_not (fun y => 4 * row A H y ≤ #A)
    have hd : #(B.filter fun y => #A < 4 * row A H y) ≤ 4*r := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < #A by omega)
      rw [mul_assoc, mul_comm r #A]
      omega
    omega
  have hc' : #C ≤ #B := card_filter_le _ _
  have hs : #(A+C) ≤ 10^100*k := by
    have ht := triple A B C H hrow (by omega) (fun _ hy => (mem_filter.mp hy).2)
    have hsz : #H ≤ 2*10^25*k := by omega
    have hkpos : 0 < k := by omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k*k by positivity)
    calc
      _ ≤ #(A+C) * (#A * #B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
      _ ≤ _ := ht
      _ ≤ 2 * (2*10^25*k)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz 3)
      _ ≤ _ := by ring_nf; omega
  have hbc : #(bad A C H) ≤ 10^25*k*r := by
    apply le_trans _ (hbad.trans (Nat.mul_le_mul_right _ ha'))
    exact card_le_card (filter_subset_filter _ (product_subset_product Subset.rfl (filter_subset _ _)))
  have aux (U V : Finset (ZMod p)) (h₁ : #U ≤ #V) (h₂ : #A + #C = #U + #V)
      (h₃ : k ≤ 10^625 * #U) (h₄ : #(U+V) ≤ 10^100*k)
      (h₅ : #(bad U V H) ≤ 10^25*k*r) :
      ∃ F : Finset (ZMod p), 2 ≤ #F ∧ 10^50 * #F < k ∧
      ∀ x ∈ F, ∀ y ∈ F, 1000 * loss H (x-y) ≤ 1002 * (#F - 1) := by
    obtain ⟨X,Y,he,hd,hx,hx'⟩ := shrink H (k := k) (r := r) (by omega) U V h₃ h₁ (by omega) h₄
    exact near X Y H hr hk hx hx' (by omega) (hd.trans h₅)
  rcases le_total #A #C with h | h
  · exact aux A C h rfl (by omega) hs hbc
  · exact aux C A h (add_comm _ _) (by omega) (by rw [add_comm]; exact hs)
      (by rw [count', ← count]; exact hbc)
end Dow.Comparable
