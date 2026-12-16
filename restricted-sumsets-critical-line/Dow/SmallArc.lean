module

public import Dow.Arc
public import Dow.Boundary
public import Dow.SmallCut
public import Dow.SmallGap

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Dense low-multiplicity labels force a cut when they lie in a short progression. -/

open Finset
namespace Dow.Cut
variable {p : ℕ} [Fact p.Prime] {X Y D F : Finset (ZMod p)} {a t : ZMod p}
  {r L q : ℕ}

private theorem enlarge (hd : Degree X Y D r) (hf : F ⊆ D) (ha : F ⊆ arc a t (L+1))
    (hq : L+1+r ≤ #F+q) : Degree X Y (arc a t (L+1)) q := by
  have aux (P : ZMod p → Prop) [DecidablePred P] (h : #(D.filter P) ≤ r) :
      #((arc a t (L+1)).filter P) ≤ q := by
    have hs : (arc a t (L+1)).filter P ⊆ D.filter P ∪ (arc a t (L+1) \ F) := by
      intro i hi
      obtain ⟨hi,hp⟩ := mem_filter.mp hi
      by_cases hif : i ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨hf hif,hp⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hif⟩)
    have hc := (card_le_card hs).trans (card_union_le _ _)
    rw [card_sdiff_of_subset ha] at hc
    have := card_arc_le a t (L+1)
    have := card_le_card ha
    omega
  exact ⟨fun x hx => aux _ (hd.row x hx),fun y hy => aux _ (hd.col y hy)⟩

private theorem count_window {S : Finset ℕ} {P : ZMod p → Prop} [DecidablePred P]
    (ht : t ≠ 0) (hl : L < p) (h : #((arc a t (L+1)).filter P) ≤ q)
    (g : ℕ → ℕ) (hg : Set.InjOn g ↑S) (hs : ∀ i ∈ S, g i ≤ L)
    (hv : ∀ i ∈ S, P (a + (g i : ZMod p)*t)) : #S ≤ q := by
  refine le_trans (card_le_card_of_injOn (fun i => a + (g i : ZMod p)*t) ?_ ?_) h
  · intro i hi
    exact mem_filter.mpr ⟨mem_arc.mpr ⟨_,Nat.lt_succ_of_le (hs _ hi),rfl⟩,hv i hi⟩
  · intro i hi j hj he
    apply hg hi hj
    have hv' := congrArg ZMod.val (mul_right_cancel₀ ht (add_left_cancel he))
    rwa [ZMod.val_natCast_of_lt ((hs _ hi).trans_lt hl),
      ZMod.val_natCast_of_lt ((hs _ hj).trans_lt hl)] at hv'

private def U (X : Finset (ZMod p)) (a t : ZMod p) := X.image fun x => (x-a)/t

private theorem row (hd : Degree X Y (arc a t (L+1)) q) (ht : t ≠ 0) (hl : L < p)
    (s : ZMod p) (j : ℕ) (hj : s + j ∈ U X a t) :
    #((Icc (j-L) j).filter fun i : ℕ => s + i ∈ U Y 0 t) ≤ q := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hj
  have he' := (div_eq_iff ht).mp he
  apply count_window ht hl (hd.row x hx) (j - ·)
  · intro i hi k hk
    have := mem_Icc.mp (mem_filter.mp hi).1
    have := mem_Icc.mp (mem_filter.mp hk).1
    dsimp
    omega
  · intro i hi
    have := mem_Icc.mp (mem_filter.mp hi).1
    omega
  · intro i hi
    obtain ⟨hi,hyi⟩ := mem_filter.mp hi
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hyi
    have hy'' := (div_eq_iff ht).mp hy'
    have hxy : x - (a + ((j-i : ℕ) : ZMod p)*t) = y := by
      rw [Nat.cast_sub (mem_Icc.mp hi).2]
      linear_combination he' - hy''
    rwa [hxy]

private theorem col (hd : Degree X Y (arc a t (L+1)) q) (ht : t ≠ 0) (hl : L < p)
    (s : ZMod p) (j : ℕ) (hj : s + j ∈ U Y 0 t) :
    #((Icc j (j+L)).filter fun i : ℕ => s + i ∈ U X a t) ≤ q := by
  obtain ⟨y,hy,he⟩ := mem_image.mp hj
  have he' := (div_eq_iff ht).mp he
  apply count_window ht hl (hd.col y hy) (· - j)
  · intro i hi k hk
    have := mem_Icc.mp (mem_filter.mp hi).1
    have := mem_Icc.mp (mem_filter.mp hk).1
    dsimp
    omega
  · intro i hi
    have := mem_Icc.mp (mem_filter.mp hi).1
    omega
  · intro i hi
    obtain ⟨hi,hxi⟩ := mem_filter.mp hi
    obtain ⟨x,hx,hx'⟩ := mem_image.mp hxi
    have hx'' := (div_eq_iff ht).mp hx'
    have hxy : y + (a + ((i-j : ℕ) : ZMod p)*t) = x := by
      rw [Nat.cast_sub (mem_Icc.mp hi).1]
      linear_combination he' - hx''
    rwa [hxy]

private def W (Z : Finset (ZMod p)) (s : ZMod p) := Z.image fun z => (z-s).val

private theorem card_U (Z : Finset (ZMod p)) (c : ZMod p) (ht : t ≠ 0) :
    #(U Z c t) = #Z := by
  apply card_image_of_injective
  intro x y h
  exact sub_left_inj.mp (div_left_inj' ht |>.mp h)

private theorem card_W (Z : Finset (ZMod p)) (s : ZMod p) : #(W Z s) = #Z := by
  apply card_image_of_injective
  intro x y h
  exact sub_left_inj.mp (ZMod.val_injective _ h)

private theorem W_range (Z : Finset (ZMod p)) (s : ZMod p) : W Z s ⊆ range p := by
  intro i hi
  obtain ⟨z,_,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (ZMod.val_lt _)

private theorem W_mem {s : ZMod p} {i : ℕ} (hi : i ∈ W X s) : s+i ∈ X := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  simpa using hz

private theorem overlap (s : ZMod p) (ht : t ≠ 0) :
    #(W (U X a t) s ∩ W (U Y 0 t) s) ≤ #(fiber X Y a) := by
  refine le_trans (card_le_card (show W (U X a t) s ∩ W (U Y 0 t) s ⊆
    W (U (fiber X Y a) a t) s from ?_)) (by rw [card_W,card_U _ _ ht])
  intro i hi
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hy := W_mem hj
  rw [ZMod.natCast_zmod_val,add_sub_cancel] at hy
  obtain ⟨y,hy,he⟩ := mem_image.mp hy
  have h : y = x-a := by simpa using (div_left_inj' ht).mp he
  exact mem_image.mpr ⟨_,mem_image.mpr ⟨x,mem_fiber.mpr ⟨hx,h ▸ hy⟩,rfl⟩,rfl⟩

private theorem val_shift (x : ZMod p) (n : ℕ) (h : n ≤ x.val) :
    (x - n).val = x.val - n := by
  have he : x - n = ((x.val - n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub h,ZMod.natCast_zmod_val]
  rw [he,ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt _))]

private theorem val_shift_wrap (x : ZMod p) (n : ℕ) (h : n < p) :
    (x - n).val ≤ x.val + p - n := by
  have he : x - n = ((x.val + p - n : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self,add_zero]
  rw [he,ZMod.val_natCast]
  exact Nat.mod_le _ _

/-- Dense low labels inside a short arc suffice for the sharp upper bound.
The first endpoint need only have low multiplicity. -/
theorem dense_upper {h u E M : ℕ}
    (hd : Degree X Y D r) (hf : F ⊆ D) (ha : F ⊆ arc a t (L+1)) (ht : t ≠ 0)
    (hl : L < p) (hx : X.Nonempty) (hy : Y.Nonempty) (hs : p ≤ #X + #Y + h)
    (hu : #(fiber X Y a) ≤ u) (hq : L+1+r ≤ #F+q) (hdens : 2*q*p < L * #Y)
    (he : h+u+q ≤ L+E) (hm : E+2*q < M) (hL : 2*M+E ≤ L+1)
    (hsz : L+M+1 ≤ #X) : #D+#X+#Y ≤ p+1+2*r := by
  have hd' := enlarge hd hf ha hq
  have hdens' : 2*q*p < L * #(U Y 0 t) := by rwa [card_U _ _ ht]
  obtain ⟨s,hls,hmin⟩ := rotate (X := U X a t) (hx.image _) hdens' (row hd' ht hl)
  let A := W (U X a t) s
  let B := W (U Y 0 t) s
  have hA : #A = #X := by unfold A; rw [card_W,card_U _ _ ht]
  have hB : #B = #Y := by unfold B; rw [card_W,card_U _ _ ht]
  have hmin' (x : ℕ) (hx' : x ∈ A) : L ≤ x := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
    exact hmin _ hz
  have hr (x : ℕ) (hxx : x ∈ A) (c : ℕ) (hc : x ≤ c+L) : #(B ∩ Icc c x) ≤ q := by
    refine le_trans (card_le_card ?_) (row hd' ht hl s x (W_mem hxx))
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    rw [mem_Icc] at hj
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),W_mem hi⟩
  have hc (y : ℕ) (hyy : y ∈ B) (c : ℕ) (hc : c ≤ y+L) : #(A ∩ Icc y c) ≤ q := by
    refine le_trans (card_le_card ?_) (col hd' ht hl s y (W_mem hyy))
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    rw [mem_Icc] at hj
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),W_mem hi⟩
  obtain ⟨b,hb,hmax,hcut⟩ := cut (X := A) (Y := B) (h := h) (by rwa [hA,hB])
    (W_range _ _) (W_range _ _) ((overlap s ht).trans hu) hls hmin' hr hc he hm hL
    (by rwa [hA])
  have hbL := hmin' _ hb
  have hbp := mem_range.mp (W_range _ _ hb)
  let f : ZMod p →+ ZMod p := ⟨⟨fun x => x/t,zero_div _⟩,fun x y => add_div x y _⟩
  have hfi : Function.Injective f := fun _ _ h => (div_left_inj' ht).mp h
  let n := b+1-M
  have hn : n < p := by dsimp [n]; omega
  refine two_span_upper hx hy hd f hfi (-(a/t)-s-L) (-s-n)
    (m := b-L) (n := p+q+E-n) (by dsimp [n]; omega) ?_ ?_
  · intro x hxx
    have hi : ((x-a)/t-s).val ∈ A := mem_image.mpr ⟨_,mem_image.mpr ⟨x,hxx,rfl⟩,rfl⟩
    have heq : f x + (-(a/t)-s-L) = (x-a)/t-s-L := by
      change x/t + _ = _
      rw [sub_div]; abel
    rw [heq,val_shift _ _ (hmin' _ hi)]
    exact Nat.sub_le_sub_right (hmax _ hi) _
  · intro y hyy
    have hi : (y/t-s).val ∈ B := by
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨y,hyy,by simp⟩,rfl⟩
    have heq : f y + (-s-n) = y/t-s-n := by change y/t + _ = _; abel
    rw [heq]
    rcases hcut _ hi with h|h
    · rw [val_shift _ _ (by dsimp [n]; omega)]
      have := ZMod.val_lt (y/t-s)
      omega
    exact (val_shift_wrap _ _ hn).trans (by omega)

/-- Numerical form for the contradiction family of h+2r+2 labels.
A one percent shortage of low labels is harmless. -/
theorem dense_contradiction {h : ℕ}
    (hd : Degree X Y D r) (hf : F ⊆ D) (ha : F ⊆ arc a t (L+1)) (ht : t ≠ 0)
    (hs : #X + #Y + h = p) (hdc : #D = h+2*r+2) (hsz : 3*h ≤ #X) (hxy : #X ≤ #Y)
    (hh : 1000*(r+1) ≤ h) (hfc : 99*h ≤ 100*#F) (hu : 100*#(fiber X Y a) ≤ h)
    (hl : 1000*L ≤ 1003*#F) : False := by
  have hf' := card_le_card hf
  have hf'' := (card_le_card ha).trans (card_arc_le _ _ _)
  have hx : X.Nonempty := card_pos.mp (by omega)
  have hy : Y.Nonempty := card_pos.mp (by omega)
  have hq : L+1+r ≤ #F+h/100 := by omega
  have hdens : 2*(h/100)*p < L * #Y := by
    have hp : p ≤ 3*#Y := by omega
    have hL : 2*(h/100)*3 < L := by omega
    exact (Nat.mul_le_mul_left _ hp).trans_lt (by
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right hL (card_pos.mpr hy))
  have hbound := dense_upper (E := h/25) (M := h/10) hd hf ha ht (by omega)
    hx hy hs.ge le_rfl hq hdens (by omega) (by omega) (by omega) (by omega)
  omega

end Dow.Cut
