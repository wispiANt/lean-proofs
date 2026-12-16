module

public import Dow.Arc
public import Dow.ColorSmooth

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime]

theorem loss_compare {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H I : Finset G) (s : G) :
    loss I s ≤ loss H s + #(I \ H) + #(H \ I) := by
  have hs : (I.filter fun x => x+s ∉ I) ⊆
      (H.filter fun x => x+s ∉ H) ∪ (I \ H) ∪ (H \ I).image (· - s) := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    by_cases h : x ∈ H
    · by_cases hs : x+s ∈ H
      · exact mem_union_right _ (mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hs,hn⟩,add_sub_cancel_right _ _⟩)
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hs⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))

theorem loss_arc_lower (x t s : ZMod p) {l : ℕ} (ht : t ≠ 0) (hl : l ≤ p) :
    min (min l (p-l)) (min (s/t).val (p-(s/t).val)) ≤ loss (arc x t l) s := by
  let d := (s/t).val
  have hd : d < p := ZMod.val_lt _
  let R := Ico (l-d) (min l (p-d))
  have hi (i : ℕ) (h : i ∈ R) : l-d ≤ i ∧ i < l ∧ i+d < p := by
    have := mem_Ico.mp h
    omega
  have hc : #R ≤ loss (arc x t l) s := by
    apply card_le_card_of_injOn (fun i : ℕ => x+(i:ZMod p)*t)
    · intro i h
      obtain ⟨ha,hb,hc⟩ := hi i h
      refine mem_filter.mpr ⟨mem_arc.mpr ⟨i,hb,rfl⟩,?_⟩
      rw [mem_arc_iff_val ht hl]
      have he : (x + (i : ZMod p)*t + s - x) / t = ((i+d : ℕ) : ZMod p) := by
        rw [Nat.cast_add, show (d:ZMod p) = s/t from ZMod.natCast_zmod_val _]
        field_simp
        ring
      rw [he,ZMod.val_natCast_of_lt hc]
      omega
    · intro i h j h' he
      have he' := congrArg ZMod.val (mul_right_cancel₀ ht (add_left_cancel he))
      rwa [ZMod.val_natCast_of_lt ((hi i h).2.1.trans_le hl),
        ZMod.val_natCast_of_lt ((hi j h').2.1.trans_le hl)] at he'
  refine le_trans ?_ hc
  unfold R
  rw [Nat.card_Ico]
  dsimp [d] at *
  omega

theorem trim_arc {V : Finset (ZMod p)} {a t : ZMod p} {n : ℕ}
    (hv : V.Nonempty) (ha : V ⊆ arc a t (n+1)) :
    ∃ b ∈ V, ∃ D ≤ n, b+D • t ∈ V ∧ V ⊆ arc b t (D+1) := by
  let S := (range (n+1)).filter fun i : ℕ => a+i*t ∈ V
  have aux (x : ZMod p) (hx : x ∈ V) : ∃ i ∈ S, a+(i:ZMod p)*t = x := by
    obtain ⟨i,hi,he⟩ := mem_arc.mp (ha hx)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he.symm ▸ hx⟩,he⟩
  obtain ⟨x,hx⟩ := hv
  obtain ⟨i,hi,_⟩ := aux x hx
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image id ⟨i,hi⟩
  obtain ⟨r,hr,hmax⟩ := S.exists_max_image id ⟨i,hi⟩
  have hlr : l ≤ r := hmin _ hr
  have hrn := mem_range.mp (mem_filter.mp hr).1
  refine ⟨_,(mem_filter.mp hl).2,r-l,by omega,?_,?_⟩
  · rw [nsmul_eq_mul,Nat.cast_sub hlr,sub_mul,← add_sub_assoc,add_right_comm,
      add_sub_cancel_right]
    exact (mem_filter.mp hr).2
  · intro y hy
    obtain ⟨j,hj,rfl⟩ := aux y hy
    have hlj : l ≤ j := hmin _ hj
    have hjr : j ≤ r := hmax _ hj
    exact mem_arc.mpr ⟨j-l,by omega,by rw [Nat.cast_sub hlj]; ring⟩

theorem approximate_span {H V : Finset (ZMod p)} {x t : ZMod p} {l : ℕ}
    (ht : t ≠ 0) (hl : l ≤ p) (hv : 2 ≤ #V)
    (hlo : 10^25*#V ≤ #H) (hhi : 10^25*#V + #H ≤ p)
    (h : ∀ i ∈ V, ∀ j ∈ V, 1000 * loss H (i-j) ≤ 1002 * (#V-1))
    (he : #(H \ arc x t l) + #(arc x t l \ H) ≤ 2000 * #V) :
    ∃ b ∈ V, ∃ D ≤ 4200 * #V, b+D • t ∈ V ∧ V ⊆ arc b t (D+1) := by
  let N := 2100*#V
  have hv' := card_pos.mp (show 0 < #V by omega)
  obtain ⟨g,hg⟩ := hv'
  apply trim_arc (a := g - (N:ZMod p)*t) ⟨g,hg⟩
  intro i hi
  have ha := card_le_card_sdiff_add_card (s := H) (t := arc x t l)
  have hb := card_le_card_sdiff_add_card (t := H) (s := arc x t l)
  rw [card_arc ht hl] at ha hb
  have hc := (loss_arc_lower x t (i-g) ht hl).trans (loss_compare H _ _)
  have hi' := h i hi g hg
  let d := ((i-g)/t).val
  have hd : d < p := ZMod.val_lt _
  have he' : (d : ZMod p)*t = i-g := by
    dsimp [d]; rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]
  have hor : d ≤ N ∨ p-d ≤ N := by dsimp [d,N]; omega
  rcases hor with hu|hu
  · exact mem_arc.mpr ⟨N+d,by dsimp [N] at hu ⊢; omega,by
      rw [Nat.cast_add,add_mul,he']; abel⟩
  · exact mem_arc.mpr ⟨N+d-p,by dsimp [N] at hu ⊢; omega,by
      rw [Nat.cast_sub (by omega : p ≤ N+d),ZMod.natCast_self,sub_zero,
        Nat.cast_add,add_mul,he']; abel⟩

private theorem repeat_loss (H : Finset (ZMod p)) (s : ZMod p) (k : ℕ) :
    loss H (k • s) ≤ k * loss H s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul,Nat.succ_mul]
    exact (loss_add _ _ _).trans (Nat.add_le_add_right ih _)

theorem near_span {H V : Finset (ZMod p)} {t : ZMod p} {L : ℕ}
    (ht : t ≠ 0) (hv : 2 ≤ #V)
    (hlo : 10^25*#V ≤ #H) (hhi : 10^25*#V + #H ≤ p)
    (h : ∀ i ∈ V, ∀ j ∈ V, 1000 * loss H (i-j) ≤ 1002 * (#V-1))
    (hL : 998*(#V-1) ≤ 1000*L) (hL' : L ≤ 10*#V)
    (hend : 1000 * loss H (L • t) ≤ 1002 * (#V-1))
    (hs : ∀ i : ℕ, i < L → loss H (i • t) ≤ 130 * #V) :
    ∃ b ∈ V, ∃ D : ℕ, 1000 * D ≤ 1003 * (#V-1) ∧ b+D • t ∈ V ∧ V ⊆ arc b t (D+1) := by
  obtain ⟨x,l,hl,he⟩ := near_smooth H t _ _ ht hv hlo hhi hL hL' hend hs
  obtain ⟨b,hb,D,hD,hd,ha⟩ := approximate_span ht hl hv hlo hhi h he
  have hlast := h _ hd b hb
  rw [add_sub_cancel_left] at hlast
  refine ⟨b,hb,D,window_span H t _ _ ht hv hlo hhi (by omega) hlast ?_,hd,ha⟩
  intro i hi
  have hpos : 0 < L := by omega
  have hq : i/L ≤ 10000 := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have hu := hs (i%L) (Nat.mod_lt _ hpos)
  have hw := (repeat_loss H (L • t) (i/L)).trans (Nat.mul_le_mul_right _ hq)
  calc
    _ = loss H ((i%L) • t + (i/L) • (L • t)) := by
      rw [← mul_smul,mul_comm (i/L),← add_smul,Nat.mod_add_div]
    _ ≤ _ := loss_add _ _ _
    _ ≤ _ := by omega

end Dow
