module

public import FK.Bound
public import EMC.Upstream.Bookkeeping
import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

open Finset UniformEMC
namespace FK

variable {n k : ℕ} {a b : Fin n} {F : Finset (Finset (Fin n))}

namespace Witness

abbrev Fam (n : ℕ) := Finset (Finset (Fin n))

def space (a b : Fin n) (X : Finset (Fin n)) := (insert a (insert b X))ᶜ

def region (k : ℕ) (a b : Fin n) (X : Finset (Fin n)) :=
  (space a b X).powersetCard (k-1)

def mass (F : Fam n) (k : ℕ) (a b : Fin n) (U : Fam n) :=
  (missing F k a b ∩ U).card + (missing F k b a ∩ U).card

def total (F : Fam n) (k : ℕ) (a b : Fin n) :=
  (missing F k a b).card + (missing F k b a).card

theorem mass_le (F : Fam n) (k : ℕ) (a b : Fin n) (U : Fam n) :
    mass F k a b U ≤ total F k a b :=
  Nat.add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_left)

theorem mass_disjoint {U V : Fam n} (h : Disjoint U V) :
    mass F k a b U + mass F k a b V ≤ total F k a b := by
  have aux (M : Fam n) : (M ∩ U).card + (M ∩ V).card ≤ M.card := by
    rw [← card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  unfold mass total
  have := aux (missing F k a b)
  have := aux (missing F k b a)
  omega

structure Data (F : Fam n) (k : ℕ) (a b : Fin n) : Prop where
  hk : 2 ≤ k
  hn : n = 3*k+1
  hab : a ≠ b
  hu : ∀ X ∈ F, X.card = k
  ht : EMC.NoThree F
  hd : (dPart F a b).Nonempty
  hf : hmSize n k < F.card

namespace Data

variable (h : Data F k a b) {X Y : Finset (Fin n)}
include h

theorem upper : total F k a b + 2 ≤ (dPart F a b).card + (2*k-1).choose (k-1) := by
  have q := card_bookkeeping (by have := h.hk; omega : 1 ≤ k) h.hu h.hab
  have s := h.hf
  unfold hmSize at s
  rw [show n-2-k = 2*k-1 by have := h.hn; omega] at s
  unfold total
  omega

theorem size (hx : X ∈ dPart F a b) : (space a b X).card = 2*k-1 := by
  obtain ⟨xf,ax,bx⟩ := mem_dPart.mp hx
  unfold space
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem (by simp [h.hab,ax]),
    card_insert_of_notMem bx,h.hu X xf]
  have := h.hn
  omega

theorem hit (hx : X ∈ dPart F a b)
    {A B : Finset (Fin n)} (ha : A ∈ region k a b X) (hb : B ∈ region k a b X)
    (d : Disjoint A B) : A ∈ missing F k a b ∨ B ∈ missing F k b a := by
  obtain ⟨xf,ax,bx⟩ := mem_dPart.mp hx
  simp only [region, space, mem_powersetCard, subset_compl_iff_disjoint_right,
    disjoint_insert_right] at ha hb
  by_cases e : insert a A ∈ F
  · refine Or.inr (mem_missing.mpr ⟨⟨hb.1.2.1,hb.1.1⟩,hb.2,fun f => ?_⟩)
    exact h.ht ⟨_,e,_,f,_,xf,by
      simp [disjoint_insert_left,disjoint_insert_right,ha.1.2.1,hb.1.1,d,h.hab.symm],
      disjoint_insert_left.mpr ⟨ax,ha.1.2.2⟩,disjoint_insert_left.mpr ⟨bx,hb.1.2.2⟩⟩
  · exact Or.inl (mem_missing.mpr ⟨⟨ha.1.1,ha.1.2.1⟩,ha.2,e⟩)

omit h in
private theorem count {U V M N : Fam n} {p q : ℕ}
    (deg : ∀ A ∈ U, p ≤ (V.filter (Disjoint A)).card)
    (cod : ∀ B ∈ V, (U.filter (Disjoint B)).card ≤ q)
    (cross : ∀ A ∈ U, ∀ B ∈ V, Disjoint A B → A ∈ M ∨ B ∈ N) :
    U.card*p ≤ (M ∩ U).card*p + (N ∩ V).card*q := by
  have z : (U \ (M ∩ U)).card*p ≤ (N ∩ V).card*q := by
    apply card_mul_le_card_mul Disjoint
    · intro A ha
      obtain ⟨au,am⟩ := mem_sdiff.mp ha
      refine (deg A au).trans (card_le_card ?_)
      intro B hb
      obtain ⟨bv,d⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(cross A au B bv d).resolve_left
        (fun m => am (mem_inter.mpr ⟨m,au⟩)),bv⟩,d⟩
    · intro B hb
      refine le_trans (card_le_card ?_) (cod B (mem_inter.mp hb).2)
      intro A ha
      obtain ⟨am,d⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_sdiff.mp am).1,d.symm⟩
  have m := congrArg (· * p) (card_sdiff_add_card_eq_card
    (show M ∩ U ⊆ U from inter_subset_right))
  rw [add_mul] at m
  omega

omit h in
private theorem deg {S A : Finset (Fin n)} (ha : A ⊆ S) :
    ((S.powersetCard k).filter (Disjoint A)).card = (S.card-A.card).choose k := by
  have eq : (S.powersetCard k).filter (Disjoint A) = (S \ A).powersetCard k := by
    ext
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := A)]
    tauto
  rw [eq,card_powersetCard,card_sdiff_of_subset ha]

theorem local_le (hx : X ∈ dPart F a b) :
    (2*k-1).choose (k-1) ≤ mass F k a b (region k a b X) := by
  have e (A) (ha : A ∈ region k a b X) :
      ((region k a b X).filter (Disjoint A)).card = k := by
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    unfold region
    rw [deg s,h.size hx,c,show 2*k-1-(k-1) = k by omega]
    have := h.hk
    simpa [show k - (k-1) = 1 by omega] using (Nat.choose_symm (n:=k) (k:=k-1) (by omega)).symm
  have z := count (fun A ha => (e A ha).ge) (fun A ha => (e A ha).le)
    (fun _ ha _ hb => h.hit hx ha hb)
  rw [← add_mul,region,card_powersetCard,h.size hx] at z
  exact Nat.le_of_mul_le_mul_right z (by have := h.hk; omega)

theorem init :
    (k-1)*(2*k-1).choose (k-1) ≤ (2*k-1)^2*(dPart F a b).card := by
  have hk := h.hk
  have hi := h.upper
  obtain ⟨X,hx⟩ := h.hd
  have hl := (h.local_le hx).trans (mass_le _ _ _ _ _)
  have ne : 1 < (dPart F a b).card := by omega
  obtain ⟨Y,hy,yx⟩ := exists_mem_ne ne X
  have ns : ¬ Y ⊆ X := fun s => yx (eq_of_subset_of_card_le s (by
    rw [h.hu _ (mem_dPart.mp hy).1,h.hu _ (mem_dPart.mp hx).1]))
  obtain ⟨y,yy,yx⟩ := not_subset.mp ns
  let S := space a b X
  have ys : y ∈ S := by
    obtain ⟨_,ay,by'⟩ := mem_dPart.mp hy
    have na : y ≠ a := by grind
    have nb : y ≠ b := by grind
    simp [S,space,na,nb,yx]
  let U := (S.erase y).powersetCard (k-1)
  let V := (region k a b X).filter fun B => y ∈ B
  have cs : S.card = 2*k-1 := h.size hx
  have ce : (S.erase y).card = 2*k-2 := by rw [card_erase_of_mem ys,cs]; omega
  have us : U ⊆ region k a b X := by
    intro A ha
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    exact mem_powersetCard.mpr ⟨s.trans (erase_subset _ _),c⟩
  have dl : ∀ A ∈ U, k-1 ≤ (V.filter (Disjoint A)).card := by
    intro A ha
    obtain ⟨s,c⟩ := mem_powersetCard.mp ha
    let W := (S.erase y \ A).powersetCard (k-2)
    have cw : W.card = k-1 := by
      unfold W
      rw [card_powersetCard,card_sdiff_of_subset s,ce,c,show 2*k-2-(k-1)=k-1 by omega]
      simpa [show k-1-(k-2)=1 by omega] using
        (Nat.choose_symm (n:=k-1) (k:=k-2) (by omega)).symm
    have wy {B} (hb : B ∈ W) : y ∉ B :=
      notMem_mono ((mem_powersetCard.mp hb).1.trans sdiff_subset) (notMem_erase _ _)
    rw [← cw]
    apply card_le_card_of_injOn (insert y)
    · intro B hb
      obtain ⟨t,d⟩ := mem_powersetCard.mp hb
      obtain ⟨t',db⟩ := subset_sdiff.mp t
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset ys (t'.trans (erase_subset _ _)), by rw [card_insert_of_notMem (wy hb),d]; omega⟩,
        mem_insert_self _ _⟩,disjoint_insert_right.mpr ⟨notMem_mono s (notMem_erase _ _),db.symm⟩⟩
    · intro B hb C hc e
      simpa only [erase_insert (wy hb),erase_insert (wy hc)] using
        congrArg (fun Z : Finset (Fin n) => Z.erase y) e
  have dr : ∀ B ∈ V, (U.filter (Disjoint B)).card ≤ k := by
    intro B hb
    obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_filter.mp hb).1
    refine (card_le_card (filter_subset_filter (Disjoint B) us)).trans ?_
    unfold region
    rw [deg s,h.size hx,c,show 2*k-1-(k-1)=k by omega]
    exact le_of_eq (by simpa [show k-(k-1)=1 by omega] using
      (Nat.choose_symm (n:=k) (k:=k-1) (by omega)).symm)
  have d1 := count dl dr (M:=missing F k a b) (N:=missing F k b a)
    (fun _ ha _ hb => h.hit hx (us ha) (mem_filter.mp hb).1)
  have d2 := count dl dr (M:=missing F k b a) (N:=missing F k a b)
    (fun _ ha _ hb d => (h.hit hx (mem_filter.mp hb).1 (us ha) d.symm).symm)
  have dis : Disjoint V (region k a b Y) := by
    refine disjoint_left.mpr fun B hb hc => ?_
    have t := (mem_powersetCard.mp hc).1 (mem_filter.mp hb).2
    exact mem_compl.mp t (by simp [yy])
  have pv : mass F k a b V ≤ (dPart F a b).card := by
    have := mass_disjoint (F:=F) (k:=k) (a:=a) (b:=b) dis
    have := h.local_le hy
    omega
  have big : 2*U.card*(k-1) ≤ ((dPart F a b).card + (2*k-1).choose (k-1))*(k-1) +
      (dPart F a b).card * k := by
    have pu : mass F k a b U ≤ (dPart F a b).card + (2*k-1).choose (k-1) :=
      (mass_le _ _ _ _ _).trans (by omega)
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_right (k-1) pu) (Nat.mul_le_mul_right k pv))
    unfold mass
    linarith only [d1,d2]
  have eq : U.card * (2*k-1) = (2*k-1).choose (k-1) * k := by
    unfold U
    rw [card_powersetCard,ce]
    simpa only [show 2*k-2+1=2*k-1 by omega,show 2*k-1-(k-1)=k by omega] using
      Nat.choose_mul_succ_eq (2*k-2) (k-1)
  generalize (2*k-1).choose (k-1) = L at *
  generalize (dPart F a b).card = u at *
  have w := Nat.mul_le_mul_right (2*k-1) big
  have z := congrArg (fun t => 2*t*(k-1)) eq
  let l := k-1
  let m := 2*k-1
  change 2*(U.card*m)*l = 2*(L*k)*l at z
  change 2*U.card*l*m ≤ ((u+L)*l+u*k)*m at w
  change l*L ≤ m^2*u
  have e : m = l+k := by omega
  have g : k = l+1 := by omega
  rw [e,g] at w z ⊢
  linarith only [w,z]

end Data
end Witness

theorem witness_init (hk : 2 ≤ k) (hn : n = 3*k+1) (hab : a ≠ b)
    (hu : ∀ X ∈ F, X.card = k) (ht : EMC.NoThree F) (hd : (dPart F a b).Nonempty)
    (hf : hmSize n k < F.card) :
    (k-1)*(2*k-1).choose (k-1) ≤ (2*k-1)^2*(dPart F a b).card :=
  Witness.Data.init ⟨hk,hn,hab,hu,ht,hd,hf⟩

end FK
