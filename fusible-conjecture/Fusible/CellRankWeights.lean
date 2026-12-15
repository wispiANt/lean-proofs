module

public import Fusible.RankCoarseBudget

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze Splits
open Theorem6 (bit bit_pos Word Ordered value endBit)
noncomputable section

/-- A cell law describes membership by the length of the binary word
of the positive deficit from the right endpoint. -/
def CellWordLaw (roof : ℚ) (d allowance : ℕ) : Prop :=
  ∀ w : Word, w≠[] → Ordered w → (∀ i∈w, d<i) →
    (IsFusible (roof-value w) ↔ w.length≤allowance)

/-- The local exact-height information used at the fine grid points of a
cell. Every call lies below the induction parent and beyond the coarse scale. -/
def CellLocalRankHeightProfile (lower P : ℚ) (d₀ through : ℕ) : Prop :=
  ∀ {x : ℚ} {k i : ℕ}, lower≤x → x<P → d₀<k → i≤through →
    EnxLimit.Grid x k → ¬ EnxLimit.Grid x (k-1) →
    HasLeftRank i x → ¬ HasLeftRank (i+1) x → hmax x=k+i

abbrev CellRankHeightProfileThrough (P : ℚ) (d₀ through : ℕ) :=
  CellLocalRankHeightProfile 2 P d₀ through

abbrev CellRankHeightProfile (P : ℚ) (d₀ : ℕ) := CellRankHeightProfileThrough P d₀ 3

/-- The ordinary smaller-point induction supplies the exact fine-height
profile through left rank three. -/
theorem earlier_cell_rank_height_profile {P : ℚ} (ih : IH P) (d₀ : ℕ) :
    CellRankHeightProfile P d₀ := by
  intro x k i x2 xp fine i3 g ng r nr
  have eq : k-1+1=k := by omega
  have h := earlier_exact_small_rank_height ih i3 x r.fusible (by linarith) xp (k-1)
    (eq.symm ▸ g) ng r nr
  rwa [eq] at h

private theorem late_bit {δ : ℚ} (p : 0<δ) (b : ℕ) : ∃ j, b<j ∧ bit j<δ := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one p (by norm_num : (1/2:ℚ)<1)
  rw [one_div_pow] at hn
  exact ⟨n+b+1,by omega,(Theorem6.bit_le (show n≤n+b+1 by omega)).trans_lt hn⟩

private theorem ordered_append_late {w v : Word} (hw : Ordered w) (hv : Ordered v)
    (fine : ∀ j∈v, endBit w<j) : Ordered (w++v) :=
  List.pairwise_append.mpr ⟨hw,hv,fun i hi j hj => (Theorem6.endBit_bound hw i hi).trans_lt (fine j hj)⟩

private theorem cell_word_rank_lower {roof : ℚ} {d allowance : ℕ} (law : CellWordLaw roof d allowance)
    (n : ℕ) : ∀ {w : Word}, Ordered w → (∀ i∈w, d<i) → w.length+n≤allowance →
      IsFusible (roof-value w) → HasLeftRank n (roof-value w) := by
  induction n with
  | zero => intro w _ _ _ f; exact f
  | succ n rec =>
    intro w ow fine len fw
    refine ⟨fw,?_⟩
    intro z near
    obtain ⟨j,jlo,close⟩ := late_bit (sub_pos.mpr near) (max d (endBit w))
    have jd := (le_max_left d (endBit w)).trans_lt jlo
    have jm := (le_max_right d (endBit w)).trans_lt jlo
    have vv : Ordered (w++[j]) := ordered_append_late ow (by simp [Ordered]) (by
      intro i hi
      simp only [List.mem_singleton] at hi
      subst i
      exact jm)
    have vd : ∀ i∈w++[j], d<i := by
      intro i ii
      rcases List.mem_append.mp ii with h|h
      · exact fine i h
      · simp only [List.mem_singleton] at h
        subst i
        exact jd
    have vs : (w++[j]).length+n≤allowance := by simp only [List.length_append,List.length_singleton]; omega
    have f := (law (w++[j]) (by simp) vv vd).mpr (by omega)
    have r := rec vv vd vs f
    rw [Theorem6.value_append,Theorem6.value_cons,Theorem6.value_nil,add_zero] at r
    exact ⟨_,by linarith,by linarith [bit_pos j],r⟩

private theorem cell_word_rank_upper {roof : ℚ} {d allowance : ℕ} (law : CellWordLaw roof d allowance)
    (n : ℕ) : ∀ {w : Word}, Ordered w → (∀ i∈w, d<i) → w.length+n=allowance →
      ¬ HasLeftRank (n+1) (roof-value w) := by
  induction n using Nat.strong_induction_on with
  | h n rec =>
    intro w ow fine len rank
    let x := roof-value w
    let b := max d (endBit w)
    change HasLeftRank (n+1) x at rank
    obtain ⟨z,zl,zu,rz⟩ := rank.2 (x-bit b) (by linarith [bit_pos b])
    let k := hmax x+hmax z
    have gx : EnxLimit.Grid x (b+k) := gridF rank.fusible (by dsimp [k]; omega)
    have gz : EnxLimit.Grid z (b+k) := gridF rz.fusible (by dsimp [k]; omega)
    obtain ⟨v,ov,ev,vrange⟩ := Theorem6.digits_of_grid k b (x-z) (gSub gx gz)
      (sub_nonneg.mpr zu.le) (by linarith)
    have vn : v≠[] := by rintro rfl; rw [Theorem6.value_nil] at ev; linarith
    have ovv : Ordered (w++v) := ordered_append_late ow ov
      (fun i ii => (le_max_right d (endBit w)).trans_lt (vrange i ii).1)
    have vf : ∀ i∈w++v, d<i := by
      intro i ii
      rcases List.mem_append.mp ii with h|h
      · exact fine i h
      · exact (le_max_left d (endBit w)).trans_lt (vrange i h).1
    have eq : roof-value (w++v)=z := by rw [Theorem6.value_append,ev]; dsimp only [x]; ring
    have wl := (law (w++v) (by simp [vn]) ovv vf).mp (eq.symm ▸ rz.fusible)
    let j := allowance-(w++v).length
    have vp : 0<v.length := List.length_pos_iff.mpr vn
    have jn : j<n := by dsimp only [j]; simp only [List.length_append] at wl ⊢; omega
    have jlen : (w++v).length+j=allowance := by dsimp only [j]; omega
    exact rec j jn ovv vf jlen (eq.symm ▸ rank_weaken (show j+1≤n by omega) rz)

/-- A left neighborhood governed by a finite digit allowance has exact
left rank given by the unused digits. The empty word gives the roof rank. -/
theorem cell_word_exact_left_rank {roof : ℚ} {d allowance : ℕ} (law : CellWordLaw roof d allowance)
    {w : Word} (ow : Ordered w) (fine : ∀ i∈w, d<i) (len : w.length≤allowance)
    (fw : IsFusible (roof-value w)) :
    HasLeftRank (allowance-w.length) (roof-value w) ∧
      ¬HasLeftRank (allowance-w.length+1) (roof-value w) := by
  exact ⟨cell_word_rank_lower law _ ow fine (by omega) fw,cell_word_rank_upper law _ ow fine (by omega)⟩

private theorem zero_surplus_cell {X : ℚ} {d : ℕ} (fx : IsFusible X) (h : hmax X=d) :
    CellWordLaw (X+bit d) d 1 := by
  intro w wn ow fine
  have e : X+bit d=Theorem6.Z X := by unfold Theorem6.Z; rw [two_gap,h]
  have below : X+bit d-value w<X+bit d := by linarith [Theorem6.value_pos wn]
  have above : X<X+bit d-value w := by linarith [Theorem6.value_lt ow fine]
  constructor
  · intro f
    have upper : X+bit d-value w<X+1/2^hmax X := by rwa [h]
    obtain ⟨j,eq,_⟩ := run_char fx f above.le upper
    change X+bit d-value w=sj X j at eq
    rw [Theorem6.sj_bit,← e,h] at eq
    have w₁ : w=[d+j] := Theorem6.value_injective ow (by simp [Ordered]) (by
      rw [Theorem6.value_cons,Theorem6.value_nil,add_zero]
      linarith)
    simp [w₁]
  · intro len
    cases w with
    | nil => exact (wn rfl).elim
    | cons i t =>
      have te : t=[] := by
        cases t with
        | nil => rfl
        | cons a t => simp at len
      subst t
      have i0 : d<i := fine i (by simp)
      rw [e,Theorem6.value_cons,Theorem6.value_nil,add_zero]
      exact (Theorem6.one_bit_on_run fx (show hmax X≤i by omega)).1

private theorem fine_cell_midpoint {X : ℚ} {d : ℕ} (fx : IsFusible X)
    (g : EnxLimit.Grid X d) (height : d≤hmax X) :
    IsFusible (X+bit (d+1)) ∧ EnxLimit.Grid (X+bit (d+1)) (d+1) ∧
      ¬ EnxLimit.Grid (X+bit (d+1)) d := by
  have gg := gAdd (gUp g (Nat.le_succ d)) (gPow (d+1) (d+1) le_rfl)
  have cap : gapOf X≤bit (d+1) := Theorem6.bit_le (by omega : d+1≤hmax X+1)
  refine ⟨Shape.rounded (succ_eq fx).1 gg (by linarith [fx.nonneg,bit_pos (d+1)]) ?_ ?_,gg,?_⟩
  · change X+bit (d+1)-bit (d+1)<X+gapOf X
    linarith [gapOf_pos X]
  · change X+gapOf X<X+bit (d+1)+bit (d+1)
    linarith [bit_pos (d+1)]
  · intro h
    have bad := gSub h g
    exact Splits.not_grid_half d (by
      convert bad using 1
      ring)

/-- The binary-weight law for arbitrary height surplus. The exact-height
profile is used only at a strictly finer midpoint of rank at most that surplus. -/
theorem cell_word_law_of_local_rank_profile {lower P : ℚ} {d₀ through : ℕ} (profile : CellLocalRankHeightProfile lower P d₀ through)
    {α d : ℕ} {X : ℚ} (ha : α≤through) (coarse : d₀≤d) (x2 : lower≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) : CellWordLaw (X+bit d) d (α+1) := by
  induction α generalizing X d with
  | zero => exact zero_surplus_cell fx (by omega)
  | succ α rec =>
    have small : α≤through := by omega
    suffices finite : ∀ b : ℕ, ∀ {X : ℚ} {d : ℕ}, d₀≤d → lower≤X →
        IsFusible X → EnxLimit.Grid X d → X+bit d≤P → hmax X=d+(α+1) →
        ∀ w : Word, w≠[] → Ordered w → (∀ i∈w, d<i ∧ i≤d+b) →
          (IsFusible (X+bit d-value w) ↔ w.length≤α+1+1) by
      intro w wn ow fine
      exact finite (endBit w) coarse x2 fx grid top height w wn ow
        (fun i ii => ⟨fine i ii,(Theorem6.endBit_bound ow i ii).trans (by omega)⟩)
    intro b
    induction b with
    | zero =>
      intro X d _ _ _ _ _ _ w wn _ facts
      cases w with
      | nil => exact (wn rfl).elim
      | cons a w => have h := facts a (by simp); omega
    | succ b finer =>
      intro X d coarse x2 fx grid top height w wn ow bounds
      let Y := X+bit d
      let M := X+bit (d+1)
      have dp := bit_pos (d+1)
      have half : 2*bit (d+1)=bit d := by rw [Theorem6.bit_succ]; ring
      have edge : M+bit (d+1)=Y := by dsimp only [M,Y]; linarith
      have mTop : M<P := by dsimp only [Y] at edge; linarith
      obtain ⟨fm,gm,nm⟩ := fine_cell_midpoint fx grid (by omega)
      change IsFusible M at fm
      change EnxLimit.Grid M (d+1) at gm
      change ¬EnxLimit.Grid M d at nm
      have left : CellWordLaw M (d+1) (α+1) := rec small (by omega : d₀≤d+1) x2 fx
        (gUp grid (Nat.le_succ _)) mTop.le (by omega)
      have mr0 := cell_word_exact_left_rank left (w := []) (by simp [Ordered]) (by simp) (by simp)
        (by simpa using fm)
      have mr : HasLeftRank (α+1) M ∧ ¬ HasLeftRank (α+1+1) M := by simpa using mr0
      have hm : hmax M=d+1+(α+1) := profile (by dsimp only [M]; linarith) mTop
        (by omega) (by omega) gm (by simpa) mr.1 mr.2
      cases w with
      | nil => exact (wn rfl).elim
      | cons a v =>
        have ba := (bounds a (by simp)).1
        have ord := List.pairwise_cons.mp ow
        by_cases ea : a=d+1
        · subst a
          have eq : X+bit d-value ((d+1)::v)=M-value v := by
            rw [Theorem6.value_cons]; dsimp only [M]; linarith
          rw [eq]
          by_cases ev : v=[]
          · subst v
            simp only [Theorem6.value_nil,sub_zero,List.length_cons,List.length_nil]
            exact ⟨fun _ => by omega,fun _ => fm⟩
          · exact (left v ev ord.2 ord.1).trans (by simp only [List.length_cons]; omega)
        · have fd : ∀ i∈a::v, d+1<i ∧ i≤d+1+b := by
            intro i ii
            have hh := (bounds i ii).2
            rcases List.mem_cons.mp ii with e|e
            · subst i; omega
            · have := ord.1 i e
              omega
          have right := finer (show d₀≤d+1 by omega) (show lower≤M by dsimp only [M]; linarith)
            fm gm (show M+bit (d+1)≤P by rw [edge]; exact top) hm (a::v) (by simp) ow fd
          rw [edge] at right
          exact right

theorem cell_word_law_of_rank_profile {P : ℚ} {d₀ through : ℕ} (profile : CellRankHeightProfileThrough P d₀ through)
    {α d : ℕ} {X : ℚ} (ha : α≤through) (coarse : d₀≤d) (x2 : 2≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) : CellWordLaw (X+bit d) d (α+1) :=
  cell_word_law_of_local_rank_profile profile ha coarse x2 fx grid top height

/-- The previously verified exact rank-three profile suffices for surplus at most three. -/
theorem low_surplus_cell_word_law {P : ℚ} {d₀ : ℕ} (profile : CellRankHeightProfile P d₀)
    {α d : ℕ} {X : ℚ} (ha : α≤3) (coarse : d₀≤d) (x2 : 2≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) : CellWordLaw (X+bit d) d (α+1) :=
  cell_word_law_of_rank_profile profile ha coarse x2 fx grid top height

/-- An occupied roof of a low-surplus cell has exactly one more left rank
than the surplus at its left endpoint. -/
theorem cell_roof_rank_of_rank_profile {P : ℚ} {d₀ through : ℕ} (profile : CellRankHeightProfileThrough P d₀ through)
    {α d : ℕ} {X : ℚ} (ha : α≤through) (coarse : d₀≤d) (x2 : 2≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (roof : IsFusible (X+bit d)) :
    HasLeftRank (α+1) (X+bit d) ∧ ¬HasLeftRank (α+2) (X+bit d) := by
  have law := cell_word_law_of_rank_profile profile ha coarse x2 fx grid top height
  have both := cell_word_exact_left_rank law (w := []) (by simp [Ordered]) (by simp) (by simp)
    (by simpa using roof)
  simpa using both

theorem low_surplus_cell_roof_rank {P : ℚ} {d₀ : ℕ} (profile : CellRankHeightProfile P d₀)
    {α d : ℕ} {X : ℚ} (ha : α≤3) (coarse : d₀≤d) (x2 : 2≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (roof : IsFusible (X+bit d)) :
    HasLeftRank (α+1) (X+bit d) ∧ ¬HasLeftRank (α+2) (X+bit d) :=
  cell_roof_rank_of_rank_profile profile ha coarse x2 fx grid top height roof

private theorem odd_deficit_not_coarse {v : ℚ} {N m : ℕ} (pos : 0<m)
    (odd : N%2=1) (rep : v=(N:ℚ)/2^m) : ¬EnxLimit.Grid v (m-1) := by
  intro bad
  obtain ⟨j,hj⟩ := bad
  have ex : (2:ℚ)^m=2^(m-1)*2 := by rw [←pow_succ,show m-1+1=m by omega]
  rw [rep,ex] at hj
  have e : (N:ℚ)=2*j := by field_simp at hj; linarith
  have ie : (N:ℤ)=2*j := by exact_mod_cast e
  have p : (N:ℤ)%2=1 := by exact_mod_cast odd
  omega

/-- Exact defect price, binary weight and rank bound for a fine operand in
a low-surplus cell. These are the inputs to complementary-deficit reflection. -/
theorem cell_operand_of_local_rank_profile {lower P : ℚ} {d₀ through : ℕ} (profile : CellLocalRankHeightProfile lower P d₀ through)
    {α d : ℕ} {X x : ℚ} (ha : α≤through) (coarse : d₀≤d) (x2 : lower≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (occ : IsFusible x) (lo : X<x) (hi : x<X+bit d) :
    ∃ m N : ℕ, d<m ∧ N%2=1 ∧ 0<N ∧ X+bit d-x=(N:ℚ)/2^m ∧
      pc N≤α+1 ∧ hmax x+pc N=m+α+1 ∧ ¬HasLeftRank (α+1) x := by
  let Y := X+bit d
  let b := hmax x
  let D := Y-x
  have gy : EnxLimit.Grid Y d := gAdd grid (gPow _ _ le_rfl)
  have gD : EnxLimit.Grid D (d+b) := gSub (gUp gy (by omega)) (gridF occ (by dsimp [b]; omega))
  have dp : 0<D := by dsimp only [D,Y]; linarith
  have du : D<bit d := by dsimp only [D,Y]; linarith
  obtain ⟨w,ow,ev,range⟩ := Theorem6.digits_of_grid b d D gD dp.le du
  have wn : w≠[] := by rintro rfl; rw [Theorem6.value_nil] at ev; linarith
  have fine : ∀ i∈w, d<i := fun i ii => (range i ii).1
  have law := cell_word_law_of_local_rank_profile profile ha coarse x2 fx grid top height
  have eq : Y-value w=x := by rw [ev]; dsimp only [D]; ring
  have wx : IsFusible (Y-value w) := eq.symm ▸ occ
  have len := (law w wn ow fine).mp wx
  have ranks := cell_word_exact_left_rank law ow fine len wx
  rw [eq] at ranks
  let m := endBit w
  let N := Theorem6.numerator m w
  have dm : d<m := fine _ (Theorem6.endBit_mem wn)
  have kPos : 0<m := by omega
  have cap : ∀ i ∈ w, i≤m := fun i ii => Theorem6.endBit_bound ow i ii
  have rep : D=(N:ℚ)/2^m := ev.symm.trans (Theorem6.numerator_eq cap).symm
  have odd : N%2=1 := Theorem6.numerator_odd ow wn
  have pc_eq : pc N=w.length := by
    cases w with
    | nil => contradiction
    | cons a t => exact (Theorem6.numerator_stats ow cap).1
  have g : EnxLimit.Grid x m := by
    have gd : EnxLimit.Grid D m := ⟨N,by exact rep⟩
    have g := gSub (gUp gy dm.le) gd
    convert g using 1
    dsimp only [D]; ring
  have ng : ¬ EnxLimit.Grid x (m-1) := by
    intro gx
    exact odd_deficit_not_coarse kPos odd rep (gSub (gUp gy (by omega)) gx)
  have wp : 0<w.length := List.length_pos_iff.mpr wn
  let i := α+1-w.length
  have i3 : i≤through := by dsimp only [i]; omega
  have expected : hmax x=m+i := profile (by linarith) (hi.trans_le top) (by omega) i3
    g ng ranks.1 ranks.2
  have shorter : α+1-w.length+1≤α+1 := by omega
  have no : ¬HasLeftRank (α+1) x := fun r => ranks.2 (rank_weaken shorter r)
  refine ⟨m,N,dm,odd,by omega,rep,by omega,?_,no⟩
  dsimp only [i] at expected
  omega

theorem cell_operand_of_rank_profile {P : ℚ} {d₀ through : ℕ} (profile : CellRankHeightProfileThrough P d₀ through)
    {α d : ℕ} {X x : ℚ} (ha : α≤through) (coarse : d₀≤d) (x2 : 2≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (occ : IsFusible x) (lo : X<x) (hi : x<X+bit d) :
    ∃ m N : ℕ, d<m ∧ N%2=1 ∧ 0<N ∧ X+bit d-x=(N:ℚ)/2^m ∧
      pc N≤α+1 ∧ hmax x+pc N=m+α+1 ∧ ¬HasLeftRank (α+1) x :=
  cell_operand_of_local_rank_profile profile ha coarse x2 fx grid top height occ lo hi

theorem low_surplus_cell_operand {P : ℚ} {d₀ : ℕ} (profile : CellRankHeightProfile P d₀)
    {α d : ℕ} {X x : ℚ} (ha : α≤3) (coarse : d₀≤d) (x2 : 2≤X)
    (fx : IsFusible X) (grid : EnxLimit.Grid X d) (top : X+bit d≤P)
    (height : hmax X=d+α) (occ : IsFusible x) (lo : X<x) (hi : x<X+bit d) :
    ∃ m N : ℕ, d<m ∧ N%2=1 ∧ 0<N ∧ X+bit d-x=(N:ℚ)/2^m ∧
      pc N≤α+1 ∧ hmax x+pc N=m+α+1 ∧ ¬HasLeftRank (α+1) x :=
  cell_operand_of_rank_profile profile ha coarse x2 fx grid top height occ lo hi

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_word_exact_left_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.low_surplus_cell_word_law

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.low_surplus_cell_roof_rank
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.low_surplus_cell_operand

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.earlier_cell_rank_height_profile

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_word_law_of_rank_profile
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_roof_rank_of_rank_profile
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_operand_of_rank_profile

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_word_law_of_local_rank_profile
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.cell_operand_of_local_rank_profile
