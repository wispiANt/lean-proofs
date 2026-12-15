module

public import Fusible.SaturatedGrid
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Sort

@[expose] public section

namespace FusibleNumber.TheoremC.HeightBridge.EB
open GapA2 Cell EnxLimit Freeze
open Theorem6 (bit bit_pos Digits Ordered Point Word endBit value)
noncomputable section

private theorem point_height {k : ℕ} {r : Word} (digits : Digits (k::r))
    (short : (k::r).length≤k+1) :
    IsFusible (Point 1 (k::r)) ∧ ¬IsSucc (Point 1 (k::r)) ∧
      hmax (Point 1 (k::r)) =
        if (k::r).length=1 then 2*endBit (k::r)+2
        else endBit (k::r)+k+2-(k::r).length := by
  have laws := Theorem6.level_one_height digits
  have f := laws.1.mpr (by omega)
  exact ⟨f,(laws.2.1.mpr short).2.2,laws.2.2 f⟩

private def sortedTail (s : Finset ℕ) : Word := s.toList.mergeSort

private theorem tail_ordered (s : Finset ℕ) : Ordered (sortedTail s) := by
  have p : List.Pairwise (· ≤ ·) (sortedTail s) :=
    List.pairwise_mergeSort' (· ≤ ·) s.toList
  have n : List.Pairwise (· ≠ ·) (sortedTail s) :=
    (List.mergeSort_perm _ _).nodup_iff.mpr s.nodup_toList
  exact (p.and n).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem mem_sortedTail (s : Finset ℕ) (j : ℕ) : j∈sortedTail s ↔ j∈s := by
  simp [sortedTail]

private theorem sortedTail_length (s : Finset ℕ) : (sortedTail s).length=s.card := by
  simp [sortedTail]

private theorem sortedTail_toFinset (s : Finset ℕ) : (sortedTail s).toFinset=s := by
  ext j
  simpa using mem_sortedTail s j

private theorem marked_words {a M : ℕ} (a1 : 0<a) (aM : a≤M)
    {y : ℚ} (top : (2:ℚ)-bit a≤y) :
    ∃ marks : Finset ℚ, marks.card=(M-a).choose a ∧
      ∀ x∈marks, IsFusible x ∧ ¬IsSucc x ∧ 1<x ∧ x≤y ∧ EnxLimit.Grid x M := by
  classical
  let choices := (Finset.Ioc a M).powersetCard a
  let encode := fun s : Finset ℕ => Point 1 (a::(sortedTail s))
  have bounds : ∀ s∈choices, ∀ j∈(sortedTail s), a<j ∧ j≤M := by
    intro s hs j hj
    exact Finset.mem_Ioc.mp ((Finset.mem_powersetCard.mp hs).1 ((mem_sortedTail s j).mp hj))
  have digits : ∀ s∈choices, Digits (a::(sortedTail s)) := by
    intro s hs
    refine ⟨List.pairwise_cons.mpr ⟨fun j hj => (bounds s hs j hj).1,tail_ordered s⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact a1
    · exact a1.trans (bounds s hs j mem).1
  have injective : Set.InjOn encode choices := by
    intro s hs t ht eq
    have values : value (a::(sortedTail s))=value (a::(sortedTail t)) := by
      dsimp only [encode,Point] at eq
      linarith
    have same := Theorem6.value_injective (digits s hs).1 (digits t ht).1 values
    have tails : (sortedTail s)=(sortedTail t) := (List.cons.inj same).2
    simpa only [sortedTail_toFinset] using congrArg List.toFinset tails
  refine ⟨choices.image encode,?_,?_⟩
  · rw [Finset.card_image_iff.mpr injective,Finset.card_powersetCard,Nat.card_Ioc]
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
    have wd := digits s hs
    have length : (a::(sortedTail s)).length≤a+1 := by
      rw [List.length_cons,sortedTail_length,(Finset.mem_powersetCard.mp hs).2]
    have height := point_height wd length
    have low : 1<encode s := by
      have h := Theorem6.value_lt wd.1 wd.2
      norm_num [bit] at h
      dsimp only [encode,Point]
      norm_num
      linarith
    have high : encode s≤y := by
      have h := Theorem6.value_nonneg (sortedTail s)
      dsimp only [encode,Point]
      rw [Theorem6.value_cons]
      rw [show ((1:ℕ):ℚ)+1=2 by norm_num]
      linarith
    have gd : EnxLimit.Grid (value (a::(sortedTail s))) M := Theorem6.value_grid (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|mem
      · exact aM
      · exact (bounds s hs j mem).2)
    have gTwo : EnxLimit.Grid (2:ℚ) M :=
      gUp (n:=0) ⟨2,by norm_num⟩ (Nat.zero_le M)
    refine ⟨height.1,height.2.1,low,high,?_⟩
    convert gSub gTwo gd using 1
    unfold encode Point
    norm_num

private theorem prepend_limit {y : ℚ} {w : Word} {p d j l : ℕ}
    (f : IsFusible (Point 1 w)) (ns : ¬IsSucc (Point 1 w))
    (h : hmax (Point 1 w)+1=p) (lo : 1≤y)
    (eq : y=Point 1 (w++[p])) (tail : CellItinerary 2 y 0 d j l) :
    CellItinerary 2 (Point 1 w) 0 (d+1) j (l+1) := by
  have e : y=Point 1 w-bit (hmax (Point 1 w)+0+1) := by
    rw [eq,Nat.add_zero,h]
    unfold Point
    rw [Theorem6.value_append]
    simp [value]
    ring
  exact .lim f ns (by rw [←e]; norm_num; exact lo) (e ▸ tail)

/-- Four limit steps enlarge the base grid to exponent `6*k+1`.
The rest of the itinerary visits a binomial number of distinct limits
that share the leading digit `k-1`. -/
theorem binomial_limit_itinerary {k : ℕ} (hk : 4≤k) :
    ∃ d j l, CellItinerary 2 (Dp 2 k) 0 d j l ∧ (5*k+2).choose (k-1)≤l := by
  let a := 2*k+3
  let b := 3*k+4
  let c := 4*k+4
  let e := 5*k+3
  have ab : a<b := by dsimp [a,b]; omega
  have bc : b<c := by dsimp [b,c]; omega
  have ce : c<e := by dsimp [c,e]; omega
  have ka : k<a := by dsimp [a]; omega
  have d0 : Digits [k] := by simp [Digits,Ordered]; omega
  have d1 : Digits [k,a] := by simp [Digits,Ordered,List.pairwise_cons]; omega
  have d2 : Digits [k,a,b] := by simp [Digits,Ordered,List.pairwise_cons]; omega
  have d3 : Digits [k,a,b,c] := by simp [Digits,Ordered,List.pairwise_cons]; omega
  have d4 : Digits [k,a,b,c,e] := by simp [Digits,Ordered,List.pairwise_cons]; omega
  have h0 := point_height d0 (by simp)
  have h1 := point_height d1 (by simp; omega)
  have h2 := point_height d2 (by simp; omega)
  have h3 := point_height d3 (by simp; omega)
  have h4 := point_height d4 (by simp; omega)
  have p0 : hmax (Point 1 [k])+1=a := by simp [endBit,a] at h0 ⊢; omega
  have p1 : hmax (Point 1 [k,a])+1=b := by simp [endBit,a,b] at h1 ⊢; omega
  have p2 : hmax (Point 1 [k,a,b])+1=c := by simp [endBit,b,c] at h2 ⊢; omega
  have p3 : hmax (Point 1 [k,a,b,c])+1=e := by simp [endBit,c,e] at h3 ⊢; omega
  have M : hmax (Point 1 [k,a,b,c,e])+1=6*k+1 := by
    simp [endBit,e] at h4 ⊢
    omega
  have low {w : Word} (wd : Digits w) : 1≤Point 1 w := by
    have h := Theorem6.value_lt wd.1 wd.2
    norm_num [bit] at h
    dsimp only [Point]
    norm_num
    linarith
  have top : (2:ℚ)-bit (k-1) ≤ Point 1 [k,a,b,c,e] := by
    have h := Theorem6.value_lt d4.1 (k:=k-1) (by simp; omega)
    unfold Point
    rw [show ((1:ℕ):ℚ)+1=2 by norm_num]
    linarith
  obtain ⟨marks,card,ok⟩ := marked_words (a:=k-1) (M:=6*k+1) (by omega) (by omega) top
  obtain ⟨d,j,l,tail⟩ := counted_itinerary (C:=2) (by decide) h4.1
    (by norm_num; exact low d4) 0
  have visits := marked_limit_count (by decide : 1≤2) tail marks (by
    intro x hx
    rw [Nat.add_zero,M]
    norm_num
    exact ok x hx)
  rw [card,show 6*k+1-(k-1)=5*k+2 by omega] at visits
  have t3 := prepend_limit h3.1 h3.2.1 p3 (low d4) rfl tail
  have t2 := prepend_limit h2.1 h2.2.1 p2 (low d3) rfl t3
  have t1 := prepend_limit h1.1 h1.2.1 p1 (low d2) rfl t2
  have t0 := prepend_limit h0.1 h0.2.1 p0 (low d1) rfl t1
  have ep : Point 1 [k]=Dp 2 k := by norm_num [Point,value,Dp,bit]
  rw [ep] at t0
  exact ⟨_,_,_,t0,by omega⟩

/-- The higher pure grade pays for every marked limit of the lower one,
with multiplicity at least `k+4` from the erasure index lead. -/
theorem pure_binomial_separation {P : ℚ} (ih : IH P) {k : ℕ} (hk : 4≤k)
    (below : Dp 3 (k+1)<P) :
    hmax (Dp 3 k)+(k+4)*(5*k+2).choose (k-1)≤hmax (Dp 3 (k+1)) := by
  let a := Dp 2 k
  let b := Dp 2 (k+1)
  have fb : IsFusible b := dp_fusible (by decide) _
  have ag : (1:ℚ)<a := by
    have h := Theorem6.bit_lt (show 0<k by omega)
    rw [show bit 0=(1:ℚ) by norm_num [bit]] at h
    change (1:ℚ)<2-bit k
    linarith
  have ba : b-bit (k+1)=a := by unfold a b Dp bit; ring
  have bg : (1:ℚ)<b := by linarith [bit_pos (k+1)]
  have hb : hmax b=2*(k+1)+2 := lemmaH_pow (k+1)
  have gb : EnxLimit.Grid b (k+1) :=
    gSub (gUp (n:=0) ⟨2,by norm_num⟩ (Nat.zero_le _)) (gPow _ _ le_rfl)
  have bn : ¬IsSucc b := RunLow32.not_succ_of_grid (q:=hmax b-1) (by omega) (gUp gb (by omega))
  obtain ⟨d,j,l,walk,marks⟩ := binomial_limit_itinerary hk
  obtain ⟨u,m,_,trace,_,grade,_⟩ := counted_cell_erasure fb (by linarith) 0 (k+1)
    gb (by omega) (fun h => (bn h).elim)
  rw [ba] at trace
  have mlow : k+4≤m := by omega
  obtain ⟨D,J,copy,clock,land⟩ := counted_cell_sync (by decide : 1≤2) walk m
  simp only [Nat.zero_add] at copy
  have high := (trace.lower (show (2:ℚ)≤a+1 by linarith)).drop copy
  have aEq : cellR a 0 = Dp 3 k := by unfold a cellR Dp; norm_num; ring
  have bEq : cellR b 0 = Dp 3 (k+1) := by unfold b cellR Dp; norm_num; ring
  rw [bEq] at high
  have short := walk.to_drop (by decide : 1≤2)
  rw [aEq] at short
  have adj : Dp 3 k<Dp 3 (k+1) := by
    have le : bit (k+1)<bit k := Theorem6.bit_lt (Nat.lt_succ_self k)
    change (3:ℚ)-bit k<3-bit (k+1)
    linarith
  have highPrice := (priceC (by norm_num : (1:ℚ)≤2) high ih
    (dp_fusible (by decide) _) below).2
  have lowPrice := (priceC (by norm_num : (1:ℚ)≤2) short ih
    (dp_fusible (by decide) _) (adj.trans below)).2
  have larger : hmax (Dp 2 j)≤hmax (Dp 2 J) := by
    rcases (show j≤J by omega).eq_or_lt with eq | lt
    · rw [eq]
    · exact (hmax_dp_strict (by decide : 1≤2) lt).le
  have gain := Nat.mul_le_mul mlow marks
  omega

private theorem below_first_parent {k : ℕ} : Dp 3 k < (3073/1024:ℚ) := by
  change (3:ℚ)-bit k < 3073/1024
  linarith [bit_pos k]

private theorem first_band_ih : IH (3073/1024:ℚ) :=
  fun t ft lt => good_first_band ⟨t,ft⟩ lt

theorem height_three_large_lower_bound : 4087947435≤hmax (3:ℚ) := by
  have h := pure_binomial_separation first_band_ih (k:=9) (by decide) below_first_parent
  have num : (9+4)*(5*9+2).choose (9-1)=4087947435 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  change hmax (Dp 3 9)+(9+4)*(5*9+2).choose (9-1)≤hmax (Dp 3 10) at h
  rw [num] at h
  rw [height_three_from_left]
  omega

theorem first_reference_large_lower_bound : 55595003035≤hmax (6145/2048:ℚ) := by
  have h := pure_binomial_separation first_band_ih (k:=10) (by decide) below_first_parent
  have num : (10+4)*(5*10+2).choose (10-1)=51507055600 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  change hmax (Dp 3 10)+(10+4)*(5*10+2).choose (10-1)≤hmax (Dp 3 11) at h
  rw [num] at h
  have low := height_three_large_lower_bound
  rw [height_three_from_left] at low
  rw [first_ref_height]
  omega

/-- The unconditional membership law on an unbounded range of values,
at the certified numerical grid precision. -/
theorem conj_7_1_large_grid {x y q : ℚ} {n : ℕ} (iv : InIv x y q n)
    (fq : IsFusible q) (grid : EnxLimit.Grid q 55595003037) :
    IsFusible (partner x y q n) :=
  conj_7_1_first_reference_grid iv fq grid (by have := first_reference_large_lower_bound; omega)

end
end FusibleNumber.TheoremC.HeightBridge.EB

#print axioms FusibleNumber.TheoremC.HeightBridge.EB.height_three_large_lower_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.first_reference_large_lower_bound
#print axioms FusibleNumber.TheoremC.HeightBridge.EB.conj_7_1_large_grid
