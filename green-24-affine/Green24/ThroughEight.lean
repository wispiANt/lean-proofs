module

public import Green24.Eight
public import Green24.Seven

@[expose] public section

namespace Green24

def rowCredit (a b c : Nat) := a*a + bonus a b c - (a + H (a-b) + H (a-c))

private theorem credit7 : ∀ a b c : Fin 6, a.val+b.val+c.val = 7 →
    rowCredit a b c + rowCredit b c a + rowCredit c a b ≤ 10 := by decide +kernel

private theorem sparse7 : ∀ a b c : Fin 8, a.val+b.val+c.val = 7 →
    (6 ≤ a.val ∨ 6 ≤ b.val ∨ 6 ≤ c.val) →
    overlap a b c ≤ 1 ∧ Z a b c ≤ 6 := by decide +kernel

theorem copies_credit {B : List Int} (nb : B.Nodup) (st : StrengthenedBelow B.length)
    (r : ∀ i : Int, 0 ≤ i → i ≤ 2 → size B i < B.length) :
    let a := size B 0
    let b := size B 1
    let c := size B 2
    (copies B).length ≤ rowCredit a b c + rowCredit b c a + rowCredit c a b := by
  have v : ∀ q ∈ copies B, Valid B q := by
    intro q h
    obtain ⟨hq,e⟩ := List.mem_filter.mp h
    obtain ⟨⟨x,y⟩,a,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,w⟩ := (mem_square _ _).mp a
    obtain ⟨ne,t⟩ := of_decide_eq_true e
    exact ⟨ne,u,by dsimp; rw [show x+(y-x) = y by omega]; exact w,t⟩
  have nc : (copies B).Nodup := by
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (square_nd B nb).imp fun {a b} ne eq => by
      simp at eq
      exact ne (Prod.ext eq.1 (by omega))
  have cap (i j k : Int)
      (cyc : (i,j,k) = (0,1,2) ∨ (i,j,k) = (1,2,0) ∨ (i,j,k) = (2,0,1)) :
      (row Prod.fst i (copies B)).length ≤ rowCredit (size B i) (size B j) (size B k) := by
    have e : 0 ≤ i ∧ i ≤ 2 := by simp only [Prod.mk.injEq] at cyc; omega
    have h := outside_of_strengthened st B rfl nb i j k cyc (r i e.1 e.2)
      (row Prod.fst i (copies B)) (nc.filter _)
      (fun q h => ⟨v q (in_row.mp h).1,(in_row.mp h).2⟩)
    unfold RowBound at h
    unfold rowCredit
    omega
  rw [← rows Prod.fst (copies B)]
  exact Nat.add_le_add (Nat.add_le_add (cap 0 1 2 (by decide)) (cap 1 2 0 (by decide)))
    (cap 2 0 1 (by decide))

theorem sparse_price {x w : Nat} (h : x ≤ w) (z : x ≤ 6) (p : 0 < w) :
    x + H (7-w) ≤ 15 := by
  have : H (7-w) ≤ H 6 := hmono (by omega)
  by_cases a : w ≤ 3
  · rw [show H 6 = 12 by rfl] at this; omega
  · have : H (7-w) ≤ 5 := hmono (show 7-w ≤ 4 by omega)
    omega

theorem split7 (proof : profiles 7 (orderedTest 7) = true) : SplitStep 7 := by
  intro st B U V P D len split _ _
  obtain ⟨p,ne,le⟩ := choose_parity split
  have sum : size B 0 + size B 1 + size B 2 = 7 := (rows id B).trans len
  have stB : StrengthenedBelow B.length := by rw [len]; exact st
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  by_cases big : 6 ≤ size B 0 ∨ 6 ≤ size B 1 ∨ 6 ≤ size B 2
  · have sparse := sparse7 ⟨size B 0,by omega⟩ ⟨size B 1,by omega⟩
      ⟨size B 2,by omega⟩ sum big
    change Match B ≤ 1 ∧ Total B ≤ 6 at sparse
    have aux {e : Int} (he : e=1 ∨ e=2) {W : List Int}
        (toW : ∀ q ∈ Slice P e, weight q ∈ W) :
        cnt P e + H (7-W.length) ≤ 16 ∧
        (0 < W.length → cnt P e + H (7-W.length) ≤ 15) := by
      obtain ⟨a,b⟩ := D.outside_cap he toW
      have h := Nat.mul_le_mul_right W.length sparse.1
      rw [Nat.one_mul] at h
      by_cases pos : 0 < W.length
      · have := sparse_price (Nat.le_trans b h) (Nat.le_trans a sparse.2) pos
        omega
      · have e0 : W.length = 0 := by omega
        rw [e0,show H (7-0) = 16 by rfl]
        omega
    have := aux (.inl rfl) (W := U) (fun _ => D.first)
    have := aux (.inr rfl) (W := V) (fun _ => D.second)
    have i := D.internal stB
    rw [len,show K 7 = 18 by rfl] at i
    have := D.nonempty
    unfold Budget
    omega
  have credit := credit7 ⟨size B 0,by omega⟩ ⟨size B 1,by omega⟩
      ⟨size B 2,by omega⟩ sum
  have small := copies_credit D.nb stB (by
    intro i lo hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> omega)
  have q := Nat.le_trans small credit
  have bound := D.diagonal
  have i : cnt P 0 ≤ H 7 + 1 := by rw [show H 7 = 16 by rfl]; omega
  have hs := sorted_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
  unfold test at hs
  rw [if_neg (by rw [profile_sum]; omega)] at hs
  have limit := of_decide_eq_true hs
  obtain ⟨t,a,b⟩ := D.profile_caps p
  have z := total_le B
  rw [len] at z
  have x := score_ok (Nat.le_trans (D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)).1 z) a
  have y := score_ok (Nat.le_trans (D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)).1 z) b
  simp only [cell_mass,negs,List.length_map] at x y
  have l := Nat.le_min.mpr (And.intro i t)
  unfold Budget
  omega

theorem base_eight : StrengthenedBelow 8 :=
  next_size (by decide : 4 ≤ 7) base_seven (split7 test7)

theorem maximum_eight (n : Nat) (hn : 1 ≤ n) (h : n ≤ 8) : Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_eight) hn

end Green24
