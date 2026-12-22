module

public import Many.Fibers

@[expose] public section

open Finset EMC ThreeWise.General
namespace EF.Tail
variable {n k r t b s m : ℕ} {G : Family n} {U Y A H : PointSet n}

theorem strip (hs : Right G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (hm : t+r*k = m) (hn : m ≤ n) (br : b < r)
    (hy : Y ⊆ (front n m)ᶜ) (nw : Y ∉ walk (front n m)ᶜ (r-b) b)
    (ha : A ∈ (front n m).powersetCard k ∩ fiber G (front n m) Y)
    (hh : H ∈ (front n m).powersetCard (k+s) ∩ G) (sp : 0 < s) :
    ∃ z < m, m-z + b*s ≤ (r-b)*(A \ front n z).card + b*(H \ front n z).card := by
  obtain ⟨asub,ac⟩ := mem_powersetCard.mp (mem_inter.mp ha).1
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp (mem_inter.mp hh).1
  have hg := (mem_filter.mp (mem_inter.mp ha).2).2
  rw [inter_eq_left.mpr asub] at hg
  obtain ⟨z,hz,h⟩ := mixed_prefix hs hb (by omega) hg (mem_inter.mp hh).2
    (Nat.sub_le r b)
  rw [Nat.sub_sub_self br.le] at h
  have e : r*k = (r-b)*k + b*k := by rw [← Nat.add_mul,Nat.sub_add_cancel br.le]
  by_cases l : m ≤ z
  · obtain ⟨i,j⟩ := join_parts asub hy
    rw [seg l,i,j,ac,inter_eq_left.mpr (hsub.trans (front_mono l)),hc,Nat.mul_add,Nat.mul_add] at h
    have tc := tail_card l hz
    have bs := Nat.le_mul_of_pos_right b sp
    exact False.elim (nw (mem_walk.mpr ⟨hy,z,hz,by omega⟩))
  have le := Nat.mul_le_mul_left (r-b)
    (card_le_card (inter_subset_inter subset_union_left (Subset.refl (front n z)) :
      A ∩ front n z ⊆ (A ∪ Y) ∩ front n z))
  have x := congrArg ((r-b)*·) (card_inter_add_card_sdiff A (front n z))
  have y := congrArg (b*·) (card_inter_add_card_sdiff H (front n z))
  rw [Nat.mul_add,ac] at x
  rw [Nat.mul_add,hc,Nat.mul_add] at y
  exact ⟨z,by omega,by omega⟩

theorem fit_strip {d z : ℕ} (hz : z ≤ n) (fit : fits U d A) :
    d*(A \ front n z).card ≤ (U \ front n z).card := by
  rw [front_eq hz,sdiff_eq_inter_compl,sdiff_eq_inter_compl,compl_compl]
  exact fit _ (by omega)

def band (n m b d : ℕ) := front n m \ front n (m-3*b*d/2)

theorem crowded (hs : Right G) (hd : Downward G) (hb : UnionBound (n-t) (fun _ : Fin r => G))
    (hm : t+r*k = m) (hn : m ≤ n) (br : b < r) (large : 19*r*k < m)
    (hy : Y ⊆ (front n m)ᶜ) (nw : Y ∉ walk (front n m)ᶜ (r-b) b)
    (low : loss G (front n m) k Y < 84/100)
    (hh : H ∈ (front n m).powersetCard (k+s) ∩ G) (sp : 0 < s) :
    ∃ d ∈ Icc 1 k, s+d ≤ (H ∩ band n m b d).card := by
  have aux : ∃ A ∈ (front n m).powersetCard k ∩ fiber G (front n m) Y,
      fits (front n m) (3*r) A := by
    by_contra! e
    have h := density_loss (fiber_right hs hd hy) (by rw [front_card hn];omega)
      (by rw [front_card hn]; nlinarith) e
    rw [front_card hn,Nat.cast_mul,Nat.cast_ofNat] at h
    unfold loss at low
    have j : 19*(r:ℝ)*k < m := by exact_mod_cast large
    change avg ((front n m).powersetCard k) _ * _ ≤ _ at h
    nlinarith
  obtain ⟨A,ha,fit⟩ := aux
  obtain ⟨z,hz,h⟩ := strip hs hb hm hn br hy nw ha hh sp
  have i := fit_strip (hz.le.trans hn) fit
  rw [card_sdiff_of_subset (front_mono hz.le),front_card hn,front_card (hz.le.trans hn),
    Nat.mul_assoc] at i
  have j := Nat.mul_le_mul_right (A \ front n z).card (Nat.sub_le r b)
  let d := (H \ front n z).card - s
  have v : 2*(m-z) ≤ 3*b*d := by
    unfold d
    rw [Nat.mul_assoc,Nat.mul_sub b]
    omega
  have dc : (H \ front n z).card ≤ k+s :=
    (card_le_card sdiff_subset).trans (mem_powersetCard.mp (mem_inter.mp hh).1).2.le
  have dp : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < 3*b*d)
  refine ⟨d,mem_Icc.mpr ⟨dp,by unfold d;omega⟩,?_⟩
  have inc : front n (m-3*b*d/2) ⊆ front n z := front_mono (by omega)
  have sub := (mem_powersetCard.mp (mem_inter.mp hh).1).1
  refine le_trans (by unfold d at *;omega : s+d ≤ (H \ front n z).card) (card_le_card ?_)
  exact fun x hx => mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_sdiff.mpr
    ⟨sub (mem_sdiff.mp hx).1,fun a => (mem_sdiff.mp hx).2 (inc a)⟩⟩
end EF.Tail
