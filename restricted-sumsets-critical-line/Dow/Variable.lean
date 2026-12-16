module

public import Dow.Mask
public import Dow.Count
public import Dow.Selection
public import Dow.Transport
public import Dow.Small

@[expose] public section

/-! A masked version of the outgoing coloring argument. -/
open Finset
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
  {X Y D : Finset G} {r t : ℕ}

private theorem pack (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y)
    (hr : 0 < r) (ht : 0 < t) (he : ∀ i ∈ D, (fiber X Y i).Nonempty)
    (hsize : 64*r*t + 6*r ≤ #D) :
    r * 2^t ≤ 2 * #X := by
  let E := fiber X Y
  let e := fun i => #(E i)
  have hp (i) (hi : i ∈ D) : 0 < e i := card_pos.mpr (he i hi)
  obtain ⟨P,hP,hc,hmin⟩ := smallest_pool D e (2*r) (by omega)
  obtain ⟨b,hb,hmax⟩ := exists_max_image P e (card_pos.mp (by omega))
  have hX : 0 < #X := (hp b (hP hb)).trans_le (card_le_card (filter_subset ..))
  have hg' : Fintype.card G ≤ #X + #Y + 0 := by omega
  obtain ⟨Q,hQ,hq,a,ha⟩ := anchors (hd.mono (sdiff_subset (t := P))) hg'
    (show 0 < 4*r by omega)
  let S := (D \ P) \ Q
  have hs : S ⊆ D \ P := sdiff_subset
  have hs' := hs.trans (sdiff_subset : D \ P ⊆ D)
  have hn : 64*r*t ≤ #S := by
    unfold S
    rw [card_sdiff_of_subset hQ, card_sdiff_of_subset hP]
    omega
  let v := fun j => j - a j
  have diag (i) (hi : i ∈ S) : 3 * #(E i) ≤ 4 * loss (E i) (v i) := by
    have h : 4 * (e i - loss (E i) (v i)) ≤ e i := by
      apply Nat.le_of_mul_le_mul_left _ hr
      rw [← mul_assoc, mul_comm r 4]
      exact (ha i hi).2.2.1.trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    change 3 * e i ≤ _
    omega
  obtain ⟨c,hcol⟩ := weighted_colors S (fun i j => 4 * loss (E i) (v j)) e
      (show 0 < 16*r by omega) (by
    intro j hj
    rw [← mul_sum]
    have h : ∑ i ∈ S.erase j, loss (E i) (v j) ≤ (4*r-2)*e j := by
      simpa using (ha j hj).2.2.2
    have h' := Nat.mul_lt_mul_of_pos_right (show 4*r-2 < 4*r by omega) (hp j (hs' hj))
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (h.trans_lt h') (by decide : 0 < 4)) (by ring))
  let w := fun i => ∑ u ∈ P, loss (E i) (u - b)
  have hw : ∑ i ∈ S, w i ≤ (#P * e b) * (4*r) := by
    unfold w
    rw [sum_comm, mul_assoc, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro u hu
    have hnP (x) (hx : x ∈ P) : x ∉ S := fun h => (mem_sdiff.mp (hs h)).2 hx
    have h := transport hd hg' (hP hu) (hP hb) hs' (hnP _ hu) (hnP _ hb)
    calc
      _ ≤ _ := h
      _ ≤ (2*r) * (e b + e b) + 2*r*0 := Nat.add_le_add
        (Nat.mul_le_mul (Nat.sub_le ..) (Nat.add_le_add (hmax u hu) le_rfl)) le_rfl
      _ = _ := by ring
  obtain ⟨T,hT,htc,hmono,het,hwt⟩ := select_light hX
    (Nat.mul_pos (show 0 < #P by omega) (hp b (hP hb))) (hd.mono hs').sum_le hw hn c hr
  let W := fun u => ∑ i ∈ T, loss (E i) (u-b)
  let A := P.filter fun u => 4 * W u ≤ e b
  have hA : r ≤ #A := by
    have hsum : 4 * (∑ u ∈ P, W u) ≤ e b * r := by
      unfold W
      rw [sum_comm]
      rw [hc] at hwt
      change 4 * (∑ i ∈ T, w i) ≤ _
      linarith
    have hbad : #(P.filter fun u => ¬ 4 * W u ≤ e b) ≤ r := by
      let U := P.filter fun u => ¬ 4 * W u ≤ e b
      apply Nat.le_of_mul_le_mul_right _ (hp b (hP hb))
      calc
        _ = ∑ _ ∈ U, e b := by simp [U]
        _ ≤ ∑ u ∈ U, 4 * W u := sum_le_sum fun u hu => le_of_not_ge (mem_filter.mp hu).2
        _ ≤ ∑ u ∈ P, 4 * W u := sum_le_sum_of_subset (filter_subset ..)
        _ ≤ _ := by rw [← mul_sum, mul_comm r]; exact hsum
    have := card_filter_add_card_filter_not (s := P) (fun u => 4 * W u ≤ e b)
    unfold A
    omega
  let M := A.image (fun u => u-b)
  have hM : r ≤ #M := by
    unfold M
    rwa [card_image_of_injective _ sub_left_injective]
  have hmin' (i) (hi : i ∈ T) : e b ≤ e i := hmin i (hs (hT hi)) b hb
  rw [← htc]
  refine (Nat.mul_le_mul_right _ hM).trans (masked_bound v E M T X (card_pos.mp hX)
    (fun i hi => diag i (hT hi)) ?_ ?_ ?_)
  · intro i hi z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact (Nat.mul_le_mul_left _ (single_le_sum (f := fun j => loss (E j) (u-b))
      (fun _ _ => Nat.zero_le _) hi)).trans ((mem_filter.mp hu).2.trans (hmin' i hi))
  · intro U hu hne
    obtain ⟨i,hi,hh⟩ := hcol U (hu.trans hT) hne
      (fun i hi j hj => hmono i (hu hi) j (hu hj))
    rw [← mul_sum] at hh
    exact ⟨i,hi,hh⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj⟩ := card_pos.mp (htc.symm ▸ ht : 0 < #T)
    have hbj : e b ≤ ∑ i ∈ T, e i :=
      (hmin' j hj).trans (single_le_sum (fun _ _ => Nat.zero_le _) hj)
    have hu' : loss X (u-b) ≤ 2 * e b := by
      have h : loss X (u-b) ≤ e u + e b + 0 := loss_sub hg' _ _
      have := hmax u (mem_filter.mp hu).1
      omega
    have hv : ∑ i ∈ T, loss X (v i) ≤ 2 * ∑ i ∈ T, e i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h : loss X (v i) ≤ e i + e (a i) + 0 := loss_sub hg' _ _
      have hh : e (a i) ≤ e i := (ha i (hT hi)).2.1
      omega
    change 8 * (∑ i ∈ T, e i) ≤ #X at het
    omega

open scoped Pointwise

omit [Fintype G] in
theorem Degree.swap (hd : Degree X Y D r) : Degree Y X (-D) r := by
  constructor
  · intro y hy
    refine le_trans (card_le_card_of_injOn (fun i => -i) ?_ neg_injective.injOn) (hd.col y hy)
    intro i hi
    simpa [sub_eq_add_neg] using hi
  · intro x hx
    refine le_trans (card_le_card_of_injOn (fun i => -i) ?_ neg_injective.injOn) (hd.row x hx)
    intro i hi
    simpa using hi

omit [Fintype G] in
theorem represented_swap (he : ∀ i ∈ D, (fiber X Y i).Nonempty) :
    ∀ i ∈ -D, (fiber Y X i).Nonempty := by
  intro i hi
  obtain ⟨x,hx⟩ := he (-i) (by simpa using hi)
  simp only [mem_fiber, sub_neg_eq_add] at hx
  exact ⟨x+i,mem_fiber.mpr ⟨hx.2,by simpa using hx.1⟩⟩

theorem represented_degree_bound (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y)
    (hr : 0 < r) (he : ∀ i ∈ D, (fiber X Y i).Nonempty) :
    #D ≤ 64*r*(Nat.log 2 (2*min #X #Y / r) + 1) + 6*r := by
  by_contra! h
  let t := Nat.log 2 (2*min #X #Y / r) + 1
  have hle : 64*r*t + 6*r ≤ #D := h.le
  have hx := pack hd hg hr (Nat.succ_pos _) he hle
  have hy := pack hd.swap (by omega) hr (Nat.succ_pos _) (represented_swap he)
    (by simpa using hle : 64*r*t + 6*r ≤ #(-D))
  have hpow : 2^t ≤ 2*min #X #Y / r := by
    rw [Nat.le_div_iff_mul_le hr, mul_comm]
    rw [mul_min]; exact le_min hx hy
  exact (Nat.lt_pow_of_log_lt (by decide : 1 < 2) (Nat.lt_succ_self _)).not_ge hpow

theorem represented_large_degree (hd : Degree X Y D r) (hg : Fintype.card G ≤ #X + #Y)
    (hr : min #X #Y ≤ r) (he : ∀ i ∈ D, (fiber X Y i).Nonempty) :
    #D ≤ 5*r := by
  rcases min_le_iff.mp hr with h|h
  · have := represented_small_labels hd hg (fun i _ => (card_le_card (filter_subset ..)).trans h) he
    omega
  · have := represented_small_labels hd.swap (by omega)
      (fun i _ => (card_le_card (filter_subset ..)).trans h) (represented_swap he)
    rw [card_neg] at this
    omega
end Dow
