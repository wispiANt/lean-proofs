module
public import EK.Packing
@[expose] public section

open Finset
namespace EK

/-- A weighted counting bound for the lower tail, without division. -/
theorem small_subsets {V : Type*} [DecidableEq V] (B : Finset V) (t a : ℕ) (ha : 1 ≤ a) :
    a^B.card * (B.powerset.filter fun Y => Y.card ≤ t).card ≤ (a+1)^B.card * a^t := by
  induction B using Finset.induction_on generalizing t with
  | empty => simpa [filter_singleton] using Nat.pow_le_pow_right ha (Nat.zero_le t)
  | @insert x B hx ih =>
    rw [card_insert_of_notMem hx]
    cases t with
    | zero =>
      have h : ((insert x B).powerset.filter fun Y => Y.card ≤ 0) ⊆ {∅} := by
        intro Y hy
        simpa using (mem_filter.mp hy).2
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ _) _) (card_le_card h)).trans
        (by simp)
    | succ t =>
      have hs : ((insert x B).powerset.filter (fun Y => Y.card ≤ t+1)) ⊆
          (B.powerset.filter (fun Y => Y.card ≤ t+1)) ∪
          (B.powerset.filter (fun Y => Y.card ≤ t)).image (insert x) := by
        intro Y hy
        obtain ⟨hm,hc⟩ := mem_filter.mp hy
        rw [powerset_insert] at hm
        rcases mem_union.mp hm with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
        obtain ⟨Z,hz,rfl⟩ := mem_image.mp h
        rw [card_insert_of_notMem (show x ∉ Z from fun h => hx (mem_powerset.mp hz h))] at hc
        exact mem_union_right _ (mem_image.mpr ⟨Z,mem_filter.mpr ⟨hz,Nat.le_of_succ_le_succ hc⟩,rfl⟩)
      have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
      refine (Nat.mul_le_mul_left _ hle).trans ?_
      rw [Nat.mul_add,pow_succ a B.card,pow_succ (a+1),Nat.mul_add _ a 1,
          Nat.mul_one,Nat.add_mul]
      apply Nat.add_le_add
      · rw [Nat.mul_right_comm,Nat.mul_right_comm ((a+1)^B.card)]
        exact Nat.mul_le_mul_right _ (ih (t+1))
      · rw [Nat.mul_right_comm,pow_succ a t,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (ih t)

theorem near_one (a n : ℕ) (hn : 2*n ≤ a) (ha : 0 < a) : (a+1)^n ≤ 2*a^n := by
  suffices h : (a+1)^n * (a-n) ≤ a^n * a by
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      _ ≤ (a+1)^n * (2*(a-n)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*((a+1)^n * (a-n)) := by ac_rfl
      _ ≤ _ := by rw [Nat.mul_assoc 2]; exact Nat.mul_le_mul_left _ h
  induction n with
  | zero => simp
  | succ n ih =>
    have he : (a+1)*(a-(n+1)) ≤ (a-n)*a := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a-n),show a-n = a-(n+1)+1 by omega,
          Nat.mul_add,Nat.mul_one]
      omega
    rw [pow_succ,pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ he).trans (by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega)))

theorem small_rate (n : ℕ) :
    (2^30+1)^n ≤ 2^(n/1000000+1) * (2^30)^n := by
  have h := Nat.pow_le_pow_left (near_one (2^30) 1000000 (by decide) (by decide)) (n/1000000)
  rw [Nat.mul_pow,← pow_mul,← pow_mul] at h
  have g := near_one (2^30) (n%1000000) (by omega) (by decide)
  have e := Nat.mul_le_mul h g
  rw [← pow_add,Nat.mul_mul_mul_comm,← pow_add,← pow_succ,Nat.div_add_mod] at e
  exact e

theorem tiny_count {V : Type} [DecidableEq V] (B : Finset V) (r : ℕ)
    (hr : 10000000 ≤ r) (hn : B.card ≤ 2*r) :
    (B.powerset.filter fun Y => 1000000000 * Y.card ≤ B.card).card ≤ 2^(r/100000) := by
  have h := small_subsets B (B.card/1000000000) (2^30) (by decide)
  have he := h.trans (Nat.mul_le_mul_right _ (small_rate B.card))
  rw [Nat.mul_comm (2^(B.card/1000000+1)),Nat.mul_assoc,← pow_mul 2 30 (B.card/1000000000),← pow_add] at he
  apply le_trans _ ((Nat.le_of_mul_le_mul_left he (Nat.pow_pos (by decide))).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))
  apply card_le_card
  intro X hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(Nat.le_div_iff_mul_le (by decide)).mpr
    (by rw [Nat.mul_comm]; exact (mem_filter.mp hx).2)⟩

end EK
