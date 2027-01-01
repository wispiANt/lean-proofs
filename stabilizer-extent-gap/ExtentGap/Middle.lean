module
public import ExtentGap.Increment
public import ExtentGap.Basic
noncomputable section
public section
open Classical Finset
namespace ExtentGap
variable {ι : Type} [Fintype ι] {k m a b p d u : ℕ}

/-- Charge one unit to the rank budget for every large increment. -/
private theorem middle_budget (S : ∀ j : ℕ, Finset (ι → Bits j))
    (ht : Fintype.card ι = 2*m) (hm : 10^20 ≤ m) (hbk : b ≤ k)
    (hp : p = m/10^9) (hd : d = m/(10^9*(k+1))) (hu : u = m/10^13)
    (hs : ∀ j, a ≤ j → j ≤ b → ∀ X ∈ S j, balanced X ∧ m ≤ qr X + u ∧
      qr X ≤ m + u ∧ ¬ Crowded p d X ∧ ¬ SparseRows m X)
    (hc : ∀ j, a ≤ j → j < b → ∀ X ∈ S (j+1), cut X ∈ S j)
    (j : ℕ) (ha : a ≤ j) (hb : j ≤ b) (z : ℕ) :
    ((S j).filter fun X => qr X + u ≤ m + z*(d+1) + d).card ≤
      2^((j-a)*(m-m/10^7+1) + z*(u+m/10^7)) * (S a).card := by
  let T := fun j z => (S j).filter fun X => qr X + u ≤ m + z*(d+1) + d
  let E := fun (j z : ℕ) => (j-a)*(m-m/10^7+1) + z*(u+m/10^7)
  change (T j z).card ≤ 2^(E j z) * (S a).card
  induction j, ha using Nat.le_induction generalizing z with
  | base =>
    exact (card_filter_le _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  | succ j hj ih =>
    have hb' : j < b := hb
    have hh := hs (j+1) (by omega) hb
    have hbefore := hs j hj hb'.le
    have hd' : 10^9*(j+1)*d ≤ m := by
      apply (Nat.mul_le_mul_right d (Nat.mul_le_mul_left (10^9)
        (show j+1 ≤ k+1 by omega))).trans
      rw [hd]
      exact Nat.mul_div_le _ _
    let cost := 2^(m-m/10^7) * (2^(E j z) * (S a).card)
    suffices (T (j+1) z).card ≤ cost + cost by
      have he : E (j+1) z = m - m/10^7 + E j z + 1 := by
        unfold E
        rw [show j+1-a = j-a+1 by omega, Nat.succ_mul]
        omega
      rw [← two_mul] at this
      rw [he,pow_succ',pow_add,mul_assoc,mul_assoc]
      exact this
    apply by_cases_count _ (fun Y => qr Y ≤ qr (cut Y) + d)
    · let A := (T (j+1) z).filter fun Y => qr Y ≤ qr (cut Y) + d
      apply le_trans _ (Nat.mul_le_mul_left _ (ih hb'.le z))
      apply card_le_mul_card_image_of_maps_to (f := cut)
      · intro Y hy
        obtain ⟨hy,hr⟩ := mem_filter.mp (mem_filter.mp hy).1
        have hle : qr (cut Y) ≤ qr Y := Submodule.finrank_mono (square_cut_le Y)
        exact mem_filter.mpr ⟨hc j hj hb' Y hy, by omega⟩
      · intro X hx
        obtain ⟨_,hlo,hhi,hn,hr⟩ := hbefore X (mem_filter.mp hx).1
        apply le_trans _ (small_increment X ht (by omega) (by omega) (by omega)
          hd' (by omega) (by omega) hn hr)
        apply card_le_card
        intro Y hy
        obtain ⟨hyA,rfl⟩ := mem_filter.mp hy
        obtain ⟨hyT,hinc⟩ := mem_filter.mp hyA
        exact mem_filter.mpr ⟨mem_univ _, (hh Y (mem_filter.mp hyT).1).1,rfl,hinc⟩
    · cases z with
      | zero =>
        have he : ((T (j+1) 0).filter fun Y => ¬ qr Y ≤ qr (cut Y) + d) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro Y hy
          obtain ⟨hy,hinc⟩ := mem_filter.mp hy
          obtain ⟨hy,hq⟩ := mem_filter.mp hy
          have hlo := (hbefore _ (hc j hj hb' Y hy)).2.1
          rw [zero_mul] at hq
          omega
        rw [he,card_empty]
        exact Nat.zero_le _
      | succ z =>
        let A := (T (j+1) (z+1)).filter fun Y => ¬ qr Y ≤ qr (cut Y) + d
        have he : cost = 2^(m+u) * (2^(E j z) * (S a).card) := by
          unfold cost
          rw [← mul_assoc,← mul_assoc,← pow_add,← pow_add]
          have eq : m - m/10^7 + E j (z+1) = m+u + E j z := by
            unfold E
            rw [Nat.succ_mul]
            omega
          rw [eq]
        rw [he]
        apply le_trans _ (Nat.mul_le_mul_left _ (ih hb'.le z))
        apply card_le_mul_card_image_of_maps_to (f := cut)
        · intro Y hy
          obtain ⟨hy,hinc⟩ := mem_filter.mp hy
          obtain ⟨hy,hq⟩ := mem_filter.mp hy
          rw [Nat.succ_mul] at hq
          exact mem_filter.mpr ⟨hc j hj hb' Y hy,by omega⟩
        · intro X hx
          have hlo := (hbefore X (mem_filter.mp hx).1).2.1
          have hbal (Y) (hy : Y ∈ A) := (hh Y (mem_filter.mp (mem_filter.mp hy).1).1).1
          exact next_same A (fun Y hy Z hz =>
            funext fun f => (hbal Y hy f).trans (hbal Z hz f).symm) X (by omega)

private theorem middle_cost (hm : 10^20 ≤ m) (hk : 10^20 ≤ k)
    (hlen : k ≤ 10*(b-a)) (hd : d = m/(10^9*(k+1))) (hu : u = m/10^13) :
    (b-a)*(m-m/10^7+1) + 2*u/(d+1)*(u+m/10^7) ≤ (b-a)*(m-m/10^8) := by
  let z := 2*u/(d+1)
  have hx : m ≤ (d+1)*(10^9*(k+1)) := by
    apply le_of_lt
    exact Nat.lt_mul_of_div_lt (by rw [hd]; omega) (by positivity)
  have hy : z*(d+1) ≤ 2*u := Nat.div_mul_le_self _ _
  have hz : 5000*z ≤ k+1 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    calc
      5000*z*m ≤ 5000*z*((d+1)*(10^9*(k+1))) := Nat.mul_le_mul_left _ hx
      _ = 5000*(z*(d+1))*(10^9*(k+1)) := by ring
      _ ≤ 5000*(2*u)*(10^9*(k+1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)
      _ = (k+1)*(10^13*u) := by ring
      _ ≤ (k+1)*m := Nat.mul_le_mul_left _ (by omega)
  have hstep : 4*(m-m/10^7+1) + (u+m/10^7) ≤ 4*(m-m/10^8) := by omega
  have h₁ := Nat.mul_le_mul_left (b-a) hstep
  have h₂ := Nat.mul_le_mul_right (u+m/10^7) (show 4*z ≤ b-a by omega)
  rw [mul_add, mul_left_comm _ 4, mul_left_comm (b-a) 4] at h₁
  rw [mul_assoc] at h₂
  change _ + z*(u+m/10^7) ≤ _
  omega

/-- Growth over the entire interval of good prefixes, accounting for all
possible positions of large rank increments. -/
theorem middle_count (S : ∀ j : ℕ, Finset (ι → Bits j))
    (ht : Fintype.card ι = 2*m) (hm : 10^20 ≤ m) (hk : 10^20 ≤ k)
    (hab : a ≤ b) (hbk : b ≤ k) (hlen : k ≤ 10*(b-a))
    (hp : p = m/10^9) (hd : d = m/(10^9*(k+1))) (hu : u = m/10^13)
    (hs : ∀ j, a ≤ j → j ≤ b → ∀ X ∈ S j, balanced X ∧ m ≤ qr X + u ∧
      qr X ≤ m + u ∧ ¬ Crowded p d X ∧ ¬ SparseRows m X)
    (hc : ∀ j, a ≤ j → j < b → ∀ X ∈ S (j+1), cut X ∈ S j) :
    (S b).card ≤ 2^((b-a)*(m-m/10^8)) * (S a).card := by
  have h := middle_budget S ht hm hbk hp hd hu hs hc b hab le_rfl (2*u/(d+1))
  apply le_trans _ (h.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (middle_cost hm hk hlen hd hu))))
  apply card_le_card
  intro X hx
  have hq := (hs b hab le_rfl X hx).2.2.1
  have hmul := Nat.lt_div_mul_add (a := 2*u) (show 0 < d+1 by omega)
  exact mem_filter.mpr ⟨hx, by omega⟩

end ExtentGap
