module
public import ExtentGap.Prefix
public import ExtentGap.CrowdCost
public import ExtentGap.Crowd
public import ExtentGap.Cost
public import ExtentGap.Sparse
public import ExtentGap.Middle
noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {ι : Type} [Fintype ι] {k j m r p d u : ℕ}

def Regular (m p d u : ℕ) (X : ι → Bits j) :=
  m ≤ qr X + u ∧ qr X ≤ m + u ∧ ¬ Crowded p d X ∧ ¬ SparseRows m X

def tests (ι : Type) [Fintype ι] (k : ℕ) := univ.filter (balanced (ι := ι) (n := k))

theorem tests_card (k m : ℕ) : (tests (Fin m ⊕ Fin m) k).card = momentCount k m := by
  simp only [momentCount,tuples,Function.id_comp,tests]

set_option maxHeartbeats 1000000 in
theorem bad_count (ht : Fintype.card ι = 2*m)
    (hr : 1 ≤ r) (hk : 10^80*r ≤ k) (hk' : k ≤ r^2) (hm : m = (k+1)*r)
    (hj : 3*k ≤ 4*j) (hj' : 8*j ≤ 7*k + 8)
    (hp : p = m/10^9) (hd : d = m/(10^9*(k+1))) (hu : u = m/10^13)
    (hn : 2^((k+10^80*r)*m) ≤ momentCount k m) :
    ((tests ι k).filter fun X => ¬ Regular m p d u (pref j X)).card ≤
      momentCount k m / 2^(5*r) + 3*2^(k*m) := by
  obtain ⟨hs,hms,hkm⟩ := scale_cost hr hk hm
  have jk : j ≤ k := by omega
  have sk : 10^20*(k/10^20) ≤ k := by omega
  have dr : d ≤ r := by
    rw [hd,hm]
    apply Nat.div_le_of_le_mul
    nlinarith
  have hc := crowd_count (ι := ι) (p := p) (d := d) (keepLast j) (last_aff _) (last_fib jk)
    ht (by omega) (by omega) hs hms (by omega)
  have ca := Nat.le_div_iff_mul_le (by positivity : 0 < 2^(5*r)) |>.mpr
    ((Nat.mul_comm _ _).le.trans (crowd_cost hr hk hk' hm jk hp hd hn hc))
  have sa := sparse_bound (keepLast j) (last_fib jk) ht hs hms hkm sk hj jk
  let A := momentCount k m / 2^(5*r)
  let B := 2^(k*m)
  change _ ≤ A + 3*B
  rw [show A + 3*B = ((A+B)+B)+B by omega]
  apply by_cases_count _ (fun X => m ≤ qr (pref j X) + u)
  swap
  · apply le_trans (lev_low (w := m-u) (j := j) _ ht hs hms (by omega) jk _)
    · rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (low_cost hs sk hkm hu hj hj')
    · intro X hx
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    · intro X hx
      have := (mem_filter.mp hx).2
      omega
  apply by_cases_count _ (fun X => qr (pref j X) ≤ m + u)
  swap
  · let T := ((tests ι k).filter fun X => ¬ Regular m p d u (pref j X)).filter
      (fun X => m ≤ qr (pref j X) + u)
    let S := T.filter fun X => ¬ qr (pref j X) ≤ m + u
    have sb : ∀ X ∈ S, balanced X := fun _ hx =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
    have he : ∀ X ∈ prefixes S j, Fintype.card ι ≤ qr X + (m-u) := by
      intro X hx
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
      have := (mem_filter.mp hy).2
      omega
    apply ((lev_tail sb jk he).trans (Nat.mul_le_mul_left _ (lev_bound sb ht hs hms j))).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (high_cost hs sk hkm hu hj hj')
  apply by_cases_count _ (fun X => Crowded p d (pref j X))
  · apply le_trans _ ca
    apply card_le_card
    simp only [subset_iff,tests,mem_filter,mem_univ,true_and,pref]
    grind
  · apply le_trans _ sa
    apply card_le_card
    simp only [subset_iff,tests,mem_filter,mem_univ,true_and,pref,Regular]
    grind

theorem good_count {a b : ℕ} (ht : Fintype.card ι = 2*m)
    (hr : 1 ≤ r) (hk : 10^80*r ≤ k) (hm : m = (k+1)*r)
    (hab : a ≤ b) (hbk : b ≤ k) (hlen : k ≤ 10*(b-a))
    (hp : p = m/10^9) (hd : d = m/(10^9*(k+1))) (hu : u = m/10^13)
    (S : Finset (ι → Bits k)) (hs : ∀ X ∈ S, balanced X)
    (he : ∀ X ∈ S, ∀ j, a ≤ j → j ≤ b → Regular m p d u (pref j X)) :
    S.card ≤ 2^(k*m) := by
  obtain ⟨hs',hms,hkm⟩ := scale_cost hr hk hm
  have hreg : ∀ j, a ≤ j → j ≤ b → ∀ X ∈ prefixes S j, balanced X ∧ Regular m p d u X := by
    intro j ha hb X hx
    refine ⟨lev_bal hs hx,?_⟩
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact he Y hy j ha hb
  have mid := middle_count (prefixes S) ht (by omega) (by omega) hab hbk hlen hp hd hu hreg
    (by
      intro j _ hj X hx
      rw [← prefixes_cut (show j < k by omega)]
      exact mem_image_of_mem cut hx)
  have tail := lev_tail hs (w := m+u) hbk (by
    intro X hx
    have := (hreg b hab le_rfl X hx).2.1
    omega)
  apply (tail.trans (Nat.mul_le_mul_left _ (mid.trans
    (Nat.mul_le_mul_left _ (lev_bound hs ht hs' hms a))))).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (mid_cost hs' (by omega) hkm hu hlen hbk)
end ExtentGap
