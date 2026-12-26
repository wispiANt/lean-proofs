module

public import LST.FiniteMany

@[expose] public section

namespace LST
open Finset
noncomputable section
variable {n : ℕ} {A B S : Family n} {a : Point n} {p : ℝ}

@[simp] theorem mem_maj : a ∈ majority n ↔ n < 2*a.card := by simp [majority]
@[simp] theorem mem_mid : a ∈ middle n ↔ 2*a.card = n := by simp [middle]

theorem maj_disjoint (hs : S ⊆ middle n) : Disjoint (majority n) S := by
  exact disjoint_left.mpr fun _ ha hb => (mem_maj.mp ha).ne (mem_mid.mp (hs hb)).symm

theorem dual_maj (n : ℕ) : dual (majority n) = majority n ∪ middle n := by
  ext a
  simp only [mem_dual,mem_maj,mem_union,mem_mid,card_compl,Fintype.card_fin]
  omega

theorem union_mass (hd : Disjoint A B) (p : ℝ) : μ p (A ∪ B) = μ p A + μ p B :=
  sum_union hd

def coin (p : ℝ) (a : Point n) := p^a.card*(1-p)^(n-a.card)
def pick (p : ℝ) (A : Family n) (a : Point n) := if a ∈ A then coin p a else coin p aᶜ

theorem pick_sum (p : ℝ) (A : Family n) :
    ∑ a, pick p A a = μ p A + μ p (dual A) := by
  unfold pick
  rw [sum_ite (coin p) (fun a => coin p aᶜ),filter_mem_eq_inter,univ_inter]
  congr 1
  refine sum_bij (fun a _ => aᶜ) (by simp) ?_ ?_ (by intros;rfl)
  · intro a _ b _ e;simpa using congrArg (fun a : Point n => aᶜ) e
  · intro a ha;exact ⟨aᶜ,by simpa using ha,compl_compl _⟩

theorem coin_lt (hp : 1/2 < p) (hq : p < 1) (ha : n < 2*a.card) :
    coin p aᶜ < coin p a := by
  have h1 : a.card ≤ n := by simpa using a.card_le_univ
  have h2 : 0 < p := by linarith
  have h3 := sub_pos.mpr hq
  rw [coin,coin,card_compl,Fintype.card_fin,Nat.sub_sub_self h1]
  let d := a.card-(n-a.card)
  have hd : d ≠ 0 := by unfold d;omega
  have e : a.card = n-a.card+d := by unfold d;omega
  have h4 := pow_lt_pow_left₀ (by linarith : 1-p < p) h3.le hd
  have e1 : p^a.card = p^(n-a.card)*p^d := by rw [← pow_add,← e]
  have e2 : (1-p)^a.card = (1-p)^(n-a.card)*(1-p)^d := by rw [← pow_add,← e]
  rw [e1,e2]
  linarith only [mul_lt_mul_of_pos_left h4 (by positivity : 0 < p^(n-a.card)*(1-p)^(n-a.card))]

theorem pick_best (hp : 1/2 < p) (hq : p < 1) (A : Family n) (a : Point n) :
    pick p A a ≤ pick p (majority n) a ∧
    (pick p A a = pick p (majority n) a ↔
      (a ∈ majority n → a ∈ A) ∧ (a ∈ A → a ∈ majority n ∪ middle n)) := by
  rcases lt_trichotomy n (2*a.card) with e|e|e
  · have h := coin_lt hp hq e
    by_cases ha : a ∈ A <;> simp [pick,ha,mem_maj.mpr e,h.le,h.ne]
  · have h : coin p aᶜ = coin p a := by
      rw [coin,coin,card_compl,Fintype.card_fin,show n-a.card = a.card by omega,show n-a.card = a.card by omega]
    simp [pick,h,← e]
  · have hc : n < 2*aᶜ.card := by rw [card_compl,Fintype.card_fin];omega
    have h := coin_lt hp hq hc
    rw [compl_compl] at h
    by_cases ha : a ∈ A <;> simp [pick,ha,e.not_gt,e.ne,h.le,h.ne]

def high (p : ℝ) (n : ℕ) := μ p (majority n) + μ p (middle n)/2

theorem dual_best (hp : 1/2 < p) (hq : p < 1) (A : Family n) :
    μ p A + μ p (dual A) ≤ 2*high p n ∧
    (μ p A + μ p (dual A) = 2*high p n ↔ majority n ⊆ A ∧ A ⊆ majority n ∪ middle n) := by
  have e : 2*high p n = ∑ a, pick p (majority n) a := by
    rw [pick_sum,dual_maj,union_mass (maj_disjoint (Subset.refl _)),high];ring
  have h (a : Point n) (_ : a ∈ univ) := (pick_best hp hq A a).1
  rw [e,← pick_sum,sum_eq_sum_iff_of_le h]
  refine ⟨sum_le_sum h,fun eq => ⟨fun a => ((pick_best hp hq A a).2.mp
    (eq a (mem_univ _))).1,fun a => ((pick_best hp hq A a).2.mp (eq a (mem_univ _))).2⟩,
    fun ⟨l,r⟩ a _ => (pick_best hp hq A a).2.mpr ⟨fun h => l h,fun h => r h⟩⟩

theorem middle_mass (p : ℝ) (hs : S ⊆ middle n) :
    μ p S = S.card * (p^(n/2)*(1-p)^(n/2)) := by
  unfold μ
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  have e := mem_mid.mp (hs ha)
  rw [show n-a.card = n/2 by omega,show a.card = n/2 by omega]

theorem middle_half (hp : 0 < p) (hq : p < 1) (hs : S ⊆ middle n) :
    μ p (majority n ∪ S) = high p n ↔ 2*S.card = (middle n).card := by
  have := sub_pos.mpr hq
  have hd : 0 < p^(n/2)*(1-p)^(n/2) := by positivity
  rw [union_mass (maj_disjoint hs),high,add_right_inj,middle_mass p hs,
    middle_mass p (Subset.refl _),eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm _ (2:ℝ),
    ← mul_assoc,mul_left_inj' hd.ne']
  norm_cast

theorem split_value (hp : 1/2 < p) (hq : p < 1) (hs : Split A B) :
    μ p A * μ p B = high p n ^ 2 := by
  obtain ⟨S,hs,he,rfl,rfl⟩ := hs
  have ha := (middle_half (by linarith : 0 < p) hq hs).mpr he
  have e := (dual_best hp hq (majority n ∪ S)).2.mpr
    ⟨subset_union_left,union_subset_union (Subset.refl _) hs⟩
  rw [ha,show μ p (dual (majority n ∪ S)) = high p n by linarith,sq]

theorem split_example (hn : 1 ≤ n) : ∃ A B : Family n, Cross 1 A B ∧ Split A B := by
  let j : Fin n := ⟨0,hn⟩
  let S := (middle n).filter (fun a => j ∈ a)
  have he : S.card = ((middle n).filter (fun a => j ∉ a)).card := by
    have e (a : Point n) (ha : a ∈ middle n) : aᶜ ∈ middle n := by
      rw [mem_mid,card_compl,Fintype.card_fin]
      have := mem_mid.mp ha
      omega
    refine card_bij (fun a _ => aᶜ) ?_ ?_ ?_
    · intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨e a h1,by simpa⟩
    · intro a _ b _ ha;simpa using congrArg (fun a : Point n => aᶜ) ha
    · intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact ⟨aᶜ,mem_filter.mpr ⟨e a h1,by simpa⟩,compl_compl _⟩
  have hh := card_filter_add_card_filter_not (s := middle n) (fun a => j ∈ a)
  have hi : Increasing (majority n ∪ S) := by
    intro a ha b hb
    rcases mem_union.mp ha with h|h
    · exact mem_union_left _ (mem_maj.mpr (lt_of_lt_of_le (mem_maj.mp h)
        (Nat.mul_le_mul_left 2 (card_le_card hb))))
    · obtain ⟨h1,h2⟩ := mem_filter.mp h
      have := mem_mid.mp h1
      rcases (card_le_card hb).eq_or_lt with e|e
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_mid.mpr (by omega),hb h2⟩)
      · exact mem_union_left _ (mem_maj.mpr (by omega))
  refine ⟨_,_,cross_dual hi,S,filter_subset _ _,?_,rfl,rfl⟩
  unfold S at *
  omega

theorem high_product (hp : 1/2 < p) (hq : p < 1) (h : Cross 1 A B) :
    μ p A * μ p B ≤ high p n ^ 2 ∧ (μ p A * μ p B = high p n ^ 2 ↔ Split A B) := by
  have hp' : 0 < p := by linarith
  have ha := (μ_bounds hp' hq A).1
  have hb := (μ_bounds hp' hq B).1
  have hc := μ_mono hp' hq h.sub_dual
  obtain ⟨e,f⟩ := dual_best hp hq A
  have h1 : μ p A + μ p B ≤ 2*high p n := by linarith
  have h2 := pow_le_pow_left₀ (add_nonneg ha hb) h1 2
  refine ⟨by nlinarith only [h2,sq_nonneg (μ p A-μ p B)],fun eq => ?_,split_value hp hq⟩
  have hs : μ p A + μ p B = 2*high p n := by
    by_contra hn
    have h3 := pow_lt_pow_left₀ (lt_of_le_of_ne h1 hn) (add_nonneg ha hb) (by decide : (2:ℕ) ≠ 0)
    nlinarith only [h3,eq,sq_nonneg (μ p A-μ p B)]
  have ea : μ p A = high p n := by
    have h3 : (μ p A-μ p B)^2 = 0 := by nlinarith only [eq,congrArg (fun x : ℝ => x^2) hs]
    linarith [sq_eq_zero_iff.mp h3]
  obtain ⟨l,r⟩ := f.mp (by linarith)
  have e1 : A = majority n ∪ (A ∩ middle n) := by
    ext a
    simp only [mem_union,mem_inter]
    exact ⟨fun h' => (mem_union.mp (r h')).imp_right (fun g => ⟨h',g⟩),
      fun g => g.elim (fun k => l k) And.left⟩
  exact ⟨A ∩ middle n,inter_subset_right,(middle_half hp' hq inter_subset_right).mp
    (by rw [← e1,ea]),e1,mass_injective hp' hq h.sub_dual (by linarith)⟩

theorem finite_high (hn : 1 ≤ n) (hp : 1/2 < p) (hq : p < 1) :
    Exact n 1 p (high p n ^ 2) Split := by
  obtain ⟨C,D,hc,hs⟩ := split_example hn
  exact ⟨⟨C,D,hc,split_value hp hq hs⟩,fun _ _ => high_product hp hq⟩
end
end LST
