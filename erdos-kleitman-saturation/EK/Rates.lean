module
public import EK.Exceptional
@[expose] public section

open Finset
namespace EK.SliceProof
open scoped Classical
variable {V : Type} [DecidableEq V]

theorem mid (B : Finset V) {t : ℕ} (ht : t ≤ B.card/2) :
    2^B.card ≤ (B.card+1)*(B.powerset.filter fun Y => t ≤ z B.card Y.card).card := by
  have hc : B.powerset ⊆ (range (B.card+1)).biUnion (fun i => powersetCard i B) := by
    intro Y hy
    have h := mem_powerset.mp hy
    exact mem_biUnion.mpr ⟨Y.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_card h)),
      mem_powersetCard.mpr ⟨h,rfl⟩⟩
  have hs : powersetCard (B.card/2) B ⊆ B.powerset.filter (fun Y => t ≤ z B.card Y.card) := by
    intro Y hy
    obtain ⟨h,e⟩ := mem_powersetCard.mp hy
    exact mem_filter.mpr ⟨mem_powerset.mpr h,by unfold z; omega⟩
  have h := union_budget (range (B.card+1)) (fun i => powersetCard i B) 1
    (powersetCard (B.card/2) B).card (fun i _ => by
      rw [Nat.one_mul,card_powersetCard,card_powersetCard]; exact Nat.choose_le_middle _ _)
  rw [card_range,Nat.one_mul] at h
  rw [← card_powerset]
  exact (card_le_card hc).trans (h.trans (Nat.mul_le_mul_left _ (card_le_card hs)))

set_option exponentiation.threshold 400 in
theorem exp_margin (n : ℕ) (hn : 300 ≤ n) :
    2^(n/30) * (8*(n+1)) * 3^n ≤ 2^n * 2^(2*n/3) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 330
    · have e : 2^(n/30) * (8*(n+1)) ≤ (2:ℕ)^10 * (8*330) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega)
      let m := n-300
      have em : 3^m ≤ 2^m * 2^(2*m/3) * 2 := by
        have h₁ := Nat.pow_le_pow_left (show (3:ℕ)^3 ≤ 2^3 * 2^2 by decide) (m/3)
        have h₂ : 3^(m%3) ≤ 2^(m%3) * 2^(2*(m%3)/3) * 2 := by
          have : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
          rcases this with h|h|h <;> rw [h] <;> decide
        rw [Nat.mul_pow,← pow_mul,← pow_mul,← pow_mul] at h₁
        have g := Nat.mul_le_mul h₁ h₂
        rw [← pow_add,Nat.div_add_mod,← Nat.mul_assoc (2^(3*(m/3))*_),
          Nat.mul_mul_mul_comm,← pow_add,← pow_add,Nat.div_add_mod,
          show 2*(m/3)+2*(m%3)/3 = 2*m/3 by omega] at g
        exact g
      have g := Nat.mul_le_mul e (show 3^n ≤ 3^300 * (2^m * 2^(2*m/3) * 2) by
        rw [show n = 300+m by unfold m; omega,pow_add]; exact Nat.mul_le_mul_left _ em)
      refine g.trans ?_
      rw [show n = 300+m by unfold m; omega,show 2*(300+m)/3 = 200+2*m/3 by omega,
        pow_add 2 300,pow_add 2 200,Nat.mul_mul_mul_comm (2^300) (2^m)]
      have hc : 2^10 * (8*330) * 3^300 * 2 ≤ 2^300 * 2^200 := by decide
      rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_right_comm _ (2^m * 2^(2*m/3)) 2]
      exact Nat.mul_le_mul_right _ hc
    obtain ⟨m,rfl⟩ : ∃ m, n = m+30 := ⟨n-30,by omega⟩
    have g := ih m (by omega) (by omega)
    have c : 8*(m+30+1) ≤ 2*(8*(m+1)) := by omega
    have b : 2*2*3^30 ≤ 2^30*2^20 := by decide
    rw [show (m+30)/30 = m/30+1 by omega,show 2*(m+30)/3 = 2*m/3+20 by omega,
      pow_succ,pow_add 3,pow_add 2 m,pow_add 2 (2*m/3),Nat.mul_mul_mul_comm (2^m) (2^30)]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ c)).trans
      ((le_of_eq (by ac_rfl)).trans (Nat.mul_le_mul g b))

theorem rare (B : Finset V) (hn : 300 ≤ B.card) :
    2^(B.card/30) * (4*(B.card+1)) *
      (B.powerset.filter fun X => 3*z B.card X.card < B.card).card ≤ 2^B.card := by
  let T := B.powerset.filter (fun X => 2 * B.card / 3 ≤ X.card)
  have hs : (B.powerset.filter fun X => 3*z B.card X.card < B.card) ⊆
      T ∪ T.image (fun X => B \ X) := by
    intro X hx
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    unfold z at h
    by_cases hh : 2 * B.card / 3 ≤ X.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hh⟩)
    have hX := mem_powerset.mp hm
    exact mem_union_right _ (mem_image.mpr ⟨B \ X,mem_filter.mpr
      ⟨mem_powerset.mpr sdiff_subset,by rw [card_sdiff_of_subset hX]; omega⟩,
      Finset.sdiff_sdiff_eq_self hX⟩)
  have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h : 2^(B.card/30)*(8*(B.card+1))*T.card ≤ 2^B.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := 2*B.card/3))
    rw [Nat.mul_assoc,Nat.mul_comm T.card]
    exact (Nat.mul_le_mul_left _ (powerset_tail B _)).trans (exp_margin _ hn)
  refine (Nat.mul_le_mul_left _ hle).trans ?_
  rw [← Nat.two_mul,← Nat.mul_assoc, Nat.mul_assoc _ (4*_),
    show 4*(B.card+1)*2 = 8*(B.card+1) by omega]
  exact h

theorem absorption (n : ℕ) (h : 10000000 ≤ n) : 2*(n+1) ≤ 2^(n/100000) := by
  let k := n/100000
  have hk : 100 ≤ k := by unfold k; omega
  suffices hh : 200000*(k+1) ≤ 2^k by unfold k at *; omega
  clear_value k
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => rw [pow_succ]; omega

theorem tiny_rare (B : Finset V) (hn : 10000000 ≤ B.card) :
    2^(999*B.card/1000) * (B.card+1) *
      (B.powerset.filter fun X => 1000000000*z B.card X.card ≤ B.card).card ≤ 2^B.card := by
  let T := B.powerset.filter fun X => 1000000000 * X.card ≤ B.card
  have hs : (B.powerset.filter fun X => 1000000000*z B.card X.card ≤ B.card) ⊆
      T ∪ T.image (fun X => B \ X) := by
    intro X hx
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    unfold z at h
    by_cases hh : 1000000000*X.card ≤ B.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hh⟩)
    have hX := mem_powerset.mp hm
    exact mem_union_right _ (mem_image.mpr ⟨B \ X,mem_filter.mpr
      ⟨mem_powerset.mpr sdiff_subset,by rw [card_sdiff_of_subset hX]; omega⟩,
      Finset.sdiff_sdiff_eq_self hX⟩)
  have hle := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  refine (Nat.mul_le_mul_left _ hle).trans ?_
  rw [← Nat.two_mul,Nat.mul_assoc _ (B.card+1),← Nat.mul_assoc (B.card+1),Nat.mul_comm (B.card+1) 2]
  have h : T.card ≤ 2^(B.card/100000) := tiny_count B B.card hn (by omega)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (absorption _ hn) h)).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem typical (B : Finset V) (r t : ℕ) (hn : 300 ≤ B.card) (hr : r ≤ B.card)
    (ht : t ≤ B.card/3) :
    2*r*2^B.card ≤ (2*r+1)*(B.powerset.filter fun Y => t ≤ z B.card Y.card).card := by
  let A := B.powerset.filter fun X => 3*z B.card X.card < B.card
  let D := B.powerset.filter fun Y => t ≤ z B.card Y.card
  have hs : B.powerset ⊆ A ∪ D := by
    intro Y hy
    by_cases h : t ≤ z B.card Y.card
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,by omega⟩)
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_powerset] at h
  have h₀ : (2*r+1)*A.card ≤ 2^B.card := by
    apply le_trans _ (rare B hn)
    apply Nat.mul_le_mul_right
    have h' := Nat.mul_le_mul_right (4*(B.card+1)) (show 1 ≤ 2^(B.card/30) from Nat.pow_pos (by decide))
    omega
  have hh := Nat.mul_le_mul_left (2*r+1) h
  rw [Nat.mul_add,Nat.add_mul _ 1 (2^B.card),Nat.one_mul] at hh
  change _ ≤ (2*r+1)*D.card
  omega

def normal (n : ℕ) : Rule := ⟨fun _ => True,fun y => if 3*y < n then n/2 else n/3,1⟩
def marked (n : ℕ) : Rule := ⟨fun y => 3*y < n,fun _ => n/2,2^(n/30)⟩
def very (n : ℕ) : Rule := ⟨fun y => 1000000000*y ≤ n,fun _ => n/2,2^(999*n/1000)⟩
noncomputable def unlucky (B : Finset V) : Rule :=
  ⟨fun y => 100*(B.powerset.filter fun X => y ≤ z B.card X.card).card < 2^B.card,
    fun _ => B.card/3,64⟩

theorem pay_mid (B : Finset V) (r : ℕ) (q : Rule)
    (h : q.gain * (B.card+1) * (B.powerset.filter fun X => q.accept (z B.card X.card)).card ≤ 2^B.card)
    (hc : ∀ y, q.need y ≤ B.card/2) : Pays B r q := by
  intro t
  by_cases ht : t ≤ B.card/2
  · rw [Nat.mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ (2*r)))
    apply Nat.mul_le_mul_left
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B.card)
    rw [← Nat.mul_assoc,Nat.mul_comm _ q.gain]
    exact (Nat.mul_le_mul_left _ (card_le_card (fun _ hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩))).trans (h.trans (mid B ht))
  · have he : (B.powerset.filter fun Y => q.accept (z B.card Y.card) ∧ t ≤ q.need (z B.card Y.card)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun Y hy => ht (((mem_filter.mp hy).2.2).trans (hc _))
    simp [he]

theorem pay_normal (B : Finset V) {r : ℕ} (hn : 300 ≤ B.card) (hr : r ≤ B.card) :
    Pays B r (normal B.card) := by
  intro t
  rw [show (normal B.card).gain = 1 from rfl,Nat.mul_one]
  by_cases ht : t ≤ B.card/3
  · exact (Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ B.powerset)).trans
      (le_of_eq (card_powerset _)))).trans (typical B r t hn hr ht)
  let A := B.powerset.filter fun X => 3*z B.card X.card < B.card
  have h : 1 * (B.card+1) * A.card ≤ 2^B.card := by
    refine le_trans ?_ (rare B hn)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_pos (by decide)) (by omega))
  let E := B.powerset.filter fun Y => (normal B.card).accept (z B.card Y.card) ∧
    t ≤ (normal B.card).need (z B.card Y.card)
  by_cases he : E.Nonempty
  · have hs : E ⊆ A := by
      intro Y hy
      have ha := (mem_filter.mp hy).2.2
      simp only [normal] at ha
      split at ha
      · exact mem_filter.mpr ⟨(mem_filter.mp hy).1,by assumption⟩
      · contradiction
    obtain ⟨Y,hy⟩ := he
    have ha := (mem_filter.mp hy).2.2
    simp only [normal] at ha
    split at ha
    · apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ (2*r)))
      apply Nat.mul_le_mul_left
      refine (card_le_card hs).trans ?_
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B.card)
      rw [Nat.one_mul] at h
      exact h.trans (mid B ha)
    · contradiction
  · change 2*r*E.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp he]

theorem pay_marked (B : Finset V) (r : ℕ) (hn : 300 ≤ B.card) :
    Pays B r (marked B.card) := by
  apply pay_mid _ _ _ _ (fun _ => le_rfl)
  refine le_trans ?_ (rare B hn)
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left _ (by omega)
  · apply card_le_card
    intro X hx
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,h⟩

theorem pay_very (B : Finset V) (r : ℕ) (hn : 10000000 ≤ B.card) :
    Pays B r (very B.card) := by
  apply pay_mid _ _ _ _ (fun _ => le_rfl)
  refine le_trans ?_ (tiny_rare B hn)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro X hx
  obtain ⟨hm,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm,h⟩

theorem pay_unlucky (B : Finset V) {r : ℕ} (hn : 300 ≤ B.card) (hr : r ≤ B.card) :
    Pays B r (unlucky B) := by
  intro t
  let E := B.powerset.filter fun Y => (unlucky B).accept (z B.card Y.card) ∧
    t ≤ (unlucky B).need (z B.card Y.card)
  change 2*r*64 * E.card ≤ _
  by_cases he : E.Nonempty
  · obtain ⟨X,hx,hmin⟩ := exists_min_image E (fun X => z B.card X.card) he
    have ht : t ≤ B.card/3 := (mem_filter.mp hx).2.2
    have hu : 100 * (B.powerset.filter fun Y => z B.card X.card ≤ z B.card Y.card).card <
        2^B.card := (mem_filter.mp hx).2.1
    rw [Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (typical B r t hn hr ht)
    refine le_trans ?_ hu.le
    apply Nat.mul_le_mul (by decide : 64 ≤ 100)
    exact card_le_card fun Y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,hmin Y hy⟩
  · simp [not_nonempty_iff_eq_empty.mp he]

omit [DecidableEq V] in
theorem pay_plain (B : Finset V) (r : ℕ) : Pays B r plain := by
  intro t
  rw [show plain.gain = 1 from rfl,Nat.mul_one]
  apply Nat.mul_le_mul (Nat.le_succ _)
  apply card_le_card
  intro X hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩

end EK.SliceProof
