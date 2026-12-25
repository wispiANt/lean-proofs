module

public import Shen.Long.Reserves.Regular

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] {k : ℕ}

omit [DecidableEq L] in
theorem prescribed (he : Fintype.card L = Fintype.card R)
    {a b : L} {c d : R} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ e : L ≃ R, e a = c ∧ e b = d := by
  let e := Fintype.equivOfCardEq he
  let f := e.trans (Equiv.swap (e a) c)
  have ha : f a = c := by simp [f]
  have hn : c ≠ f b := by rw [← ha]; exact f.injective.ne hab
  exact ⟨f.trans (Equiv.swap (f b) d), by rw [Equiv.trans_apply, ha,
    Equiv.swap_apply_of_ne_of_ne hn hcd], by simp⟩

theorem two_factors (e g : L ≃ R) (hd : ∀ i, g i ≠ e i)
    (hL : Fintype.card L = k + 2) :
    ∃ F : Fin (k+2) → (L ≃ R), F 0 = e ∧ F 1 = g ∧
      ∀ i j, ∑ t, (if F t i = j then 1 else 0) = (1 : ℕ) := by
  let D (i : L) (j : R) : ℕ := (if e i = j then 1 else 0) + (if g i = j then 1 else 0)
  have hd' (i j) : D i j ≤ 1 := by
    unfold D
    split_ifs with a b <;> first | omega | exact (hd i (b.trans a.symm)).elim
  let M i j := 1 - D i j
  have hl (i) : ∑ j, M i j = k := by
    unfold M
    rw [complements _ (hd' i),← Fintype.card_congr e,hL]
    simp [D,sum_add_distrib]
  have hr (j) : ∑ i, M i j = k := by
    unfold M
    rw [complements _ (fun i => hd' i j),hL]
    simp [D,sum_add_distrib, ← Equiv.eq_symm_apply]
  obtain ⟨F,hF⟩ := regular _ (Fintype.card_congr e) M hl hr
  refine ⟨Fin.cons e (Fin.cons g F), rfl, ?_, fun i j => ?_⟩
  · rw [show (1 : Fin (k+2)) = Fin.succ 0 by rfl]; simp
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,hF]
  rw [← Nat.add_assoc]
  exact Nat.add_sub_of_le (hd' i j)

theorem six_marginal (F : Fin 6 ≃ (L ≃ R)) (hR : Fintype.card R = 3) (i : L) (j : R) :
    ∑ t, (if F t i = j then 1 else 0) = (2 : ℕ) := by
  let count (y : R) := ∑ t, (if F t i = y then 1 else 0 : ℕ)
  have eq (y : R) : count y = count j := by
    let E := Equiv.equivCongr (Equiv.refl L) (Equiv.swap j y)
    have h := E.sum_comp (fun e : L ≃ R => if e i = y then 1 else 0 : (L ≃ R) → ℕ)
    unfold count
    rw [F.sum_comp (fun e => if e i = y then 1 else 0), F.sum_comp (fun e => if e i = j then 1 else 0)]
    rw [← h]
    apply sum_congr rfl
    intro e _
    change (if Equiv.swap j y (e i) = y then 1 else 0) = _
    simp [← Equiv.eq_symm_apply]
  have total : ∑ y, count y = 6 := by
    unfold count
    rw [sum_comm]
    simp
  rw [sum_congr rfl (fun y _ => eq y),sum_const,card_univ,hR,smul_eq_mul] at total
  change count j = 2
  omega

/-- Count marginals without division. At height six, the indexing
is a bijection onto all six permutations. -/
structure Family (k : ℕ) (a b : L) (c d : R) where
  run : Fin (factors k) → (L ≃ R)
  straight : Fin (factors k)
  crossed : Fin (factors k)
  distinct : straight ≠ crossed
  fst : run straight a = c
  snd : run straight b = d
  fst' : run crossed a = d
  snd' : run crossed b = c
  marginal : ∀ i j, (∑ t, (if run t i = j then 1 else 0 : ℕ)) * k = factors k
  six : k = 3 → Function.Bijective run

theorem family (hk : 2 ≤ k) (hL : Fintype.card L = k) (hR : Fintype.card R = k)
    {a b : L} {c d : R} (hab : a ≠ b) (hcd : c ≠ d) :
    Nonempty (Family k a b c d) := by
  obtain ⟨e,ha,hb⟩ := prescribed (hL.trans hR.symm) hab hcd
  by_cases h : k = 3
  · subst h
    obtain ⟨g,ha',hb'⟩ := prescribed (hL.trans hR.symm) hab hcd.symm
    let F : Fin (factors 3) ≃ (L ≃ R) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin,Fintype.card_equiv e,hL]; rfl)
    refine ⟨⟨F,F.symm e,F.symm g,?_,by simp [ha],by simp [hb],
      by simp [ha'],by simp [hb'],?_,fun _ => F.bijective⟩⟩
    · intro he
      have ee := F.symm.injective he
      exact hcd (ha.symm.trans (ee ▸ ha' : e a = d))
    intro i j
    exact congrArg (fun n : ℕ => n * 3) (six_marginal F hR i j)
  obtain ⟨s,sa,sb,hd⟩ := switch a b hab (by omega)
  let g := s.trans e
  obtain ⟨r,rfl⟩ : ∃ r, k = r+2 := ⟨k-2,by omega⟩
  obtain ⟨F,hf,hg,hm⟩ := two_factors e g (fun i => e.injective.ne (hd i)) hL
  have he : factors (r+2) = r+2 := ite_eq_right h
  let E := finCongr he
  refine ⟨⟨fun t => F (E t), E.symm 0, E.symm 1, E.symm.injective.ne (by simp),
    by simp [hf,ha],by simp [hf,hb], by simp [hg,g,sa,hb],by simp [hg,g,sb,ha],
    ?_,fun h' => (h h').elim⟩⟩
  intro i j
  rw [E.sum_comp (fun t => if F t i = j then 1 else 0 : Fin (r+2) → ℕ),hm,one_mul]
  exact he.symm

end BrualdiShen.Long.Reserves
