module

public import LST.FiniteChoice

@[expose] public section

namespace LST
open Finset
variable {n t i : ℕ} {p z v : ℝ} {A B : Family n}

theorem shift_D {a b : Fin n} (he : shift a b A = D n i) : A = D n i := by
  have sub : A ⊆ D n i := by
    intro c hc
    have h : route a b A c ∈ shift a b A := (route_bij a b A).1 hc
    rw [he] at h
    change c ∈ threshold n (n-i)
    change route a b A c ∈ threshold n (n-i) at h
    rw [mem_threshold] at h ⊢
    unfold route at h
    split at h
    · exact h
    · rwa [swap_card] at h
  exact mass_injective (p := 1/2) (by norm_num) (by norm_num) sub
    (by rw [← he,shift_measure])

theorem Entry.reverse (ht : 2 ≤ t) (ha : Increasing A) (hb : Increasing B) (hc : Cross t A B)
    {a b : Fin n} (hab : a < b) (e : Entry t p v (shift a b A) (shift a b B)) :
    Entry t p v A B := by
  rcases e with ⟨j,hj,h⟩|⟨j,hj,hn,ev,he⟩
  · exact .inl ⟨j,hj,reverse_shift ht hab ha hb hc h⟩
  · refine .inr ⟨j,hj,hn,ev,?_⟩
    rcases he with ⟨ea,eb⟩|⟨eb,ea⟩
    · exact .inl ⟨shift_D ea,shift_D eb⟩
    · exact .inr ⟨shift_D eb,shift_D ea⟩

theorem extend_bound (ht : 2 ≤ t) (hp : 0 < p) (hq : p < 1) (hv : 0 < v)
    (hs : ∀ C D : Family n, Partners t C D → μ p C ≤ μ p D → Bound t p v C D)
    (hc : Cross t A B) : Bound t p v A B := by
  let P : Family n → Family n → Prop := fun C D => C.Nonempty → D.Nonempty → Bound t p v C D
  have inc (C D : Family n) (ci : Increasing C) (di : Increasing D) (cd : Cross t C D) : P C D := by
    refine shift_induction P ?_ ?_ ci di cd
    · intro X Y xi yi xy sx sy xn yn
      have hh : Partners t X Y := ⟨xn,yn,xi,yi,sx,sy,xy⟩
      rcases le_total (μ p X) (μ p Y) with e|e
      · exact hs X Y hh e
      · exact (hs Y X hh.symm e).symm
    · intro X Y xi yi xy a b hab ih xn yn
      obtain ⟨bound,eq⟩ := ih (shift_nonempty xn a b) (shift_nonempty yn a b)
      rw [shift_measure,shift_measure] at bound eq
      exact ⟨bound,fun e => (eq e).reverse ht xi yi xy hab⟩
  rcases A.eq_empty_or_nonempty with e|an
  · simp [Bound,e,μ,hv.le,hv.ne]
  rcases B.eq_empty_or_nonempty with e|bn
  · simp [Bound,e,μ,hv.le,hv.ne]
  obtain ⟨bound,sharp⟩ := inc _ _ (up_inc A) (up_inc B) hc.upward
    (an.mono (sub_up A)) (bn.mono (sub_up B))
  obtain ⟨a,ea⟩ := measure_up hp hq A
  obtain ⟨b,eb⟩ := measure_up hp hq B
  have pa := measure_pos hp hq an
  have pb := measure_pos hp hq bn
  have first := mul_le_mul_of_nonneg_right a pb.le
  have second := mul_le_mul_of_nonneg_left b (pa.le.trans a)
  refine ⟨first.trans (second.trans bound), fun eq => ?_⟩
  have e1 := ea (mul_right_cancel₀ pb.ne' (le_antisymm first (second.trans (bound.trans eq.ge))))
  have e2 := eb (mul_left_cancel₀ (pa.trans_le a).ne'
    (le_antisymm second (bound.trans (eq.ge.trans first))))
  rw [e1,e2] at eq ⊢
  exact sharp eq

theorem finite_many (ht : 2 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hq : p < 1) :
    ∃ v, Listed n t p v ∧ (∀ u, Listed n t p u → u ≤ v) ∧ Exact n t p v (Entry t p v) := by
  have h : Law t p (p/(1-p)) := ⟨ht,hp,hq,div_mul_cancel₀ _ (sub_pos.mpr hq).ne'⟩
  obtain ⟨v,hv,hs⟩ := h.select hn
  have e {C D : Family n} (hc : Cross t C D) := extend_bound ht hp hq (hv.pos hp hq) hs hc
  refine ⟨v,hv,?_,hv.realize,fun C D hc => ⟨(e hc).1,(e hc).2,Entry.value⟩⟩
  intro u hu
  obtain ⟨C,D,hc,eq⟩ := hu.realize
  exact eq.ge.trans (e hc).1
end LST
