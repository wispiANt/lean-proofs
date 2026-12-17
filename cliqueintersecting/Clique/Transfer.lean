module
public import Clique.Span
public import Clique.ColorCollision
public import Clique.InterpMargin
@[expose] public section
noncomputable section
open Finset
namespace Clique
variable {n N k t L : ℕ}

lemma residual {α : Type} [Fintype α] [Nonempty α] (f z u : α → ℝ) (b d : ℝ)
    (h : ∀ x, |f x - d * z x| ≤ b + u x) :
    |avg f - d * avg z| ≤ b + avg u := by
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold avg
  rw [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib, abs_div, abs_of_pos hc,
    div_le_iff₀ hc]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,add_mul,div_mul_cancel₀ _ hc.ne',mul_comm b]

lemma nonsmall_avg (hl : 4096 ≤ L) (ht : t < L) (hk : k ≤ t) (hn : t ≤ n) (hN : t ≤ N)
    (f : Graph N k → ℝ) (hv : ∀ S, small (blocks N k t) S → f S = value L S.card)
    (hb : ∀ S, ¬ small (blocks N k t) S → |f S| ≤ 2 / (L:ℝ)^5)
    (S : Graph n k) (hs : ¬ small (blocks n k t) S) :
    ∃ p : Polynomial ℝ, p.degree < (L : WithBot ℕ) ∧ p.eval 0 = 0 ∧
    ∀ (a : ℕ), L^6 ≤ a → ∀ (e : Fin a ↪ Fin N),
      |avg (fun c : Fin n → Fin a => f (quotGraph (e ∘ c) S)) -
        (2^L-1) * p.eval (1/(a:ℝ))| ≤ 10 / (L:ℝ)^4 := by
  classical
  have hne : S.Nonempty := by
    by_contra! h
    exact hs ((small_iff hn S).mpr (by simp [h,vertices]))
  obtain ⟨V,hle,hV⟩ := witness hn hN hk S hs
  obtain ⟨p,hp,h0,hp'⟩ := color_empty (N := N) (L := L) S hne
  refine ⟨p,hp,h0,?_⟩
  intro a ha e
  have ha' : 0 < a := lt_of_lt_of_le (pow_pos (by omega) _) ha
  let : NeZero a := ⟨ha'.ne'⟩
  let Q := fun c : Fin n → Fin a => quotGraph (e ∘ c) S
  let z := fun c => if Q c = ∅ then (1:ℝ) else 0
  let u := fun c : Fin n → Fin a => if Set.InjOn c ↑V then (0:ℝ) else 1
  let d : ℝ := 2^L - 1
  have hd : 0 ≤ d := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hR : |avg (fun c => f (Q c)) - d * avg z| ≤ 2/(L:ℝ)^5 + avg u := by
    apply residual
    intro c
    have hu : 0 ≤ u c := by unfold u; split <;> norm_num
    by_cases hq : Q c = ∅
    · have hsm : small (blocks N k t) (Q c) := (small_iff hN _).mpr (by simp [hq,vertices])
      rw [hv _ hsm]; simp [value,z,hq,d]; positivity
    simp only [z,ite_eq_right hq,mul_zero,sub_zero]
    by_cases hsm : small (blocks N k t) (Q c)
    · have hi : ¬ Set.InjOn c ↑V := fun hi =>
        hV (e ∘ c) (fun _ hx _ hy he => hi hx hy (e.injective he)) hsm
      rw [hv _ hsm]
      simp [u,hi,value,hq,abs_pow]
      positivity
    exact (hb _ hsm).trans (le_add_of_nonneg_right hu)
  have hZ := mul_le_mul_of_nonneg_left (hp' a ha' e) hd
  rw [← abs_of_nonneg hd, ← abs_mul, mul_sub] at hZ
  rw [abs_of_nonneg hd] at hZ
  refine le_trans (abs_sub_le _ (d * avg z) _) ?_
  refine (add_le_add (hR.trans (add_le_add le_rfl (collision ha' V))) hZ).trans ?_
  exact margin hl (by omega : k ≤ L) ha (by omega : V.card ≤ 2*L)

lemma transfer (hl : 4096 ≤ L) (ht : t < L) (hk : 2 ≤ k) (hkt : k ≤ t)
    (hn : t ≤ n) (hN : t ≤ L^8)
    (f : Graph (L^8) k → ℝ) (hv : ∀ S, small (blocks (L^8) k t) S → f S = value L S.card)
    (hb : ∀ S, ¬ small (blocks (L^8) k t) S → |f S| ≤ 2 / (L:ℝ)^5)
    (hw : ∀ T, (∃ B, blocks (L^8) k t B ⊆ T) → walsh f T = 0) :
    ∃ g : Graph n k → ℝ, (∀ S, small (blocks n k t) S → g S = value L S.card) ∧
      (∀ S, ¬ small (blocks n k t) S → |g S| < 1) ∧
      ∀ U, (∃ A, blocks n k t A ⊆ U) → walsh g U = 0 := by
  obtain ⟨a,w,ha,hw',mom⟩ := interpolation L (by omega)
  have hpos (i) : 0 < a i := lt_of_lt_of_le (pow_pos (by omega) _) (ha i).1
  let e (i) : Fin (a i) ↪ Fin (L^8) := Fin.castLEEmb (ha i).2
  let r (i : Fin L) (S : Graph n k) := avg (fun c : Fin n → Fin (a i) => f (quotGraph (e i ∘ c) S))
  refine ⟨fun S => ∑ i, w i * r i S,?_,?_,?_⟩
  · intro S hs
    obtain ⟨A,hA⟩ := hs
    obtain ⟨p,hp,h0,he⟩ := color_small (N := L^8) S A.val
      (fun d hd => (mem_filter.mp (hA hd)).2) (A.property.trans_lt ht) (value L)
    rw [← h0, ← mom p hp]
    refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    rw [← he (a i) (hpos i) (e i)]
    exact congrArg avg (funext fun c => hv _ (small_image hn hN _ S ⟨A,hA⟩))
  · intro S hs
    obtain ⟨p,hp,h0,he⟩ := nonsmall_avg hl ht hkt hn hN f hv hb S hs
    let d : ℝ := 2^L-1
    have hz : (∑ i, w i * (d * p.eval (1/(a i:ℝ)))) = 0 := by
      simp_rw [mul_left_comm (w _) d, ← mul_sum, mom p hp,h0,mul_zero]
    change |∑ i, w i * r i S| < 1
    rw [← sub_zero (∑ i, w i * r i S), ← hz, ← sum_sub_distrib]
    refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ?_) (strict_margin hl)
    refine le_trans (b := ∑ i, |w i| * (10/(L:ℝ)^4)) (sum_le_sum fun i _ => ?_) ?_
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (he _ (ha i).1 (e i)) (abs_nonneg _)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hw' (by positivity)
  · intro U hu
    unfold walsh
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum]
    apply mul_eq_zero_of_right
    simp only [r,avg,div_mul_eq_mul_div,sum_mul]
    rw [← sum_div,sum_comm]
    rw [sum_eq_zero,zero_div]
    exact fun c _ => transfer_support hk hkt (e i ∘ c) f hw U hu
end Clique
