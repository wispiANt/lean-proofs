module

public import LST.Mirror
public import LST.TailGeometry

@[expose] public section

namespace LST
open Finset
variable {p z x y U W : ℝ} {K s n t d e : ℕ} {a : Point n} {A B : Family n}
  {hm : K+s ≤ n}

theorem empty_extends {m : ℕ} {C D : Family m} (he : Extends C D)
    (hc : C = ∅) (hd : D.Nonempty) : D = {univ} := by
  have f (b) (hb : b ∈ D) : b = univ := by
    apply eq_univ_iff_forall.mpr
    intro i
    by_contra hi
    have h := he _ hb i hi
    simp [hc] at h
  obtain ⟨b,hb⟩ := hd
  ext x
  rw [mem_singleton]
  exact ⟨f x, fun e => by rw [e,← f b hb]; exact hb⟩

namespace Bias
variable (h : Bias p z K s)
include h

theorem weight_edge' {C D : Family (K+s)} (hc : Increasing C) (hd : Increasing D)
    (he : Extends C D) (hw : Weight p z K s (μ p C) U) (hw' : Weight p z K s (μ p D) W) :
    z^2*W ≤ U := by
  by_cases hn : ∅ ∈ C
  · have ec : C = univ := eq_univ_iff_forall.mpr fun b => hc _ hn b (empty_subset _)
    have em : μ p C = 1 := by rw [ec,← mass_univ,mass_full]
    have hu := (h.weight_order hw' hw).mpr ((μ_bounds h.pos h.unit D).2.trans_eq em.symm)
    exact (mul_le_of_le_one_left (h.weight_pos hw').le h.wlt.le).trans hu
  exact weight_edge h he hd hn hw hw'

theorem weight_min (hw : Weight p z K s (p^(K+s)) W) : W = (z^2)^s := by
  have he := h.knot_weight (Nat.zero_le (K+s))
  rw [H_zero,pow_zero,div_one] at he
  exact le_antisymm ((h.weight_order hw he).mpr le_rfl) ((h.weight_order he hw).mpr le_rfl)

end Bias

def TailValue (p z : ℝ) (K s t : ℕ) (hm : K+s ≤ n) (A : Family n) (a : Point n)
    (U : ℝ) : Prop :=
  ∃ d, Nearest t hm A a d ∧
    (d = 0 → Weight p z K s (μ p (traceAt hm A a)) U) ∧
    (d ≠ 0 → U = (z^2)^(s+d))

namespace Bias
variable (h : Bias p z K s)
include h

theorem value_exists (ht : 0 < t) (hm : K+s ≤ n) (an : A.Nonempty)
    (ha : Increasing A) (a : Point n) : ∃ U, TailValue p z K s t hm A a U := by
  obtain ⟨d,hd⟩ := nearest_exists t hm an a
  by_cases e : d = 0
  · obtain ⟨U,hw⟩ := h.weight_exists
      (μ_min h.pos h.unit (trace_inc hm ha a) ((hd.zero ht ha).mp e)) (μ_bounds h.pos h.unit _).2
    exact ⟨U,d,hd,fun _ => hw,fun hn => (hn e).elim⟩
  · exact ⟨_,d,hd,fun e' => (e e').elim,fun _ => rfl⟩

theorem value_pos (hu : TailValue p z K s t hm A a U) : 0 < U := by
  obtain ⟨d,_,hw,he⟩ := hu
  by_cases e : d = 0
  · exact h.weight_pos (hw e)
  rw [he e]
  exact pow_pos (pow_pos h.zpos _) _

theorem value_edge (ht : 0 < t) (ha : Increasing A) (sa : Shifted A)
    {F : Point n → ℝ} (hf : ∀ a, TailValue p z K s t hm A a (F a)) :
    Edges (first hm)ᶜ (p^2) ((1-p)^2) F := by
  intro a hsub i hi hn
  suffices he : z^2*F (insert i a) ≤ F a by
    rw [← h.odds, mul_pow, mul_comm (z^2),mul_assoc,h.odds]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  obtain ⟨d,hd,hw,he⟩ := hf a
  obtain ⟨e,hd',hw',he'⟩ := hf (insert i a)
  have ext := trace_extends sa hsub hi hn
  have hl := hd.adjacent hd'
  by_cases ed : d = 0
  · have ee := (hd'.zero ht ha).mpr
      (((hd.zero ht ha).mp ed).mono (trace_mono hm ha (subset_insert _ _)))
    exact h.weight_edge' (trace_inc hm ha _) (trace_inc hm ha _) ext (hw ed) (hw' ee)
  rw [he ed]
  by_cases ee : e = 0
  · have hem : traceAt hm A a = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun he => ed ((hd.zero ht ha).mpr he))
    have heq := empty_extends ext hem ((hd'.zero ht ha).mp ee)
    have hw1 := hw' ee
    rw [heq,show μ p ({univ} : Family (K+s)) = p^(K+s) by simp [μ]] at hw1
    rw [h.weight_min hw1,show d = 1 by omega,pow_succ _ s,mul_comm]
  rw [he' ee,mul_comm,← pow_succ]
  exact pow_le_pow_of_le_one (sq_nonneg z) h.wlt.le (by omega)

theorem V_pos (d : ℕ) : 0 < V p z K s d := by
  induction d with
  | zero => exact h.Cpos
  | succ d ih =>
    rw [V]
    exact add_pos_of_pos_of_nonneg ih (div_nonneg (mul_nonneg h.Dpos.le (Q_bounds K d).1)
      (pow_nonneg (sq_nonneg z) _))

theorem zero_env (x : ℝ) : Envelope p z K s x 0 := by
  intro i _ u hu hu' _
  rw [zero_mul,blend]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu') (mul_nonneg (sq_nonneg z)
    (h.V_pos _).le)) (mul_nonneg hu.le (h.V_pos _).le)

omit h in
theorem cap (hf : Envelope p z K s (low p K s 0) y) : y ≤ low p K s 0 := by
  have e := hf s le_rfl 1 one_pos le_rfl (by rw [level_one,low_zero])
  simpa [blend,scale,V] using e
end Bias

/-- Short-support proposition at the largest dimension, capped at C. -/
def ShortEnd (p z : ℝ) (K s t : ℕ) : Prop :=
  ∀ A B : Family (K+s), A.Nonempty → B.Nonempty → Increasing A → Increasing B →
    Shifted A → Shifted B → Cross t A B →
    ∀ x, p^(K+s) ≤ x → x ≤ μ p A → x ≤ low p K s 0 → Envelope p z K s x (μ p B)

namespace Bias
variable (h : Bias p z K s) (r : Radicals)
include h r

theorem pair_cost (hs : ShortEnd p z K s t) {C D : Family (K+s)}
    (hc : Increasing C) (hd : Increasing D) (sc : Shifted C) (sd : Shifted D)
    (hcd : Cross t C D) (cn : C.Nonempty) (hw : Weight p z K s (μ p C) U)
    {α : ℝ} (hα : 0 < α) (hl : α ≤ 1) :
    let g := localGap (rho p z K s) α (μ p C/low p K s 0) (μ p D/low p K s 0) U
    0 ≤ g ∧ (g = 0 → α = 1 ∧ μ p C/low p K s 0 ≤ 1) := by
  refine h.full_cost r hw ?_ ?_ hα hl
  · intro hle
    rcases D.eq_empty_or_nonempty with e|dn
    · rw [e,show μ p (∅ : Family (K+s)) = 0 by simp [μ]]
      exact h.zero_env _
    exact hs C D cn dn hc hd sc sd hcd _ (μ_min h.pos h.unit hc cn) le_rfl hle
  · intro hgt
    rcases D.eq_empty_or_nonempty with e|dn
    · left; simp [e,μ]
    have hdmin := μ_min h.pos h.unit hd dn
    obtain ⟨W,hW⟩ := h.weight_exists hdmin (μ_bounds h.pos h.unit D).2
    have rev := hs D C dn cn hd hc sd sc hcd.symm
    have hle : μ p D ≤ low p K s 0 := by
      by_contra! he
      have hmin : p^(K+s) ≤ low p K s 0 := by
        rw [low_zero,← H_zero]
        exact H_mono h.pos h.unit (Nat.zero_le _) (by omega)
      exact hgt.not_ge (cap (rev _ hmin he.le le_rfl))
    exact Or.inr ⟨W,hW,hle,rev _ hdmin le_rfl hle⟩

theorem value_cost (hs : ShortEnd p z K s t) (ht : 0 < t) (hk : K = t+s)
    (ha : Increasing A) (hb : Increasing B) (sa : Shifted A) (sb : Shifted B)
    (hab : Cross t A B) {F : Point n → ℝ}
    (hf : ∀ a, TailValue p z K s t hm A a (F a)) :
    Cost (first hm)ᶜ (rho p z K s) F
      (fun a => (low p K s 0)⁻¹ * mass p (first hm) (slice (first hm) A a))
      (fun a => (low p K s 0)⁻¹ * mass p (first hm) (slice (first hm) B ((first hm)ᶜ \ a))) := by
  intro α hα hl a hsub
  simp only [← trace_mass,← div_eq_inv_mul]
  rw [← sub_nonneg,eq_comm,← sub_eq_zero]
  obtain ⟨d,hd,hw,he⟩ := hf a
  by_cases ed : d = 0
  · exact h.pair_cost r hs (trace_inc hm ha a) (trace_inc hm hb _)
      (trace_shift sa hsub) (trace_shift sb sdiff_subset) (trace_cross hab hsub)
      ((hd.zero ht ha).mp ed) (hw ed) hα hl
  have hem : traceAt hm A a = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun he => ed ((hd.zero ht ha).mpr he))
  have hdt := hd.1
  obtain _|d := d
  · contradiction
  have hy := μ_mono h.pos h.unit (hd.opposite hab)
  rw [show t-(d+1) = K+s-(s+(s+d)+1) by omega,threshold_mass p (by omega : s+(s+d)+1 ≤ K+s)] at hy
  have hc := h.empty_cost r (hy.trans (h.right_lt (by omega : s+d < K)).le) hα
  rw [hem,show μ p (∅ : Family (K+s)) = 0 by simp [μ],he ed,← Nat.add_assoc]
  exact ⟨hc.1,fun e => ⟨hc.2 e,by simp⟩⟩

theorem local_data (hs : ShortEnd p z K s t) (ht : 0 < t) (hk : K = t+s)
    (hm : K+s ≤ n) (an : A.Nonempty) (ha : Increasing A) (hb : Increasing B)
    (sa : Shifted A) (sb : Shifted B) (hab : Cross t A B) :
    LocalData p (low p K s 0) (first hm) A B := by
  choose F hf using h.value_exists ht hm an ha
  exact ⟨rho p z K s,F,fun a _ => h.value_pos (hf a),h.value_edge ht ha sa hf,
    h.value_cost r hs ht hk ha hb sa sb hab hf⟩
end Bias

def ShortBlocks : Prop := ∀ (t s : ℕ) (p z : ℝ), Bias p z (t+s) s → ShortEnd p z (t+s) s t

theorem tail_of_short (r : Radicals) (hs : ShortBlocks) : TailEstimate := by
  intro n t s p ht hm hp hq hr A B an _ ha hb sa sb hab _
  have h := makeBias ht hp hq hr
  unfold G
  revert hm
  rw [show t+2*s = t+s+s by omega,← low_zero]
  intro hm
  exact h.local_data r (hs _ _ _ _ h) (by omega) rfl hm an ha hb sa sb hab
end LST
