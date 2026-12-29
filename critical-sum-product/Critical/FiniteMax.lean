module
public import Critical.HazardOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Real Filter Topology Finset
namespace Critical.Finite
local notation "I" => Set.Ioo (0 : ℝ) 1
local notation "J" n => Set.Icc (0 : ℝ) (n : ℝ)
variable {n r t : ℕ} {u v q : ℝ}

theorem F_zero (hu : u ∈ J n) : F n 0 u = 1 := by
  rcases hu.2.eq_or_lt with e|l
  · rw [e,F_top]
  simpa [F] using beta_split (q := 0) (by linarith [hu.1] : 0 < u+1) (sub_pos.mpr l)

theorem logF_cont (hu : u ∈ J n) (hq : q ∈ I) :
    ContinuousOn (fun x => log (F n x u)) (Set.Icc 0 q) := by
  have c : Continuous (fun x => F n x u) := by
    rcases hu.2.eq_or_lt with e|l
    · simp [e]; exact continuous_const
    exact Gap.tail_cont (by linarith [hu.1]) (sub_pos.mpr l)
  apply c.continuousOn.log
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,F_zero hu]; exact one_ne_zero
  exact (F_pos hu ⟨h,hx.2.trans_lt hq.2⟩).ne'

theorem logF_deriv (hu : u ∈ J n) (hq : q ∈ I) :
    HasDerivAt (fun x => log (F n x u)) (-haz n u q/(q*(1-q))) q := by
  convert (F_deriv hu hq).log (F_pos hu hq).ne' using 1
  unfold haz
  have a := hq.1
  field_simp

theorem mid_lt (hu : u ∈ J n) (hv : v ∈ J n) (h : u < v) (hq : q ∈ I) :
    log (F n q u) + log (F n q v) < 2*log (F n q ((u+v)/2)) := by
  have hm : (u+v)/2 ∈ J n := by constructor <;> linarith [hu.1,hv.2]
  let f := fun x => 2*log (F n x ((u+v)/2)) - (log (F n x u) + log (F n x v))
  have m : StrictMonoOn f (Set.Icc 0 q) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (((logF_cont hm hq).const_mul 2).sub ((logF_cont hu hq).add (logF_cont hv hq)))
    rw [interior_Icc]
    intro x hx
    have a : x ∈ I := ⟨hx.1,hx.2.trans hq.2⟩
    have d := ((logF_deriv hm a).const_mul 2).sub ((logF_deriv hu a).add (logF_deriv hv a))
    rw [d.deriv,← mul_div_assoc,← add_div,← sub_div]
    exact div_pos (by linarith [haz_mid hu hv h a]) (mul_pos a.1 (sub_pos.mpr a.2))
  have z := m (Set.left_mem_Icc.mpr hq.1.le) (Set.right_mem_Icc.mpr hq.1.le) hq.1
  unfold f at z
  rw [F_zero hm,F_zero hu,F_zero hv,log_one] at z
  linarith

theorem mid (hu : u ∈ J n) (hv : v ∈ J n) (h : u ≠ v) (hq : q ∈ I) :
    log (F n q u) + log (F n q v) < 2*log (F n q ((u+v)/2)) := by
  rcases h.lt_or_gt with a|a
  · exact mid_lt hu hv a hq
  rw [add_comm u v,add_comm (log _)]
  exact mid_lt hv hu a hq

def simplex (r n t : ℕ) : Set (Fin r → ℝ) :=
  Set.Icc 0 (fun _ => n) ∩ {c | ∑ i, c i = ((n-t : ℕ) : ℝ)}
def H (p : Fin r → ℝ) (n : ℕ) (c : Fin r → ℝ) := ∏ i, F n (1-p i) (c i)
variable {p c d : Fin r → ℝ}

theorem simple_mem (h : c ∈ simplex r n t) (i) : c i ∈ J n := ⟨h.1.1 i,h.1.2 i⟩

theorem caps_mem {a : Fin r → ℕ} (s : ∑ i, (a i : ℕ) = n-t) : (fun i : Fin r => (a i : ℝ)) ∈ simplex r n t := by
  refine ⟨⟨fun i => Nat.cast_nonneg _,fun i => ?_⟩,?_⟩
  · change (a i : ℝ) ≤ n
    exact_mod_cast (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (s.le.trans (Nat.sub_le _ _))
  change ∑ i, (a i : ℝ) = _
  exact_mod_cast s

theorem H_pos (hp : Parameters p) (hc : c ∈ simplex r n t) : 0 < H p n c :=
  prod_pos fun i _ => F_pos (simple_mem hc i) (hp.omit i)

theorem logH (hp : Parameters p) (hc : c ∈ simplex r n t) :
    log (H p n c) = ∑ i, log (F n (1-p i) (c i)) :=
  log_prod fun i _ => (F_pos (simple_mem hc i) (hp.omit i)).ne'

theorem unique (hp : Parameters p) (hc : c ∈ simplex r n t) (hd : d ∈ simplex r n t)
    (m : IsMaxOn (H p n) (simplex r n t) c) (g : H p n c ≤ H p n d) : c = d := by
  by_contra h
  obtain ⟨j,e⟩ := Function.ne_iff.mp h
  let w := fun i => (c i+d i)/2
  have hw : w ∈ simplex r n t := by
    have a (i) : w i ∈ J n := by
      unfold w; constructor <;> linarith [(simple_mem hc i).1,(simple_mem hd i).1,
        (simple_mem hc i).2,(simple_mem hd i).2]
    refine ⟨⟨fun i => (a i).1,fun i => (a i).2⟩,?_⟩
    change ∑ i, w i = _
    unfold w
    rw [← sum_div,sum_add_distrib,hc.2,hd.2]; ring
  have l := log_le_log (H_pos hp hw) (m hw)
  have b := log_le_log (H_pos hp hc) g
  have u : log (H p n c)+log (H p n d) < 2*log (H p n w) := by
    rw [logH hp hc,logH hp hd,logH hp hw,← sum_add_distrib,mul_sum]
    apply sum_lt_sum
    · intro i _
      by_cases a : c i = d i
      · unfold w; rw [a,show (d i+d i)/2=d i by ring]; exact (two_mul _).ge
      exact (mid (simple_mem hc i) (simple_mem hd i) a (hp.omit i)).le
    exact ⟨j,mem_univ _,mid (simple_mem hc j) (simple_mem hd j) e (hp.omit j)⟩
  linarith

theorem caps_exist (hr : 2 ≤ r) (n t : ℕ) : ∃ a : Fin r → ℕ, ∑ i, a i = n-t := by
  let j : Fin r := ⟨0,by omega⟩
  exact ⟨fun i => if i = j then n-t else 0,by simp⟩

theorem maximum (hp : Parameters p) (n t : ℕ) :
    ∃ c ∈ simplex r n t, IsMaxOn (H p n) (simplex r n t) c := by
  have s : IsCompact (simplex r n t) :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨a,ha⟩ := caps_exist hp.rows n t
  apply s.exists_isMaxOn ⟨_,caps_mem ha⟩
  apply continuousOn_finsetProd
  intro i _
  apply (F_continuous n (hp.omit i)).comp (continuous_apply i).continuousOn
  intro x hx
  exact ⟨(neg_nonpos.mpr zero_le_one).trans (simple_mem hx i).1,(simple_mem hx i).2⟩

theorem equal_bias (hp : Parameters p) (he : ∀ i j, p i = p j)
    (hc : c ∈ simplex r n t) (m : IsMaxOn (H p n) (simplex r n t) c) :
    ∀ i, c i = ((n-t : ℕ) : ℝ)/r := by
  have e (i j) : c i = c j := by
    let f := Equiv.swap i j
    have d : c ∘ f ∈ simplex r n t :=
      ⟨⟨fun x => (simple_mem hc (f x)).1,fun x => (simple_mem hc (f x)).2⟩,
        (Equiv.sum_comp f c).trans hc.2⟩
    have h : H p n (c ∘ f) = H p n c :=
      Fintype.prod_equiv f _ _ fun x => by rw [Function.comp_apply,he x (f x)]
    simpa [f] using congrFun (unique hp hc d m h.ge) i
  intro i
  have hr : (r:ℝ) ≠ 0 := by have := hp.rows; exact_mod_cast (show r ≠ 0 by omega)
  have a : ∑ _j : Fin r, c i = ((n-t : ℕ) : ℝ) :=
    (sum_congr rfl (fun j _ => e i j)).trans hc.2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at a
  exact (eq_div_iff hr).mpr a
end Critical.Finite
