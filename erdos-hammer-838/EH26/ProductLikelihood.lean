module

public import EH26.ProductInformation

/-! Read a likelihood by comparing with its adjacent dyadics.
Only finitely many words and observations need simultaneous estimates.
No precision bound uniform in the number of copies is needed. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt EH25.Geo EH25.Opt.Log RealPlane

def half (m : Nat) := (1/2:Rat)^m

theorem half_pos (m : Nat) : 0 < half m := Rat.pow_pos (by decide +kernel)
theorem half_unit (m : Nat) : half m ≤ 1 :=
  power_unit _ (by decide +kernel) (by decide +kernel) _

theorem half_inv (m : Nat) : half m * (2:Rat)^m = 1 := by
  rw [half,← pow_mul, show (1/2:Rat)*2 = 1 by decide +kernel,one_pow]

theorem half_dec {l m : Nat} (h : l ≤ m) : half m ≤ half l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have e := Rat.mul_le_mul_of_nonneg_left (half_unit k) (Rat.le_of_lt (half_pos l))
  rwa [Rat.mul_one,half,half,← pow_add] at e

private theorem bits {x : Rat} (p : 0 < x) (u : x ≤ 1) :
    ∃ a b : Nat, b ≤ a+1 ∧ half b ≤ x ∧ x ≤ half a := by
  obtain ⟨q,_,_,h⟩ := huge _ 1 p 0
  have t := Rat.natCast_le_natCast.mpr (Nat.le_of_lt (power_growth q))
  rw [Rat.natCast_pow,Rat.natCast_ofNat] at t
  have l : half q ≤ x := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=q) (by decide : (0:Rat) < 2))
    rw [half_inv]
    have := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt p)
    grind
  obtain ⟨m,hm,c⟩ := least (P:=fun m => half m ≤ x) ⟨q,l⟩
  cases m with
  | zero => exact ⟨0,0,by decide,hm,by rw [half,Rat.pow_zero]; exact u⟩
  | succ m =>
    have : ¬half m ≤ x := fun e => Nat.not_succ_le_self _ (c _ e)
    exact ⟨m,m+1,Nat.le_refl _,hm,by grind⟩

structure Accurate (a x : Rat) (n : Nat) : Prop where
  small : ∀ m : Nat, (m:Rat)*norm n + 1 < a → x ≤ half m
  large : ∀ m : Nat, a + 1 < (m:Rat)*norm n → half m ≤ x

private theorem accurate {f : Seq} {x : Rat} (p : 0 < x) (u : x ≤ 1)
    (e : Same (series x) f) : Eventually fun n => Accurate (f n) x n := by
  obtain ⟨a,b,ab,lo,hi⟩ := bits p u
  have h1 := (power_same (show (0:Rat) < 1/2 by decide +kernel)
    (by decide +kernel) a).2.trans ((order (Rat.le_of_lt p) (half_unit a) hi).trans e.1)
  have h2 := e.2.trans ((order (Rat.le_of_lt (half_pos b)) u lo).trans
    (power_same (by decide +kernel) (by decide +kernel) b).1)
  obtain ⟨N,t⟩ := h1.eventual (by decide : (0:Rat)<1)
  obtain ⟨M,v⟩ := h2.eventual (by decide : (0:Rat)<1)
  refine ⟨N+M+1,fun n hn => ?_⟩
  have l : (a:Rat)*norm n ≤ f n + 1 := t _ (by omega)
  have r : f n ≤ (b:Rat)*norm n + 1 := v _ (by omega)
  have z := norm_pos n (by omega)
  constructor
  · intro m hm
    have s : (m:Rat) < b := Rat.lt_of_mul_lt_mul_right (c:=norm n) (by grind) (Rat.le_of_lt z)
    have := Rat.natCast_lt_natCast.mp s
    exact Rat.le_trans hi (half_dec (by omega))
  · intro m hm
    have s : (a:Rat) < m := Rat.lt_of_mul_lt_mul_right (c:=norm n) (by grind) (Rat.le_of_lt z)
    have := Rat.natCast_lt_natCast.mp s
    exact Rat.le_trans (half_dec (by omega)) lo

def likelihood (as : List Letter) (rs : List Nat) (q : Row) (f : Observe) (w : Word) :=
  prob rs q w / prob rs (coarse as q f) w

variable {as : List Letter} {rs : List Nat} {q : Row} {w : Word}

theorem Distribution.estimate (h : Distribution as rs q) (f : Observe)
    (hw : ∀ r ∈ rs, w r ∈ as) (p : 0 < prob rs q w) :
    Eventually fun n => Accurate (read rs (info as q f n) w) (likelihood as rs q f w) n := by
  have pw := supported h.nonneg w hw p
  have e := fun r hr => h.range f hr (hw r hr)
  let a := prob rs q w
  let b := prob rs (coarse as q f) w
  have pb : 0 < b := prod_pos _ _ (fun r hr => by have := pw r hr; have := (e r hr).1; grind)
  have ub : b ≤ 1 := by
    have t := prod_le rs (fun r => coarse as q f r (w r)) (fun _ => 1)
      (fun r hr => ⟨Rat.le_trans (Rat.le_of_lt (pw r hr)) (e r hr).1,(e r hr).2⟩)
    rwa [prod_const,one_pow] at t
  have le : a ≤ b := prod_le _ _ _ (fun r hr => ⟨Rat.le_of_lt (pw r hr),(e r hr).1⟩)
  have pos : 0 < a/b := Rat.mul_pos p (Rat.inv_pos.mpr pb)
  have eq : a/b*b = a := Rat.div_mul_cancel (Rat.ne_of_gt pb)
  have unit : a/b ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [eq,Rat.one_mul]; exact le) pb
  have t := product_same pos unit pb ub
  rw [eq] at t
  have g := prod_same rs (fun r => q r (w r)) (fun r hr =>
    ⟨pw r hr,Rat.le_trans (e r hr).1 (e r hr).2⟩)
  have v := prod_same rs (fun r => coarse as q f r (w r))
    (fun r hr => ⟨by have := pw r hr; have := (e r hr).1; grind,(e r hr).2⟩)
  apply accurate pos unit
  have s := (t.symm.trans g).sub v
  apply Same.trans _ (s.trans _)
  · apply Same.eq
    intro n _
    change series (a/b) n = series (a/b) n + series b n - series b n
    grind
  · apply Same.eq
    intro n _
    exact (total_sub _ _ _).symm

theorem Distribution.uniform (h : Distribution as rs q) (nd : rs.Nodup)
    (f : Nat → Observe) (k : Nat) :
    Eventually fun n => ∀ w ∈ box as rs, ∀ j ∈ List.range k, 0 < prob rs q w →
      Accurate (read rs (info as q (f j) n) w) (likelihood as rs q (f j) w) n := by
  apply finite
  intro w hw
  apply finite
  intro j _
  by_cases p : 0 < prob rs q w
  · exact (h.estimate (f j) ((tables_iff _ _ _ nd w).mp hw).1 p).mono (fun _ v _ => v)
  · exact ⟨0,fun _ _ u => False.elim (p u)⟩

theorem Distribution.unit (h : Distribution as rs q) :
    likelihood as rs q (fun _ _ => none) w = prob rs q w := by
  have e : prob rs (coarse as q (fun _ _ => none)) w = 1 := by
    unfold prob
    rw [prod_eq _ _ (fun _ => 1) (fun r hr => h.constant r hr _),prod_const,one_pow]
  rw [likelihood,e,Rat.div_def,show (1:Rat)⁻¹ = 1 by decide +kernel,Rat.mul_one]

end EH26.Geo.Words
