module

public import EH26.ProductLikelihood

/-! Count words in a block fiber using likelihood under the product of
the conditional laws. All denominators are positive on the source word. -/

@[expose] public section
namespace EH26.Geo.Words
open Erdos838.Core EH25.Opt EH25.Geo

variable {as : List Letter} {rs : List Nat} {q : Row} {w : Word} {ts : List Word}
  {f : Observe} {m : Nat}

def Agree (rs : List Nat) (f : Observe) (w v : Word) :=
  ∀ r ∈ rs, f r (v r) = f r (w r)

def conditional (as : List Letter) (q : Row) (f : Observe) (w : Word) : Row :=
  fun r x => (if f r x = f r (w r) then q r x else 0) / coarse as q f r (w r)

theorem Distribution.coarse_pos (h : Distribution as rs q)
    (hw : ∀ r ∈ rs, w r ∈ as) (p : 0 < prob rs q w) (f : Observe) :
    ∀ r ∈ rs, 0 < coarse as q f r (w r) := by
  intro r hr
  have := (h.range f hr (hw r hr)).1
  have := supported h.nonneg w hw p r hr
  grind

theorem Distribution.conditional (h : Distribution as rs q)
    (hw : ∀ r ∈ rs, w r ∈ as) (p : 0 < prob rs q w) (f : Observe) :
    Distribution as rs (conditional as q f w) := by
  have a := h.coarse_pos hw p f
  constructor
  · intro r hr x hx
    apply div_nn _ (a _ hr)
    split
    · exact h.nonneg _ hr _ hx
    · exact Rat.le_refl
  · intro r hr
    change total as (fun x => (if f r x = f r (w r) then q r x else 0) / coarse as q f r (w r)) = 1
    simp only [Rat.div_def,total_right]
    exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (a r hr))

theorem Distribution.conditioned (h : Distribution as rs q)
    (hw : ∀ r ∈ rs, w r ∈ as) (p : 0 < prob rs q w)
    {v : Word} (e : Agree rs f w v) :
    prob rs (Words.conditional as q f w) v = likelihood as rs q f v := by
  have a : ∀ r ∈ rs, coarse as q f r (v r) = coarse as q f r (w r) := by
    intro r hr
    unfold coarse
    rw [e r hr]
  have g := h.coarse_pos hw p f
  have b : 0 < prob rs (coarse as q f) v :=
    prod_pos _ _ (fun r hr => by rw [a r hr]; exact g r hr)
  apply mul_cancel_p _ b
  rw [likelihood,Rat.div_mul_cancel (Rat.ne_of_gt b)]
  unfold prob
  rw [← prod_mul]
  apply prod_eq
  intro r hr
  rw [a r hr,Words.conditional,if_pos (e r hr),Rat.div_mul_cancel (Rat.ne_of_gt (g _ hr))]

theorem sub_prob (h : Distribution as rs q) (nd : rs.Nodup)
    (s : ts.Sublist (box as rs)) : total ts (prob rs q) ≤ 1 := by
  obtain ⟨l,sub,e⟩ := Cutting.complement s
  have t := normalized nd h.normal
  rw [Cutting.total_perm _ e,total_append] at t
  have b : 0 ≤ total l (prob rs q) := total_nonneg l _ (fun w hw =>
    nonneg h.nonneg w ((tables_iff _ _ _ nd w).mp (sub.subset hw)).1)
  grind

theorem fiber_bound (h : Distribution as rs q) (nd : rs.Nodup)
    (hw : ∀ r ∈ rs, w r ∈ as) (p : 0 < prob rs q w)
    (s : ts.Sublist (box as rs)) (e : ∀ v ∈ ts, Agree rs f w v)
    (l : ∀ v ∈ ts, half m ≤ likelihood as rs q f v) :
    ts.length ≤ 2^m := by
  have t := total_le ts (fun _ => half m) (prob rs (conditional as q f w))
    (fun v hv => by rw [h.conditioned hw p (e v hv)]; exact l _ hv)
  rw [total_const] at t
  have u := Rat.le_trans t (sub_prob (h.conditional hw p f) nd s)
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_pow,Rat.natCast_ofNat]
  apply Rat.le_of_mul_le_mul_right _ (half_pos m)
  rwa [Rat.mul_comm _ (half m),Rat.mul_comm ((2:Rat)^m),half_inv,Rat.mul_comm]

theorem many (t : 1 ≤ 2*total ts (prob rs q))
    (l : ∀ w ∈ ts, prob rs q w ≤ half (m+1)) :
    2^m ≤ ts.length := by
  have a := total_le ts (prob rs q) (fun _ => half (m+1)) l
  rw [total_const,half,Rat.pow_succ] at a
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_pow,Rat.natCast_ofNat]
  apply Rat.le_of_mul_le_mul_left _ (half_pos m)
  rw [half_inv]
  unfold half
  have e : (1/2:Rat) * 2 = 1 := by decide +kernel
  have := congrArg (fun x => (ts.length:Rat)*(1/2:Rat)^m*x) e
  grind

end EH26.Geo.Words
