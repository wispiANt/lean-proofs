module

public import EH26.ObserveCharge
public import EH26.ObserveEnergy
public import EH26.ParamSchedule

/-! Conditional charges for heavy, sparse, and arbitrary observations. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open EH25.Opt (cap)

def live (P : Posterior F) := bit (1 < P.xs.length)
def cone (P : Posterior F) := F.potential P.xs

theorem live_le (S : Stage P) {a} (h : Occurs S.law a) : live (S.after a) ≤ live P := by
  have := (S.range h).1.length_le
  unfold live
  by_cases e : 1 < P.xs.length
  · rw [bit_yes e]; exact bit_le _
  rw [bit_no e,bit_no (show ¬1 < (S.after a).xs.length by omega)]
  exact Rat.le_refl

theorem cone_le (S : Stage P) (j) (h : Occurs S.law j) : cone (S.after j) ≤ cone P :=
  restrict_potential (S.range h).1

theorem cone_nn (P : Posterior F) : 0 ≤ cone P :=
  total_nonneg _ _ fun _ _ => Rat.natCast_nonneg

theorem mean_live (S : Stage P) : S.law.mean (fun j => live (S.after j)) ≤ live P := by
  rw [← S.law.constant (live P)]
  exact mono _ fun _ h => live_le S h

theorem mean_cone (S : Stage P) : S.law.mean (fun j => cone (S.after j)) ≤ cone P := by
  rw [← S.law.constant (cone P)]
  exact mono _ (cone_le S)

def heavy (P : Posterior F) (x : Point) := Stage.plain P (fun y => decide (x = y))

theorem heavy_cost {x} (hx : x ∈ P.xs) (go : 1 < P.xs.length) :
    P.μ x + (heavy P x).law.mean (fun a => live ((heavy P x).after a)) ≤ live P := by
  let f := fun y => decide (x = y)
  let Q := (ask P f).update
  have u : (Q true).xs.length ≤ 1 := by
    have e : (ask P f).keep true = P.xs.filter (fun y => decide (x = y)) := by
      simp [Channel.keep,ask,f]
    have m : Occurs (ask P f).publicLaw true := by
      apply in_law.mpr
      have l : f x ∈ (ask P f).options :=
        (Cutting.dedup (P.xs.map f)).choose_spec.2.2 _ (List.mem_map_of_mem hx)
      have b : (ask P f).rate x true ≤ (ask P f).mass true :=
        Cutting.item_le (w:=fun y => (ask P f).rate y true)
          (fun _ h => (ask P f).rate_nn _ h _) hx
      have z : 0 < (ask P f).rate x true := by
        rw [Channel.rate,if_pos (show (ask P f).sees x true from decide_eq_true rfl)]
        exact div_pos (P.pos _ hx) ((ask P f).pos _ hx)
      have v : (ask P f).base true = 1 := rfl
      rw [show f x = true from decide_eq_true rfl] at l
      exact ⟨l,by rw [v,Rat.one_mul]; grind⟩
    have sub : (Q true).xs ⊆ [x] := by
      intro y hy
      have h : f y = true := (((ask P f).mem m).mp hy).2
      exact List.mem_singleton.mpr (of_decide_eq_true h).symm
    exact Geo.cover (F.valid.sub (Q true).sub).order.nd sub
  rw [(heavy P x).mean live]
  change P.μ x + (ask P f).publicLaw.mean (fun a => live (Q a)) ≤ live P
  rw [response,← P.diagonal hx,← P.add,live,bit_yes go]
  apply P.bound
  intro y _
  by_cases b : x = y
  · rw [bit_yes b,show f y = true from decide_eq_true b,live,bit_no (Nat.not_lt.mpr u)]
    grind
  rw [bit_no b,Rat.zero_add]
  exact bit_le _

def resolution (F : Frame k d) := 16*(F.q+1)
theorem res_pos (F : Frame k d) : 0 < resolution F := by unfold resolution; omega
def sparse (P : Posterior F) := Stage.plain P (P.code (res_pos F))

theorem sparse_cost (light : ∀ x ∈ P.xs, P.μ x ≤ 1/4)
    (rare : ∀ i < F.q, P.density i ≤ Param.density d) :
    1 + 4*Param.slope d*(sparse P).law.mean (fun j => cone ((sparse P).after j)) ≤
      4*Param.slope d*cone P := by
  obtain ⟨ps,pg,pt,big,small⟩ := Param.admissible d
  let ht := res_pos F
  let f := P.code ht
  let Q := (ask P f).update
  have eq (x : Point) : (ask P f).keep (f x) = P.cell ht x := by
    simp [Channel.keep,ask,Posterior.cell,f]
    apply List.filter_congr
    intro y _
    exact Bool.eq_iff_iff.mpr (by simp)
  have p := P.sparse_step ht (Nat.le_refl _) light ps pg pt big small rare
  have u : (ask P f).publicLaw.mean (fun a => cone (Q a)) =
      P.avg (fun x => F.potential (P.cell ht x)) := by
    rw [← (ask P f).marginal (fun x => F.potential (P.cell ht x))]
    apply congr_mean
    intro a ha
    rw [← (Q a).const (cone (Q a))]
    apply total_eq
    intro x hx
    have h : f x = a := (((ask P f).mem ha).mp hx).2
    have e : (Q a).xs = P.cell ht x := by
      rw [← eq x,h]
      simp only [Q,Channel.update,dif_pos ((ask P f).valid ha).2.1]
    dsimp only [cone]; rw [e]
  have r : P.progress ht + P.avg (fun x => F.potential (P.cell ht x)) = cone P := by
    rw [Posterior.progress,← P.add]
    have e (a b : Rat) : a-b+b=a := by grind
    simp only [e,P.const,cone]
  rw [(sparse P).mean cone]
  change 1+4*Param.slope d*(ask P f).publicLaw.mean (fun a => cone (Q a)) ≤ _
  rw [u,← r]
  grind

end EH26.Observe
