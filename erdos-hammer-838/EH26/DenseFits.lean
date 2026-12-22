module

public import EH26.DenseCode

/-! Exact equality with the post-pruning ledger at every precision.
Do not assume that transcript IDs are the canonical left endpoints. -/

@[expose] public section
noncomputable section
namespace EH26.Laws.Source.Cohort
open Erdos838.Core EH25.Geo EH25.Opt Registers Dense Geo.Words.Game.Marker
variable {X : Type} {k d Z G K C : Nat} {s : Source X k d} {w : s.Sample}
  (z : s.Cohort w) (i : s.Class w) (p : Pruning (Grid X)) (t : z.u.T i)
  (hz : 0 < Z) (hours : s.slots = List.range ((k-1)*Z))

theorem known (x : Grid X) (hx : x ∈ z.sample i p t) (a : Nat) :
    z.name i a t x ∈ List.range (cap k) :=
  List.mem_range.mpr (z.small i a t x (z.sample_sub i p t hx))

include hours in
theorem zero_entry (m : Nat) : z.newH i p m 0 t = 0 := by
  apply Dense.single (z.sample i p t) _ _ m List.nodup_range (fun x hx => z.known i p t x hx 0)
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := z.complete i p t hx
  obtain ⟨v,hv,rfl⟩ := z.complete i p t hy
  rcases Nat.lt_trichotomy u v with lt|rfl|gt
  · exact z.initial i p t hours lt hv
  · rfl
  · exact (z.initial i p t hours gt hu).symm

theorem statistic (G : Nat) (hd : 0 < d) (m j : Nat) :
    Extract.stat k m j ⟨(z.blocks i p t G hz hours).copy.code,z.distribution i p t⟩ =
    z.newH i p m ((k-1)*Z) t - z.newH i p m ((s.F.windows hd Z hz).start j) t := by
  let a := z.letter i p t
  let c := (z.blocks i p t G hz hours).code
  have part := Dense.partition _ _ (z.sample_pos i p t) (z.letter_ok i p t)
  have eq : Log.H (z.sample i p t) (padded (Extract.letters k)) (id ∘ a) m =
      z.newH i p m ((k-1)*Z) t :=
    Dense.rename _ _ _ _ _ _ (Extract.distinct k) List.nodup_range (z.letter_ok i p t)
      (fun x h => z.known i p t x h _) (fun _ h _ u => z.terminal i p t hours h u)
  unfold Extract.stat
  change partitionH _ _ id _ (Dense.weights (z.sample i p t) a) -
    (if j = 0 then 0 else partitionH _ _ (c.prior j) _ (Dense.weights (z.sample i p t) a)) = _
  rw [part id m,eq]
  split
  · subst j
    rw [show (s.F.windows hd Z hz).start 0 = 0 from if_pos rfl,z.zero_entry i p t hours]
  · rename_i hj
    have u : (s.F.windows hd Z hz).start j = (k-1)*Z-j*Z := if_neg hj
    rw [u,part (c.prior j) m]
    apply congrArg (_ - ·)
    exact Dense.rename _ _ _ _ _ _ (Extract.distinct k) List.nodup_range
      (fun x h => c.prior_mem _ (cap_pos k) j _ (z.letter_ok i p t x h))
      (fun x h => z.known i p t x h _) (fun _ h _ v => z.interpret i p t G hz hours j h v)

variable {z} {ρ : Rat}
    (h : z.Setup G ((k-1)*Z) ρ) (l : Tape X k d K ((k-1)*Z))
    (b : s.Checks w K ((k-1)*Z) C)

theorem living (ht : kept i h l b t) :
    z.sample i (h.cut l b) t = live i h l b t := by
  have e : (live i h l b t).length ≠ 0 := Nat.ne_of_gt (of_decide_eq_true ht)
  exact if_neg e

theorem empty (ht : ¬kept i h l b t) (m a : Nat) :
    z.newH i (h.cut l b) m a t = 0 := by
  let p := h.cut l b
  have e : (live i h l b t).length = 0 :=
    Nat.eq_zero_of_not_pos (fun v => ht (decide_eq_true v))
  have u : z.sample i p t = (z.rows i t).take 1 := if_pos e
  apply Dense.single (z.sample i p t) _ _ m List.nodup_range (fun x hx => z.known i p t x hx _)
  intro x hx y hy
  rw [u] at hx hy
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp hy
  have v : a = b := by rw [List.length_take] at ha hb; omega
  subst b
  rfl

theorem fits (hd : 0 < d) (m j : Nat) :
    (if kept i h l b t then Extract.stat k m j
      ⟨(z.blocks i (h.cut l b) t G hz h.clock).copy.code,z.distribution i (h.cut l b) t⟩
    else 0) =
      z.newH i (h.cut l b) m ((k-1)*Z) t -
      z.newH i (h.cut l b) m ((s.F.windows hd Z hz).start j) t := by
  split
  · exact z.statistic i _ t hz h.clock G hd m j
  · rename_i ht
    rw [empty i t h l b ht,empty i t h l b ht]
    grind

theorem witnesses (ht : kept i h l b t) (a : Nat)
    (ha : a ∈ (z.blocks i (h.cut l b) t G hz h.clock).copy.slots (schedule k Z hz).clock) :
    Fork i h l b t a := by
  obtain ⟨ha,x,hx,y,hy,e,u⟩ := Blocks.used.mp (Blocks.slot_exact.mp ha)
  have m := living i t h l b ht
  refine ⟨ha,_,m ▸ z.rep_mem i _ t hx,_,m ▸ z.rep_mem i _ t hy,e,u⟩

end EH26.Laws.Source.Cohort
