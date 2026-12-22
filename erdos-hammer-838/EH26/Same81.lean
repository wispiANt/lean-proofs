module

public import EH26.Load81

/-! The stored normal form is a faithful copy. It requires the same signs and
values as the pass itself, at every word of full colors and every placement. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64 Truth67 Run70 Wire72 Test69
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Records74 (StaticAll fillAll)
open Records75 (Embeds)
open Array74 (formal)

section same
variable {C : Type} [DecidableEq C] {a : Nat} (o : EH26.Sweep.Pivot.OrderTable (Order69.Label a))
  {k d : Nat} (l : Block k d) (x : Matrix R k d) (h : R.Enum.Independent x l)

/-- Two sources with the same required signs and values. -/
structure Same (σ τ : Src C a) : Prop where
  sign : ∀ w t, (σ.required w t).1 = (τ.required w t).1
  value : ∀ w t (N : Nat) (is : List (Fin N)), is.Pairwise (· < ·) → is.length = w.length →
    Truth70.eval o l x h N (is.map Fin.val) (σ.required w t).2 =
      Truth70.eval o l x h N (is.map Fin.val) (τ.required w t).2

variable {o l x h}

theorem Same.refl (σ : Src C a) : Same o l x h σ σ := ⟨fun _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem Same.carries {σ τ : Src C a} (q : Same o l x h σ τ) {B : Type} {f : Term → Term} {up : B → C}
    {os : Observations B a} (c : Carries o l x h σ f up os) : Carries o l x h τ f up os :=
  fun p hp => ⟨(c p hp).1.trans (q.sign _ _),fun N is inc len =>
    ((c p hp).2 N is inc len).trans (q.value _ _ N is inc (by simpa using len))⟩

/-- Equal recipes and equal columns require equal values. -/
theorem Same.of [Inhabited C] {σ τ : Src C a} (graph : σ.graph = τ.graph)
    (cols : ∀ (N : Nat) (ρ : Fin N → C) is,
      formal o l x h σ.menu N ρ is = formal o l x h τ.menu N ρ is) : Same o l x h σ τ := by
  refine ⟨fun w t => ?_,fun w t N is inc len => ?_⟩
  · simp only [Src.required,Records74.entry,graph]
  obtain ⟨ρ,col⟩ := coloring is (inc.imp fun q => Fin.ne_of_lt q) w len
  have one := Records74.value σ.menu id o l x h σ.fixed σ.own id σ.graph w t N ρ is
    (by rw [List.map_id,col])
  have two := Records74.value τ.menu id o l x h τ.fixed τ.own id τ.graph w t N ρ is
    (by rw [List.map_id,col])
  rw [graph,cols,← two] at one
  let n := (τ.graph (w.map id) t).2.1
  have z : ((n+1 : Nat) : Int) •
      (Truth70.eval o l x h N (is.map Fin.val) (σ.required w t).2 -
        Truth70.eval o l x h N (is.map Fin.val) (τ.required w t).2) = 0 := by
    rw [Lean.Grind.AddCommGroup.sub_eq_add_neg,Lean.Grind.IntModule.zsmul_add,Lean.Grind.IntModule.zsmul_neg]
    unfold Src.required
    rw [graph,one]
    exact Lean.Grind.AddCommGroup.add_neg_cancel _
  have := free_ordered _ _ (Int.ne_of_gt (Int.natCast_pos.mpr (Nat.succ_pos n))) z
  grind
end same

theorem block_total {A B : Type} (D : Syntax60.Cert A B) (b : B) :
    Fill62.block D = D.recipe.oldLocal + D.layout.dim b +
      (D.l.new.map fun e => D.layout.dim e + D.size).sum +
      ((D.l.new.map D.layout.dim).sum - D.layout.dim b) := by
  have := Fill62.bound D b
  have w : D.widths D.l.new = (D.l.new.map fun e => D.layout.dim e + D.size).sum := rfl
  rw [Fill62.block,w]
  omega

section stage
variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] {a : Nat} {L : Line C}
  {q : Code} {s : Schedule A} {z : Round A B} {T : Tests} {e : Embeds C B}
  {o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)}
  {k d : Nat} {l : Block k d} {x : Matrix R k d} {h : R.Enum.Independent x l}

omit [DecidableEq A] in
/-- **The normal form is faithful.** -/
theorem Fit.same {S : Supply L.iv L.c} (fit : Fit e.up e.down T (q.pass s z T) S) (cs : List C)
    (full : ∀ b, b ∈ cs) (τ : Src C a)
    (size : Free80.Fits τ.menu S.new.common.length S.width)
    (ok : Joint76.Matches L.c S.new.common S.new.site
      (Joint76.formal o l x h S.new.common.length S.width (glob τ.menu) (loc τ.menu))) :
    Same o l x h (q.normal s z T e cs full τ) τ := by
  haveI : Inhabited C := ⟨L.c ⟨[]⟩⟩
  refine Same.of rfl fun N ρ is => ?_
  unfold formal
  congr 1
  · change ((List.range _).map (glob τ.menu)).map _ = _
    rw [← fit.common,List.map_map]
    exact Joint76.listed _ _ _ size.common _
  · apply congrArg (fun g => is.flatMap g)
    funext i
    change (Truth67.slots (slotted _ cs _) (some (ρ i))).map _ = _
    rw [slotted_slots _ _ _ _ (full _)]
    refine (line_eval fit.stored (glob τ.menu) S.size z.allB ok
      (fun b => fit.width.trans (block_total _ b)) N ρ i).trans ?_
    exact Joint76.listed _ _ _ (size.sites _) _
end stage

/-! ### All stages -/

variable {C : Type} [DecidableEq C] {a : Nat} (o : EH26.Sweep.Pivot.OrderTable (Order69.Label a))
  {k d : Nat} (l : Block k d) (x : Matrix R k d) (h : R.Enum.Independent x l)

/-- Stage by stage, the same required signs and values. -/
def Alike : Srcs C a → Srcs C a → Prop
  | [], [] => True
  | (σ,μ)::ss, (τ,ν)::ts => (Same o l x h σ τ ∧ Same o l x h μ ν) ∧ Alike ss ts
  | _, _ => False

variable {o l x h}

theorem Alike.top {ss ts : Srcs C a} (q : Alike o l x h ss ts) :
    Same o l x h (topSrc ss) (topSrc ts) := by
  cases ss <;> cases ts <;> simp only [Alike] at q
  · exact .refl _
  · exact q.1.1

theorem Alike.carry {ss ts : Srcs C a} (q : Alike o l x h ss ts) {Y : Type}
    [inst : DecidableEq Y] {s : Schedule Y} {e : Embeds C Y} {us : List (Stage a)} {T : Tests}
    (c : AllCarry o l x h s e us ss T) : AllCarry o l x h s e us ts T := by
  revert inst
  induction s generalizing us ss ts T with
  | start => intro _ _; exact trivial
  | play s z ih =>
    intro inst c
    letI := Table66.priorEq z
    cases us with
    | nil => simp only [AllCarry] at c
    | cons v us =>
      cases ss with
      | nil => simp only [AllCarry] at c
      | cons p ss =>
        cases ts with
        | nil => simp only [Alike] at q
        | cons r ts =>
          simp only [Alike] at q
          simp only [AllCarry,StageCarries] at c ⊢
          refine ⟨ih q.2 c.1,?_,fun w hw => q.2.top.carries (c.2.2 w hw)⟩
          have read : Same o l x h (readSrc v p.2 ss) (readSrc v r.2 ts) := by
            unfold readSrc
            split
            · exact q.2.top
            · exact q.1.2
          exact read.carries c.2.1

variable {L : Line C}

/-- The passes themselves as sources. -/
def Chain.own : {Y : Type} → [DecidableEq Y] → {s : Schedule Y} → {e : Embeds C Y} → {T : Tests} →
    Chain L s e T → (Slot s → Src C a) → Srcs C a
  | _, _, .start, _, _, _, _ => []
  | _, _, _, _, _, @Chain.play _ _ _ _ _ _ z _ _ _ rest, σ =>
    letI := Table66.priorEq z
    (σ (.inl true),σ (.inl false)) :: rest.own (σ ∘ .inr)

/-- **The sources which the packet stores are the passes of the strategy.** -/
theorem Chain.alike (cs : List C) (full : ∀ b, b ∈ cs) {Y : Type} [inst : DecidableEq Y]
    {s : Schedule Y} {e : Embeds C Y} {T : Tests} (ch : Chain L s e T) (σ : Slot s → Src C a)
    (fits : ∀ j, Free80.Fits (σ j).menu (ch.supply j).new.common.length (ch.supply j).width)
    (ok : ∀ j, Joint76.Matches L.c (ch.supply j).new.common (ch.supply j).new.site
      (Joint76.formal o l x h (ch.supply j).new.common.length (ch.supply j).width
        (glob (σ j).menu) (loc (σ j).menu))) :
    Alike o l x h (ch.srcs cs full σ) (ch.own σ) := by
  induction ch with
  | start => exact trivial
  | play g rest ih =>
    rename_i s z e T
    letI := Table66.priorEq z
    exact ⟨⟨g.public_fit.same cs full _ (fits (.inl true)) (ok (.inl true)),.refl _⟩,
      ih (σ ∘ .inr) (fun j => fits (.inr j)) fun j => ok (.inr j)⟩

end EH26.Frame.Plan81
