module

public import EH26.RenderKeys

/-! Equivalence at a fixed arena. The only strategy variables read are
the triangles named by some leaf. Skipped answers need no constraints. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane EH25.Opt

theorem transport {a : Code} {q q' : Tree} {y : Nat} {M N : Moves} {p : Pt} {I : Interval}
    (h : LegalPlay a q y M p I) (hy : y ≤ a.last)
    (e : ∀ t l, l ≤ a.last → q' t l = q t l)
    (v : ∀ t l, l ≤ a.last → 0 < q t l → N t (q t l) = M t (q t l)) :
    LegalPlay a q' y N p I := by
  constructor
  · intro t ht l r lr hr
    have hl : l ≤ a.last := by omega
    rw [e _ _ hy] at ht
    rw [e _ _ hl,e _ _ hr]
    intro u w
    rw [v _ _ hl u,v _ _ hr (by omega)]
    exact h.horizontal t ht l r lr hr u w
  · intro t ht l b r lb br hr
    have hl : l ≤ a.last := by omega
    have hb : b ≤ a.last := by omega
    rw [e _ _ hy] at ht
    rw [e _ _ hl,e _ _ hb,e _ _ hr]
    intro u w z
    rw [v _ _ hl u,v _ _ hb (by omega),v _ _ hr (by omega)]
    exact h.three t ht l b r lb br hr u w z
  · intro s t st ht l b r lb br hr
    have hl : l ≤ a.last := by omega
    have hb : b ≤ a.last := by omega
    rw [e _ _ hy] at ht
    rw [e s _ hl,e s _ hb,e s _ hr,e s _ hy,e t _ hb,e t _ hr]
    intro u w z d x j
    rw [v s _ hl u,v t _ hb x,v t _ hr (by omega)]
    exact h.mixedLeft s t st ht l b r lb br hr u w z d x j
  · intro s t st ht l b r lb br hr
    have hl : l ≤ a.last := by omega
    have hb : b ≤ a.last := by omega
    rw [e _ _ hy] at ht
    rw [e s _ hb,e s _ hr,e s _ hl,e s _ hy,e t _ hl,e t _ hb]
    intro u w z d x j
    rw [v t _ hl x,v t _ hb (by omega),v s _ hr (by omega)]
    exact h.mixedRight s t st ht l b r lb br hr u w z d x j
  · intro t ht
    rw [e _ _ hy] at ht
    rw [e _ _ hy,v _ _ hy ht]
    exact h.own t ht
  · intro t ht l ly
    have hl : l ≤ a.last := by omega
    rw [e _ _ hy] at ht
    rw [e _ _ hl,e _ _ hy]
    intro u w
    rw [v _ _ hl u]
    exact h.leftBand t ht l ly u w
  · intro t ht z yz hz
    rw [e _ _ hy] at ht
    rw [e _ _ hy,e _ _ hz]
    intro j
    rw [v _ _ hz (by omega)]
    exact h.rightBand t ht z yz hz j

variable {k c : Nat} {A : Nat → Code} {w : Word}

def fixed (a : Arena k c A) :=
  Form.ex (slots a).length 6 (.all (words c A) fun w => terminal a w (assigned a w))

theorem fixed_iff (ρ : Env Name) (a : Arena k c A) : (fixed a).eval ρ ↔
    ∃ M : Matrix Name (slots a).length 6, ∀ w ∈ words c A,
      a.Finish w (archive (EH26.Sweep.Scalar.extend ops M ρ) (assigned a w)) := by
  rw [fixed,Form.ex_iff]
  apply exists_congr
  intro M
  rw [Form.all_iff]
  exact forall_congr' fun w => forall_congr' fun h => terminal_iff _ _ _ (spells h) _

theorem sound (ρ : Env Name) (a : Arena k c A) (h : (fixed a).eval ρ) : a.Won := by
  obtain ⟨M,t⟩ := (fixed_iff ρ a).mp h
  apply (Arena.play_iff List.pairwise_lt_range (fun _ m => List.mem_range.mp m)).mpr
  let env := EH26.Sweep.Scalar.extend ops M ρ
  refine ⟨fun w => archive env (assigned a (pad c w)),?_,
    fun _ _ _ _ _ ht n => False.elim (n (List.mem_range.mpr ht)),?_⟩
  · intro w hw
    obtain ⟨p,I,l,s⟩ := t _ (pad_mem hw)
    refine ⟨p,I,?_,s⟩
    intro r hr
    simpa only [key_pad hr] using l r hr
  · intro w v _ _ j hj hist r _
    have hp : past a (pad c w) j = past a (pad c v) j := by
      apply (past_iff a j).mpr
      intro i hi s hs
      rw [key_pad hi,key_pad hi]
      exact hist s (List.mem_range.mpr (Nat.lt_trans hs (List.mem_range.mp hj))) hs i hi
    funext x
    simp only [archive,atMoves,assigned,slot,hp]

noncomputable def chooseWord (a : Arena k c A) (t : Nat) (H : PastKey) : Word := by
  classical
  exact if h : ∃ w, Spells c A w ∧ past a w t = H then h.choose else fun _ => none

noncomputable def offer (g : Win k c A) (j : Key) : Triangle :=
  g.give (chooseWord g.arena j.2.1 j.2.2.2) j.1 j.2.1 j.2.2.1

theorem offer_eq (g : Win k c A) (hw : Spells c A w) {r : Nat} (hr : r < c) (t x : Nat) :
    offer g (slot g.arena w r t x) = g.give w r t x := by
  have h : ∃ v, Spells c A v ∧ past g.arena v t = past g.arena w t := ⟨w,hw,rfl⟩
  simp only [offer,slot,chooseWord]
  erw [dif_pos h]
  rw [g.publicMove _ _ h.choose_spec.1 hw t ((past_iff _ _).mp h.choose_spec.2) r hr]

theorem complete (ρ : Env Name) (g : Win k c A) : (fixed g.arena).eval ρ := by
  apply (fixed_iff _ _).mpr
  refine ⟨write g.arena (offer g),?_⟩
  intro w hw
  have h := spells hw
  refine ⟨g.point w,g.band w,?_,g.separated w h⟩
  intro r hr
  apply transport (g.plays w h r hr) (h r hr) (fun _ _ _ => rfl)
  intro t l hl u
  have ht := ((g.arena.refine r hr).finite _ _ hl u).1
  rw [access _ _ ρ (slot_mem _ hw hr ht hl u),offer_eq _ h hr]

theorem fixed_won (ρ : Env Name) (a : Arena k c A) :
    (fixed a).eval ρ ↔ a.Won := by
  refine ⟨sound ρ a,?_⟩
  intro w
  obtain ⟨g,rfl⟩ := Arena.win w
  exact complete ρ g

end EH26.Geo.Words.Game.Render
