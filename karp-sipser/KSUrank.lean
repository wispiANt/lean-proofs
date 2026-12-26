module
public import KSU
@[expose] public section

/-! Earliest arrival times in the warning process. -/
namespace U
open KS KSWarning Finset
noncomputable section
variable {V : Type} {E : V → V → Prop} {P : Finset V}

structure Clock (E : V → V → Prop) (P : Finset V) where
  rank : V → ℕ
  activator : V → V
  step : ∀ v, 0 < rank v → E (activator v) v ∧ v ∉ P ∧ activator v ∉ P ∧
    ∀ w, w ≠ v → w ∉ P → E (activator v) w → 0 < rank w ∧ rank w < rank v
  iff_msg : ∀ v t, 0 < rank v ∧ rank v ≤ t ↔
    ∃ i, outside E P P i v ∧ msg (outside E P P) t i v
  stable : Stable (outside E P P) (fun v => rank v = 0)

theorem Clock.inj (a : Clock E P) {u v : V} (hu : 0 < a.rank u)
    (hv : 0 < a.rank v) (e : a.activator u = a.activator v) : u = v := by
  by_contra ne
  obtain ⟨eu,pu,_,su⟩ := a.step u hu
  obtain ⟨ev,pv,_,sv⟩ := a.step v hv
  exact (lt_asymm (su v (Ne.symm ne) pv (e.symm ▸ ev)).2 (sv u ne pu (e ▸ eu)).2)

theorem Clock.reverse (a : Clock E P) (sym : rev E = E) {u v : V}
    (hu : 0 < a.rank u) (hv : 0 < a.rank v) (e : a.activator u = v) :
    a.activator v = u := by
  by_contra ne
  obtain ⟨ev,_,w,_⟩ := a.step v hv
  have vw : E v (a.activator v) := by rw (occs := .pos [1]) [← sym]; exact ev
  have r := (a.step u hu).2.2.2 _ ne w (e.symm ▸ vw)
  have f := Clock.reverse a sym hv r.1 rfl
  exact ne (a.inj r.1 hu (f.trans e.symm))
termination_by a.rank u + a.rank v
decreasing_by omega

def Arrival (E : V → V → Prop) (v : V) (t : ℕ) :=
  ∃ i, E i v ∧ msg E t i v

open scoped Classical in
def depth (E : V → V → Prop) (v : V) : ℕ :=
  if h : ∃ t, Arrival E v t then Nat.find h else 0

theorem depth_iff (E : V → V → Prop) (v : V) (t : ℕ) :
    0 < depth E v ∧ depth E v ≤ t ↔ Arrival E v t := by
  classical
  unfold depth
  split
  · rename_i h
    have hn := Nat.find_spec h
    constructor
    · rintro ⟨_,le⟩
      induction le with
      | refl => exact hn
      | step _ ih =>
        obtain ⟨i,ei,m⟩ := ih
        exact ⟨i,ei,mono E _ _ _ m⟩
    intro a
    refine ⟨Nat.pos_of_ne_zero ?_,Nat.find_min' h a⟩
    intro eq
    rw [eq] at hn
    obtain ⟨_,_,m⟩ := hn
    exact m
  rename_i no
  exact ⟨fun h => False.elim (Nat.lt_irrefl _ h.1),fun a => False.elim (no ⟨t,a⟩)⟩

def clock [Fintype V] (E : V → V → Prop) (P : Finset V) : Clock E P := by
  classical
  let F := outside E P P
  have arrives (v : V) (hv : 0 < depth F v) : Arrival F v (depth F v) :=
    (depth_iff F v _).mp ⟨hv,le_rfl⟩
  let f := fun v => if h : 0 < depth F v then Classical.choose (arrives v h) else v
  refine ⟨depth F,f,?_,depth_iff F,?_⟩
  · intro v hv
    simp only [f,dite_eq_left hv]
    obtain ⟨e,m⟩ := Classical.choose_spec (arrives v hv)
    refine ⟨e.1,e.2.2,e.2.1,?_⟩
    intro w ne pw ew
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    have m' : msg F n.succ (Classical.choose (arrives v hv)) v := by
      rw [← hn]
      exact m
    obtain ⟨i,_,ei,mi⟩ := m' w ne ⟨ew,e.2.1,pw⟩
    rw [hn]
    obtain ⟨a,b⟩ := (depth_iff F w n).mpr ⟨i,ei,mi⟩
    exact ⟨a,Nat.lt_succ_of_le b⟩
  intro i v e hv
  by_contra! none
  let t := univ.sup (depth F)
  have m : msg F (t+1) i v := by
    intro w ne ew
    have pos : 0 < depth F w := Nat.pos_of_ne_zero (none w ne ew)
    obtain ⟨x,ex,mx⟩ := (depth_iff F w t).mp ⟨pos,le_sup (f := depth F) (mem_univ _)⟩
    refine ⟨x,?_,ex,mx⟩
    rintro rfl
    cases t' : t with
    | zero => rw [t'] at mx; exact mx
    | succ n =>
      rw [t'] at mx
      obtain ⟨j,_,ej,mj⟩ := mx v ne.symm e
      exact (Nat.ne_of_gt ((depth_iff F v n).mpr ⟨j,ej,mj⟩).1) hv
  exact (Nat.ne_of_gt ((depth_iff F v _).mpr ⟨i,e,m⟩).1) hv

end
end U
