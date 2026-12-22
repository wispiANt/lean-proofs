module

public import EH25.SweepSimulate

/-! The finite one-sweep trajectory lemma. -/

@[expose] public section
namespace EH25.SweepOnline
variable {S X B C : Type} {d : Nat}

namespace Step
variable (g : Step S X B C)

theorem lookup (past : List (S × X)) (ys : List (Entry S X C B d))
    (h : g.Accurate past ys) (ps : List (Entry S X C B d)) (a : Entry S X C B d)
    (fs : List (Entry S X C B d)) (sub : (ps ++ a::fs).Sublist ys)
    (prior : List (S × X)) (sp : prior.Sublist past)
    (j : Fin (d+1)) (len : fs.length = j.val) :
    a.1.color (prior ++ ps.map key) j =
      g.signs a.1.key (prior ++ ps.map key) (fs.map block) := by
  induction ys generalizing past ps prior with
  | nil => simp at sub
  | cons y ys ih =>
    obtain ⟨ok,rest⟩ := h
    rcases List.sublist_cons_iff.mp sub with tail|⟨zs,e,tail⟩
    · exact ih _ rest ps tail prior (List.sublist_append_of_sublist_left sp)
    · cases ps with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simpa using ok prior sp _ (tail.map block) j (by simpa using len)
      | cons x ps =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simpa [key] using ih _ rest ps tail (prior ++ [x.1.key]) (sp.append_right _)

/-- The color table may tabulate over the current candidate and all
future old-record choices. No condition on the current or future letters. -/
def Uniform (zs : List (Entry S X C B d)) : Prop :=
  ∀ (ps qs : List (Entry S X C B d)) a b fs gs,
    (ps ++ a::fs).Sublist zs → (qs ++ b::gs).Sublist zs →
    ps.map Prod.snd = qs.map Prod.snd → fs.length = gs.length → fs.length ≤ d →
    g.signs a.1.key (ps.map key) (fs.map block) =
    g.signs b.1.key (qs.map key) (gs.map block)

theorem uniform {ys zs : List (Entry S X C B d)} (h : g.Accurate [] ys)
    (sub : zs.Sublist ys) (p : Canonical zs) : g.Uniform zs := by
  intro ps qs a b fs gs hp hq e f len
  let j : Fin (d+1) := ⟨fs.length,by omega⟩
  have first := g.lookup [] ys h ps a fs (hp.trans sub) [] (List.nil_sublist _) j rfl
  have second := g.lookup [] ys h qs b gs (hq.trans sub) [] (List.nil_sublist _) j f.symm
  have same := p ps qs a b
    (((List.nil_sublist fs).cons_cons a |>.append_left ps).trans hp)
    (((List.nil_sublist gs).cons_cons b |>.append_left qs).trans hq) e
  exact first.symm.trans ((congrFun same j).trans second)

end Step

def stageBound [Inhabited B] [Inhabited C] (palette : List C) (d : Nat) (w : List B) :=
  supply palette.length d 0 (onlineBound (tracks palette d).length w)

theorem Step.trajectory [Inhabited B] [Inhabited C] (g : Step S X B C)
    (palette : List C) (full : ∀ c, c ∈ palette) (d : Nat) (w : List B)
    (s : S) (xs : List X) (long : stageBound palette d w ≤ xs.length) :
    ∃ (turns : List (Turn S X B)) (zs : List (Entry S X C B d)),
      g.Played s xs turns ∧ (zs.map actual).Sublist turns ∧
      zs.map Prod.snd = w ∧ g.Uniform zs := by
  obtain ⟨act,win⟩ := online (S × X) w (tracks palette d) (tracks_full palette full d)
  obtain ⟨ys,turns,play,len,_,run,proj,h⟩ :=
    g.simulate palette full act [] s xs xs (List.Sublist.refl _) _ long
  obtain ⟨zs,sub,letters,canon⟩ := win ys play (Nat.le_of_eq len.symm)
  exact ⟨turns,zs,run,(sub.map actual).trans proj,letters,g.uniform h sub canon⟩

end EH25.SweepOnline
