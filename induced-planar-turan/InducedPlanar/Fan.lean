module

public import InducedPlanar.Density

@[expose] public section

open SimpleGraph List
namespace PlanarTuran
variable {V : Type} {G : SimpleGraph V} {m : Prop} {x a b c d : V}

set_option maxHeartbeats 1000000 in
theorem noFan (hf : G.IsInducedSubgraphFree (fan m))
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c) (xd : G.Adj x d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (ab : G.Adj a b) (cd : G.Adj c d) (mid : G.Adj b c ↔ m)
    (nac : ¬G.Adj a c) (nad : ¬G.Adj a d) (nbd : ¬G.Adj b d) : False := by
  let f : Fin 5 → V := ![x,a,b,c,d]
  apply hf
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f,xa.ne,xb.ne,xc.ne,xd.ne,ab.ne,ac,ad,bc,bd,cd.ne,
        xa.ne.symm,xb.ne.symm,xc.ne.symm,xd.ne.symm,ab.ne.symm,ac.symm,ad.symm,
        bc.symm,bd.symm,cd.ne.symm]
  refine ⟨⟨⟨f,inj⟩,?_⟩⟩
  intro i j
  change G.Adj (f i) (f j) ↔ (fan m).Adj i j
  fin_cases i <;> fin_cases j <;>
    simp [fan,f,xa,xb,xc,xd,ab,cd,mid,nac,nad,nbd,xa.symm,xb.symm,xc.symm,xd.symm,
      ab.symm,cd.symm,(adj_comm (G := G) (v := b) (u := c)).trans mid,
      mt Adj.symm nac,mt Adj.symm nad,mt Adj.symm nbd]

theorem fan_link (hf : G.IsInducedSubgraphFree (fan m)) : LinkFree G 5 := by
  intro u S hs
  rintro ⟨p⟩
  let f (i : Fin 5) := (p i).val
  have adj (i) : G.Adj u (f i) := hs (p i).property
  have inj : Function.Injective f := fun _ _ h => p.injective (Subtype.ext h)
  have iff (i j) : G.Adj (f i) (f j) ↔ (i.val+1 = j.val ∨ j.val+1 = i.val) :=
    p.map_rel_iff.trans pathGraph_adj
  by_cases hm : m
  · apply noFan hf (adj 0) (adj 1) (adj 2) (adj 3) (inj.ne (by decide))
      (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    all_goals simp [iff,hm]
  apply noFan hf (adj 0) (adj 1) (adj 3) (adj 4) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  all_goals simp [iff,hm]

theorem noCross {A B C D : List V}
    (hp : G.IsWagnerPlanar) (hn : (x::(A++(B++(C++D)))).Nodup)
    (ch : Closed G (A++(B++(C++D))))
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c) (xd : G.Adj x d)
    (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D)
    (ac : G.Adj a c) (bd : G.Adj b d) : False :=
  noWheel hp hn ch (spoke xa ha) (spoke xb hb) (spoke xc hc) (spoke xd hd)
    ⟨_,ha,_,hc,ac⟩ ⟨_,hb,_,hd,bd⟩

end PlanarTuran
