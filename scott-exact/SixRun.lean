module

public import SixCheck
public import SixBand
public import SixFinish

@[expose] public section

namespace TwoColours.Six
open Set Reduced

def early : ℕ → Fr
  | 0 => Fr.frac 5605 10000
  | 1 => Fr.frac 202 1000
  | 2 => Fr.frac 43 1000
  | 3 => Fr.frac 56 10000
  | _ => Fr.frac 3 10000

def late : ℕ → Fr
  | 0 => Fr.frac 122 1000
  | 1 => Fr.frac 43 1000
  | 2 => Fr.frac 12 1000
  | 3 => Fr.frac 2 1000
  | _ => Fr.frac 15 100000

structure Node where
  x : Fr
  y : Fr
  s : Fr

def node (x y s : ℕ) : Node :=
  ⟨Fr.frac x 10000000, Fr.frac y 1000000000, Fr.frac s 10000000000⟩

noncomputable def Node.h (a : Node) := a.x.val+(1-a.x.val)*a.y.val

def Part (a b : Node) : Prop :=
  a.x.val < b.x.val ∧
  Chain (fun j => (early j).val) (fun j => (late j).val)
    a.x.val b.x.val a.h b.h a.s.val b.s.val

theorem Part.join {a b c : Node} (p : Part a b) (q : Part b c) : Part a c :=
  ⟨p.1.trans q.1,p.2.join q.2 p.1 q.1⟩

inductive Mesh where
  | leaf
  | split (mid : Node) (l r : Mesh)

def Mesh.run (R : Fr) (a b : Node) : Mesh → Bool
  | .leaf => check early late a.x b.x a.y b.y R a.s b.s
  | .split m l r => !(m.x.le a.x) && !(b.x.le m.x) && run R a m l && run R m b r

def Fee (a b : Node) (R : Fr) := ∀ v ∈ Ico a.x.val b.x.val, 0 < v →
  Cells.Price 5 (v/(1-v)) (tau v) R.val

lemma strict_fr {a b : Fr} (h : (!a.le b) = true) : b.val < a.val := by
  rw [← not_le,← Fr.vle]
  cases e : a.le b <;> simp [e] at h ⊢

theorem Mesh.sound {R : Fr} {a b : Node} {tree : Mesh}
    (ok : tree.run R a b = true) (hp : Fee a b R) : Part a b := by
  induction tree generalizing a b with
  | leaf =>
    rw [run] at ok
    refine ⟨?_,check_ok ok hp⟩
    simp only [check,Bool.and_eq_true] at ok
    exact strict_fr ok.1.1.1.1.1.1.1.1
  | split m l r hl hr =>
    simp only [run,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ok
    have ha := strict_fr h1
    have hb := strict_fr h2
    exact (hl h3 (fun v hv => hp v ⟨hv.1,hv.2.trans hb⟩)).join
      (hr h4 (fun v hv => hp v ⟨ha.le.trans hv.1,hv.2⟩))

theorem complete {a b : Node} (ha : a.x.val = 0) (hz : 0 < a.h)
    (he : 0.60 ≤ b.x.val) (he' : b.x.val < 1)
    (hc : 1/(11*b.x.val-5) ≤ (early 0).val)
    (hh : b.h = b.x.val) (hs : b.s.val = 0) (p : Part a b) : Weighted 6 := by
  have h := p.2
  rw [ha,hh,hs] at h
  have hi := Chain.endpiece he he' hc (fun j _ => (early j).nn) (fun j _ => (late j).nn)
  obtain ⟨S,anti,_,seg⟩ := h.join hi (by linarith) he'
  refine finish hz anti seg (fun j _ => (early j).nn) ?_
  norm_num [Finset.sum_range_succ,early,late,Fr.frac]

end TwoColours.Six
