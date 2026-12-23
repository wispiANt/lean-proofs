module
public import FourHoles.Geometry

@[expose] public section
namespace FourHoles
open List
open scoped Classical
noncomputable section

def sites (l : List P) := (l.map pt).toFinset

theorem distinct {l : List P} (h : (l.map P.x).Nodup) : (l.map pt).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp h).imp
  intro a b hne he
  apply hne
  have e := congrFun he 0
  simpa [pt] using e

theorem counts {l : List P} (h : (l.map pt).Nodup) : (sites l).card = l.length := by
  rw [sites, List.toFinset_card_of_nodup h, List.length_map]

/-- Filtering preserves the order needed by the triangular scans. -/
theorem selectSites {l : List P} (h : (l.map pt).Nodup)
    {Q : Finset Point} (sub : Q ⊆ sites l) :
    ∃ t, t <+ l ∧ t.length = Q.card ∧ ∀ a ∈ t, pt a ∈ Q := by
  let t := l.filter fun a => decide (pt a ∈ Q)
  have st : t <+ l := filter_sublist
  have mem : ∀ a ∈ t, pt a ∈ Q := by
    intro a ha
    exact of_decide_eq_true (mem_filter.mp ha).2
  have eq : sites t = Q := by
    ext x
    simp only [sites, mem_toFinset, mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact mem a ha
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp (mem_toFinset.mp (sub hx))
      exact ⟨a,mem_filter.mpr ⟨ha,decide_eq_true hx⟩,rfl⟩
  exact ⟨t, st, (counts ((st.map pt).nodup h)).symm.trans (congrArg Finset.card eq), mem⟩

theorem general {l : List P} (h : (l.map pt).Nodup)
    (gp : ∀ a b c, [a,b,c] <+ l → side a b c ≠ 0) :
    GeneralPosition (sites l) := by
  intro T sub card
  obtain ⟨t,st,len,mem⟩ := selectSites h sub
  rw [card] at len
  obtain ⟨a,_,rfl,la⟩ := length_eq_succ_iff.mp len
  obtain ⟨b,_,rfl,lb⟩ := length_eq_succ_iff.mp la
  obtain ⟨c,_,rfl,lc⟩ := length_eq_succ_iff.mp lb
  obtain rfl := length_eq_zero_iff.mp lc
  exact ⟨_, mem a (by simp), _, mem b (by simp), _, mem c (by simp), nonzero (gp a b c st)⟩

theorem noQuartet {l : List P} (h : (l.map pt).Nodup) (safe : SafeFour l)
    {Q : Finset Point} (sub : Q ⊆ sites l) (card : Q.card = 4)
    (extreme : ∀ p ∈ Q, p ∉ convexHull ℝ ((Q : Set Point) \ {p}))
    (empty : ∀ p ∈ sites allSites, p ∈ convexHull ℝ (Q : Set Point) → p ∈ Q) : False := by
  have impossible : ∀ a b c, pt a ∈ Q → pt b ∈ Q → pt c ∈ Q → Blocked a b c → False := by
    rintro a b c ha hb hc ⟨q,hq,insideQ⟩
    obtain ⟨ea,eb,ec,conv⟩ := strict_inside insideQ
    have mem : pt q ∈ sites allSites := mem_toFinset.mpr (mem_map.mpr ⟨_,hq,rfl⟩)
    have inQ := empty _ mem (conv Q ha hb hc)
    exact extreme _ inQ (conv _ ⟨ha,ea.symm⟩ ⟨hb,eb.symm⟩ ⟨hc,ec.symm⟩)
  obtain ⟨t,st,len,mem⟩ := selectSites h sub
  rw [card] at len
  obtain ⟨a,_,rfl,la⟩ := length_eq_succ_iff.mp len
  obtain ⟨b,_,rfl,lb⟩ := length_eq_succ_iff.mp la
  obtain ⟨c,_,rfl,lc⟩ := length_eq_succ_iff.mp lb
  obtain ⟨d,_,rfl,ld⟩ := length_eq_succ_iff.mp lc
  obtain rfl := length_eq_zero_iff.mp ld
  have ma := mem a (by simp)
  have mb := mem b (by simp)
  have mc := mem c (by simp)
  have md := mem d (by simp)
  rcases safe a b c d st with t | t | t | t
  · exact impossible _ _ _ ma mb mc t
  · exact impossible _ _ _ ma mb md t
  · exact impossible _ _ _ ma mc md t
  · exact impossible _ _ _ mb mc md t

end
end FourHoles
