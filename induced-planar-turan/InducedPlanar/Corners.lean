module

public import InducedPlanar.Runs
public import InducedPlanar.Rotation

@[expose] public section

open SimpleGraph List
namespace PlanarTuran
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

def CycleAt (G : SimpleGraph V) (u : V) (n : ℕ) :=
  ∃ l : List V, l.length = n ∧ l.Nodup ∧ Closed G l ∧ ∀ x, x ∈ l ↔ G.Adj u x

theorem corners (hp : G.IsTopologicallyPlanar) (h2 : G.IsVertexConnected 2)
    (hd : ∀ v, 3 ≤ G.degree v) {k : ℕ} (hf : LinkFree G k) :
    ∃ b : V → ℕ, (∑ u, b u) + 4 * G.edgeSet.ncard + 24 ≤ 12 * Nat.card V ∧
      (∀ u, G.degree u ≤ (b u + 1) * (runBound k + 1)) ∧
      ∀ u, b u = 0 → CycleAt G u (G.degree u) := by
  classical
  obtain ⟨P, hP⟩ := rotation hp h2 hd
  let T (u : V) := (bad P).filter fun d => d.fst = u
  let b (u : V) := (T u).card
  have eq : (bad P).card = ∑ u, b u :=
    Finset.card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst) fun _ _ => Finset.mem_univ _
  rw [eq] at hP
  refine ⟨b,hP,?_⟩
  rw [← forall_and]
  intro u
  have hu : 1 ≤ G.degree u := by have := hd u; omega
  obtain ⟨v,inj,rng,step⟩ := localOrder (P := P) hu
  have adj (i) : G.Adj u (v i) := show v i ∈ G.neighborSet u by rw [rng]; exact ⟨i,rfl⟩
  constructor
  · let m := runBound k + 1
    by_contra! h
    have find (i : Fin (b u + 1)) :
        ∃ d ∈ T u, ∃ j : Fin (G.degree u), d.snd = v j ∧ i.val*m ≤ j.val ∧ j.val < (i.val+1)*m := by
      have lt := (Nat.mul_le_mul_right m i.isLt).trans h.le
      rw [Nat.succ_mul] at lt
      let w (j : Fin m) : Fin (G.degree u) := ⟨i.val*m+j.val,by omega⟩
      by_contra none
      have ch : (ofFn (v ∘ w)).IsChain G.Adj := by
        rw [isChain_iff_getElem]
        intro j hj
        simp only [length_ofFn] at hj
        simp only [List.getElem_ofFn,Function.comp_apply]
        rcases step (w ⟨j,by omega⟩) with e|⟨d,hd',hu',he⟩
        · have hh : ((w ⟨j,by omega⟩).val + 1) % G.degree u = (w ⟨j+1,hj⟩).val := by
            simp only [w]; rw [Nat.mod_eq_of_lt (by omega),Nat.add_assoc]
          exact (show (⟨_,Nat.mod_lt _ hu⟩ : Fin (G.degree u)) = w ⟨j+1,hj⟩ from Fin.ext hh) ▸ e
        exact (none ⟨d,Finset.mem_filter.mpr ⟨hd',hu'⟩,_,he,by simp [w],
          by simp only [w,Nat.succ_mul]; omega⟩).elim
      have hi : Function.Injective w := fun a b he =>
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
      have r := run_length ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp hp) hf _
        (nodup_ofFn.mpr (inj.comp hi)) ch (x := u) (by
          intro x hx; obtain ⟨a,rfl⟩ := mem_ofFn.mp hx; exact adj _)
      rw [length_ofFn] at r
      exact Nat.not_succ_le_self _ r
    choose d dd j he hl ht using find
    have di : Function.Injective d := by
      have ne (a c) (hac : a < c) (e : d a = d c) : False := by
        have hj := inj ((he a).symm.trans ((congrArg (fun t : G.Dart => t.snd) e).trans (he c)))
        have le := (ht a).trans_le ((Nat.mul_le_mul_right m (show a.val+1 ≤ c.val from hac)).trans (hl c))
        exact (ne_of_lt le) (congrArg Fin.val hj)
      intro a c e
      exact le_antisymm (le_of_not_gt fun h => ne c a h e.symm) (le_of_not_gt fun h => ne a c h e)
    have impossible := Finset.card_le_card_of_injOn (s := Finset.univ) (t := T u) d
      (fun a _ => dd a) di.injOn
    rw [Finset.card_univ,Fintype.card_fin] at impossible
    exact Nat.not_succ_le_self _ impossible
  intro hb
  refine ⟨ofFn v,length_ofFn,nodup_ofFn.mpr inj,?_,?_⟩
  · rw [Closed,← rotate_eq_drop_append_take (by simpa using hu : 1 ≤ (ofFn v).length),
      forall₂_iff_get]
    refine ⟨by simp,?_⟩
    intro i hi hi'
    simp only [get_eq_getElem,getElem_rotate,List.getElem_ofFn,length_ofFn]
    rcases step ⟨i,by simpa using hi⟩ with e|⟨d,hb',hu',_⟩
    · exact e
    have : 0 < b u := Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨hb',hu'⟩⟩
    omega
  intro x
  change x ∈ ofFn v ↔ x ∈ G.neighborSet u
  rw [mem_ofFn]
  exact (Set.ext_iff.mp rng x).symm
end PlanarTuran
