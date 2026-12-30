module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section
namespace Shore
open SimpleGraph Set
variable {V : Type*} [Finite V] {T : SimpleGraph V}

def Joined (T : SimpleGraph V) (S : Set V) (r : V) : Prop :=
  r ∈ S ∧ ∀ P : V → Prop, P r →
    (∀ u ∈ S, ∀ v ∈ S, T.Adj u v → P u → P v) → ∀ v ∈ S, P v

omit [Finite V] in
lemma joined_full (ht : T.Connected) (r : V) : Joined T univ r := by
  refine ⟨mem_univ _, fun P hr step v _ => ?_⟩
  apply (ht v r).elim
  intro p
  -- propagate backwards from the endpoint
  suffices ∀ u w, T.Walk u w → P w → P u from this v r p (by assumption)
  intro u w walk
  induction walk with
  | nil => exact id
  | cons h _ ih => exact fun hw => step _ trivial _ trivial h.symm (ih hw)

/-- Cut a single branch at the root. The step combines the two disjoint
pieces by one edge. The allowed domain can already exclude a parent. -/
theorem branch_induction (ht : T.IsAcyclic) (D : Set V) (P : Set V → V → Prop)
    (base : ∀ r ∈ D, P {r} r)
    (join : ∀ L R : Set V, ∀ r c, L ∪ R ⊆ D → r ∈ L → c ∈ R → Disjoint L R →
      T.Adj r c → (∀ u ∈ L, ∀ v ∈ R, T.Adj u v → u = r ∧ v = c) →
      P L r → P R c → P (L ∪ R) r)
    (S : Set V) (r : V) (hs : S ⊆ D) (h : Joined T S r) : P S r := by
  classical
  by_cases hn : ∃ c ∈ S, T.Adj r c
  · obtain ⟨c,hc,he⟩ := hn
    let H := T.deleteEdges {s(r,c)}
    let L := {v ∈ S | H.Reachable r v}
    let R := S \ L
    have hr : r ∈ L := ⟨h.1,Reachable.rfl⟩
    have hc' : c ∈ R := ⟨hc,fun h' => isBridge_iff.mp
      (isAcyclic_iff_forall_adj_isBridge.mp ht he) h'.2⟩
    have hl : L ⊆ S := fun _ hu => hu.1
    have hu : L ∪ R = S := union_sdiff_cancel hl
    have hd : Disjoint L R := disjoint_sdiff_right
    have cross : ∀ u ∈ L, ∀ v ∈ R, T.Adj u v → u = r ∧ v = c := by
      intro u a v b uv
      have eq : s(u,v) = s(r,c) := by
        by_contra ne
        exact b.2 ⟨b.1,a.2.trans (show H.Adj u v from deleteEdges_adj.mpr ⟨uv,ne⟩).reachable⟩
      exact (Sym2.eq_iff.mp eq).resolve_right fun eq' => b.2 (eq'.2.symm ▸ hr)
    have jl : Joined T L r := by
      refine ⟨hr,fun Q qr step => ?_⟩
      have all := h.2 (fun v => v ∈ L → Q v) (fun _ => qr)
      intro v hv
      refine all ?_ v hv.1 hv
      intro u us w ws uw ih hw
      by_cases a : u ∈ L
      · exact step _ a _ hw uw (ih a)
      · exact (cross w hw u ⟨us,a⟩ uw.symm).1.symm ▸ qr
    have jr : Joined T R c := by
      refine ⟨hc',fun Q qc step => ?_⟩
      have all := h.2 (fun v => v ∈ R → Q v) (fun a => (a.2 hr).elim)
      intro v hv
      refine all ?_ v hv.1 hv
      intro u us w ws uw ih hw
      by_cases a : u ∈ L
      · exact (cross u a w hw uw).2.symm ▸ qc
      · exact step _ ⟨us,a⟩ _ hw uw (ih ⟨us,a⟩)
    have ltL : L.ncard < S.ncard := ncard_lt_ncard ⟨hl, fun e => hc'.2 (e hc)⟩
    have ltR : R.ncard < S.ncard := ncard_lt_ncard ⟨sdiff_subset, fun e => (e h.1).2 hr⟩
    exact hu ▸ join L R r c (hu.symm ▸ hs) hr hc' hd he cross
      (branch_induction ht D P base join L r (hl.trans hs) jl)
      (branch_induction ht D P base join R c (sdiff_subset.trans hs) jr)
  · have e : S = {r} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr h.1)
      exact fun v hv => h.2 (· = r) rfl (fun _ _ w hw uw eq =>
        (hn ⟨w,hw,eq ▸ uw⟩).elim) v hv
    rw [e]
    exact base r (hs h.1)
termination_by S.ncard
decreasing_by
  · exact ltL
  · exact ltR

variable {A B X Y : Type*} [Finite B] [Finite Y]

/-- Extend a partial column labelling, keeping the row images fixed.
Every omitted column must have a unique parent. -/
theorem restore (G : X → Y → Prop) (E : A → B → Prop) (f : A → X)
    (hd : ∀ x, Nat.card B ≤ Nat.card {y // G x y})
    (S : Set B) (g : B → Y) (hg : InjOn g S)
    (ok : ∀ b ∈ S, ∀ a, E a b → G (f a) (g b))
    (leaves : ∀ b ∉ S, ∃! a, E a b) :
    ∃ g' : B ↪ Y, (∀ b ∈ S, g' b = g b) ∧ ∀ a b, E a b → G (f a) (g' b) := by
  classical
  by_cases h : S = univ
  · subst S
    exact ⟨⟨g,injOn_univ.mp hg⟩,fun _ _ => rfl,fun a b => ok b trivial a⟩
  obtain ⟨b,hb⟩ := not_forall.mp (mt eq_univ_of_forall h)
  obtain ⟨a,ha,hu⟩ := leaves b hb
  obtain ⟨y,hy,hnew⟩ : ∃ y, G (f a) y ∧ y ∉ g '' S := by
    by_contra! bad
    have le : {y | G (f a) y} ⊆ g '' S := fun y hy => bad y hy
    have hlt := ncard_lt_ncard (show S ⊂ univ from ssubset_univ_iff.mpr h)
    rw [ncard_univ] at hlt
    exact hlt.not_ge ((hd _).trans ((ncard_mono le).trans (ncard_image_le (toFinite S))))
  let k := Function.update g b y
  have old (i) (hi : i ∈ S) : k i = g i :=
    Function.update_of_ne (fun e : i = b => hb (e ▸ hi)) _ _
  have kb : k b = y := Function.update_self _ _ _
  have hk : InjOn k (insert b S) := by
    rintro i (rfl|hi) j (rfl|hj) eq
    · rfl
    · exact (hnew ⟨j,hj,(old _ hj).symm.trans (eq.symm.trans kb)⟩).elim
    · exact (hnew ⟨i,hi,(old _ hi).symm.trans (eq.trans kb)⟩).elim
    · exact hg hi hj ((old _ hi).symm.trans (eq.trans (old _ hj)))
  have step : ∀ i ∈ insert b S, ∀ u, E u i → G (f u) (k i) := by
    rintro i (rfl|hi) u eu
    · rw [kb,hu u eu]
      exact hy
    · rw [old _ hi]
      exact ok _ hi _ eu
  have lt : (insert b S : Set B)ᶜ.ncard < Sᶜ.ncard :=
    ncard_lt_ncard ⟨compl_subset_compl.mpr (subset_insert _ _),
      fun he => he hb (mem_insert _ _)⟩
  obtain ⟨g',same,good⟩ := restore G E f hd (insert b S) k hk step
    (fun i hi => leaves i fun e => hi (Or.inr e))
  exact ⟨g',fun i hi => (same i (Or.inr hi)).trans (old _ hi),good⟩
termination_by Sᶜ.ncard
decreasing_by exact lt

end Shore
