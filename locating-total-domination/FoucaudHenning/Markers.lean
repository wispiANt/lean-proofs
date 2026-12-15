module

public import FoucaudHenning.Refine

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace FoucaudHenning
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Degree at least two inside S, expressed without edge finsets. -/
def heavy (S : Finset V) := S.filter fun v =>
  ∃ x ∈ S, ∃ y ∈ S, G.Adj v x ∧ G.Adj v y ∧ x ≠ y

def Marked (S : Finset V) :=
  ∀ a ∈ S, a ∉ P G S → ∃ b ∈ P G S, tr G S b = {a}

omit [Fintype V] in
theorem only_neighbor {S : Finset V} {v a : V} (e : tr G S v = {a})
    {w : V} (h : w ∈ S) (g : G.Adj v w) : w = a :=
  mem_singleton.mp (e ▸ (mem_tr G).mpr ⟨h,g⟩)

omit [Fintype V] in
theorem sees {S : Finset V} {v a : V} (e : tr G S v = {a}) : G.Adj v a :=
  ((mem_tr G).mp (e.symm ▸ mem_singleton_self a)).2

theorem witness {S : Finset V} (td : TD G S)
    (mn : ∀ T, TD G T → S.card ≤ T.card) {a : V} (ha : a ∈ S) (na : a ∉ P G S) :
    ∃ b ∈ S, tr G S b = {a} := by
  have fail : ¬ TD G (S.erase a) := fun t =>
    (card_erase_lt_of_mem ha).not_ge (mn _ t)
  unfold TD at fail
  push Not at fail
  obtain ⟨b,hb⟩ := fail
  obtain ⟨c,hc,bc⟩ := td b
  have one : ∀ y ∈ S, G.Adj b y → y = a :=
    fun y hy g => Classical.byContradiction fun ne => hb y (mem_erase.mpr ⟨ne,hy⟩) g
  have e : tr G S b = {a} := by
    ext y
    rw [mem_tr,mem_singleton]
    exact ⟨fun m => one y m.1 m.2,fun h => (h.trans (one c hc bc).symm).symm ▸ ⟨hc,bc⟩⟩
  refine ⟨b,?_,e⟩
  by_contra h
  exact na (mem_filter.mpr ⟨ha,(mem_patterns G).mpr ⟨b,h,e⟩⟩)

/-- The deleted endpoint a is not heavy. Every old heavy vertex keeps
both witnesses, and the incoming vertex x is a new heavy vertex. -/
theorem improve {S : Finset V} (td : TD G S)
    (mx : ∀ T, TD G T → T.card = S.card → (heavy G T).card ≤ (heavy G S).card)
    {a b x : V} (ha : a ∈ S) (hb : b ∈ S) (na : a ∉ P G S) (nb : b ∉ P G S)
    (ab : tr G S a = {b}) (ba : tr G S b = {a})
    (xa : x ≠ a) (ax : ¬ G.Adj a x) (bx : G.Adj b x) : False := by
  have ne := (sees G ba).ne
  have out : x ∉ S := by
    intro h
    have e := only_neighbor G ba h bx
    exact xa e
  let T := insert x (S.erase a)
  have keep (y : V) (hy : y ∈ S) (e : y ≠ a) : y ∈ T :=
    mem_insert_of_mem (mem_erase.mpr ⟨e,hy⟩)
  have xin : x ∈ T := mem_insert_self _ _
  have t : TD G T := by
    intro v
    obtain ⟨w,hw,vw⟩ := td v
    by_cases e : w = a
    · subst w
      by_cases hv : v ∈ S
      · have vb := only_neighbor G ab hv vw.symm
        exact ⟨x,xin,vb.symm ▸ bx⟩
      by_contra! bad
      apply na
      refine mem_filter.mpr ⟨ha,(mem_patterns G).mpr ⟨v,hv,?_⟩⟩
      ext u
      rw [mem_tr,mem_singleton]
      exact ⟨fun m => Classical.byContradiction fun h => bad u (keep u m.1 h) m.2,
        fun h => h.symm ▸ ⟨ha,vw⟩⟩
    exact ⟨w,keep w hw e,vw⟩
  have size : T.card = S.card := by
    rw [show T = insert x (S.erase a) from rfl,card_insert_of_notMem
      (fun h => out (mem_erase.mp h).2),card_erase_add_one ha]
  have new : x ∈ heavy G T := by
    refine mem_filter.mpr ⟨xin,?_⟩
    by_contra bad
    apply nb
    refine mem_filter.mpr ⟨hb,(mem_patterns G).mpr ⟨x,out,?_⟩⟩
    ext y
    rw [mem_tr,mem_singleton]
    refine ⟨fun m => ?_,fun h => h.symm ▸ ⟨hb,bx.symm⟩⟩
    have ya : y ≠ a := fun h => ax (h ▸ m.2.symm)
    exact Classical.byContradiction fun h => bad ⟨y,keep y m.1 ya,b,keep b hb ne,m.2,bx.symm,h⟩
  have old : heavy G S ⊆ heavy G T := by
    intro v hv
    obtain ⟨vs,u,hu,w,hw,vu,vw,uw⟩ := mem_filter.mp hv
    have notone {c : V} (one : tr G S v = {c}) : False :=
      uw ((only_neighbor G one hu vu).trans (only_neighbor G one hw vw).symm)
    have va : v ≠ a := fun h => notone (h.symm ▸ ab)
    have vb : v ≠ b := fun h => notone (h.symm ▸ ba)
    have safe (y : V) (g : G.Adj v y) : y ≠ a :=
      fun h => vb (only_neighbor G ab vs (h ▸ g.symm))
    exact mem_filter.mpr ⟨keep v vs va,u,keep u hu (safe u vu),w,keep w hw (safe w vw),vu,vw,uw⟩
  exact out (mem_filter.mp (eq_of_subset_of_card_le old (mx T t size) ▸ new :
    x ∈ heavy G S)).1

theorem marked_start (sep : Sep G) (noIso : ∀ v, ∃ w, G.Adj v w) :
    ∃ S : Finset V, TD G S ∧ Marked G S := by
  have all : TD G univ := by simpa [TD] using noIso
  obtain ⟨U,hu,minU⟩ := exists_min_image (univ.filter (TD G)) card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,all⟩⟩
  let ok := fun T : Finset V => TD G T ∧ T.card = U.card
  obtain ⟨S,hs,maxS⟩ := exists_max_image (univ.filter ok) (fun T => (heavy G T).card)
    ⟨U,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2,rfl⟩⟩
  obtain ⟨td,c⟩ := (mem_filter.mp hs).2
  have mn : ∀ T, TD G T → S.card ≤ T.card :=
    fun T ht => c.symm ▸ minU T (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have mx : ∀ T, TD G T → T.card = S.card → (heavy G T).card ≤ (heavy G S).card :=
    fun T ht e => maxS T (mem_filter.mpr ⟨mem_univ _,ht,e.trans c⟩)
  refine ⟨S,td,?_⟩
  intro a ha na
  obtain ⟨b,hb,ba⟩ := witness G td mn ha na
  by_cases pb : b ∈ P G S
  · exact ⟨b,pb,ba⟩
  obtain ⟨v,hv,vb⟩ := witness G td mn hb pb
  have eq := only_neighbor G ba hv (sees G vb).symm
  subst v
  obtain ⟨x,xa,xb,d⟩ := sep a b (sees G vb).ne
  exfalso
  by_cases ax : G.Adj a x
  · exact improve G td mx hb ha pb na ba vb xb (fun bx => d (iff_of_true ax bx)) ax
  exact improve G td mx ha hb na pb vb ba xa ax
    (Classical.byContradiction fun bx => d (iff_of_false ax bx))

/-- All private markers already lie in P. Hence the full P-trace identifies
each owner, with no need to choose a specific system of markers. -/
theorem owner_unique {S : Finset V} (m : Marked G S) {a b : V}
    (ha : a ∈ S) (na : a ∉ P G S) (hb : b ∈ S)
    (e : tr G (P G S) a = tr G (P G S) b) : a = b := by
  obtain ⟨z,hz,t⟩ := m a ha na
  exact (only_neighbor G t hb ((adj_eq G e hz).mp (sees G t).symm).symm).symm

end FoucaudHenning
