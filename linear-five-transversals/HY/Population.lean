module
public import HY.Checked
public import HY.ExchangeMarked
public import HY.Connected

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical

variable {α : Type*} [DecidableEq α] {V T e A : Finset α} {E : Finset (Finset α)} {x : α}

structure State (V : Finset α) (E : Finset (Finset α)) (T : Finset α) : Prop where
  five : Five V E
  lin : Linear E
  bd : Bounded V E 3
  supp : support E = V
  opt : Minimum V E T

def priv (E : Finset (Finset α)) (T : Finset α) (x : α) :=
  (star E x).filter (fun f => mult T f = 1)

def lamps (E : Finset (Finset α)) (T : Finset α) :=
  T.filter fun x => ∃ A, Light E T x A

def red (E : Finset (Finset α)) (T e : Finset α) := (e ∩ lamps E T).card

theorem mem_lamps : x ∈ lamps E T ↔ ∃ A, Light E T x A := by
  rw [lamps,mem_filter]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,a⟩ := h; exact a.1,h⟩⟩

theorem lamps_sub : lamps E T ⊆ T := filter_subset _ _

theorem private_iff (hx : x ∈ T) (xe : x ∈ e) :
    mult T e = 1 ↔ ∀ v ∈ T, v ∈ e → v = x := by
  have m : x ∈ e ∩ T := mem_inter.mpr ⟨xe,hx⟩
  constructor
  · intro h v hv ve
    exact card_le_one_iff.mp (le_of_eq h) (mem_inter.mpr ⟨ve,hv⟩) m
  · intro h
    refine card_eq_one.mpr ⟨x,?_⟩
    ext v
    rw [mem_singleton]
    exact ⟨fun hv => h v (mem_inter.mp hv).2 (mem_inter.mp hv).1,fun eq => eq.symm ▸ m⟩

theorem light_iff (t : Minimum V E T) (hx : x ∈ T) :
    Light E T x A ↔ priv E T x = {A} := by
  constructor
  · intro a
    ext e
    simp only [priv,star,mem_filter,mem_singleton]
    constructor
    · rintro ⟨⟨he,xe⟩,p⟩
      by_contra ne
      obtain ⟨v,hv,ve⟩ := a.2.2.2.2 e (mem_erase.mpr ⟨ne,he⟩)
      exact (mem_erase.mp hv).1 ((private_iff hx xe).mp p v (mem_erase.mp hv).2 ve)
    · rintro rfl
      exact ⟨⟨a.2.1,a.2.2.1⟩,(private_iff hx a.2.2.1).mpr a.2.2.2.1⟩
  · intro p
    have m : A ∈ priv E T x := p.symm ▸ mem_singleton_self _
    obtain ⟨ha,xa⟩ := mem_filter.mp (mem_filter.mp m).1
    refine ⟨hx,ha,xa,(private_iff hx xa).mp (mem_filter.mp m).2,?_⟩
    intro e he
    obtain ⟨ne,he⟩ := mem_erase.mp he
    by_contra! no
    have unique : ∀ v ∈ T, v ∈ e → v = x := fun v hv ve => by
      by_contra n
      exact no v (mem_erase.mpr ⟨n,hv⟩) ve
    obtain ⟨v,hv,ve⟩ := t.2.1 e he
    have xe := unique v hv ve ▸ ve
    have em : e ∈ priv E T x :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨he,xe⟩,(private_iff hx xe).mpr unique⟩
    exact ne (mem_singleton.mp (p ▸ em))

theorem State.spec (S : State V E T) (hx : x ∈ V) :
    profile E T x ∈ profiles ∧ degree (profile E T x) = (star E x).card ∧
    ∀ j ∈ labels, freq (profile E T x) j = ((star E x).filter fun f => mult T f = j).card :=
  profile_spec S.five S.opt S.bd hx

theorem State.lit (S : State V E T) (hx : x ∈ T) :
    light (profile E T x) = 1 ↔ x ∈ lamps E T := by
  rw [light, (S.spec (S.opt.1 hx)).2.2 1 (by decide),mem_lamps]
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not,card_eq_one,light_iff S.opt hx,priv]

theorem State.adm (S : State V E T) (hx : x ∈ V) :
    admissible (if x ∈ T then 1 else 0) (profile E T x) := by
  obtain ⟨_,d,a⟩ := S.spec hx
  refine ⟨?_,?_⟩
  · rw [d]
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp (show x ∈ support E by rwa [S.supp])
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,xe⟩⟩
  by_cases xt : x ∈ T
  · simp only [xt,↓reduceIte]
    obtain ⟨e,he,xe,p⟩ := private_exists S.opt xt
    rw [a 1 (by decide)]
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_filter.mpr ⟨he,xe⟩,(private_iff xt xe).mpr p⟩⟩
  · simp only [xt,↓reduceIte,zero_ne_one,a 5 (by decide)]
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he => ?_)
    obtain ⟨he,p⟩ := mem_filter.mp he
    obtain ⟨he,xe⟩ := mem_filter.mp he
    have eq : e ∩ T = e := eq_of_subset_of_card_le inter_subset_left
      ((S.five e he).2.trans p.symm).le
    exact xt (mem_inter.mp (show x ∈ e ∩ T by rwa [eq])).2

theorem red_le : red E T e ≤ mult T e :=
  card_le_card (inter_subset_inter (Subset.refl _) lamps_sub)

theorem owner_eq (t : Minimum V E T) (he : e ∈ E) :
    owner (mult T e) (red E T e) = lightBit E T e := by
  have iff : (mult T e = 1 ∧ red E T e = 1) ↔ ∃ x, Light E T x e := by
    constructor
    · rintro ⟨p,r⟩
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ lamps E T).card from show 0 < red E T e by omega)
      obtain ⟨xe,xl⟩ := mem_inter.mp hx
      obtain ⟨A,a⟩ := mem_lamps.mp xl
      have m : e ∈ priv E T x := mem_filter.mpr ⟨mem_filter.mpr ⟨he,xe⟩,p⟩
      rw [(light_iff t a.1).mp a,mem_singleton] at m
      exact ⟨x,m.symm ▸ a⟩
    · rintro ⟨x,a⟩
      have p := (private_iff a.1 a.2.2.1).mpr a.2.2.2.1
      exact ⟨p,le_antisymm (red_le.trans p.le)
        (card_pos.mpr ⟨x,mem_inter.mpr ⟨a.2.2.1,mem_lamps.mpr ⟨e,a⟩⟩⟩)⟩
  simp only [owner,lightBit,iff]

end HenningYeo.Prices
