module

public import AlonThree.DescentBoard
public import Transversals.Slots

@[expose] public section

/-! # Physical labels for the two-name descent directory -/
namespace AlonThree.Descent
open Slots Nested ShortClauses Finset
open scoped Classical
noncomputable section

variable {S K C X V J I R : Type} [Fintype C] [Fintype K] [Fintype X] [Fintype V]
    [Fintype J] {s L loss D d k cost : ℕ} {G : SimpleGraph V}
    (B : Block V G s L loss) (a : Placement.Layout S C K X (Fin D))
    (child : Frame X (Fin D) V)
    (hc : ∀ ⦃u v⦄, child.exterior.Adj u v → a.color u ≠ a.color v)
    (ht : ∀ u p v, child.contact u p v → a.color u ≠ B.color v)
    (P : Packing a.geo J d) (spl : X → I) (addr : V ↪ I)
    (b : Roster C R Unit) (m : Marking R (Name C (Fin 3) J K) I k cost)

def send (b : Roster C R Unit) : Finset C := univ.filter b.sender

def physicalMask (c : C) (z : Space (K × X) C V D) : Prop :=
  P.directory.mask b m c
    (z.elim (fun q => .inr (a.color q.2,q.1)) (fun q => .inl q.1))
    (z.elim (fun q => spl q.2) (fun q => addr q.2.2))

local notation "M" => physicalMask a P spl addr b m
local notation "Q" => sharedBoard B (send b) a child hc ht M

def labels (pay : d * Fintype.card X ≤ D) (dp : 0 < d) :
    Labels Q P.directory b m (Fintype.card X) where
  token z := z.elim (fun q => .inr (a.color q.2,q.1)) (fun q => .inl q.1)
  piece z := z.elim (fun q => spl q.2) (fun q => addr q.2.2)
  bundle σ c := univ.image fun x => Sum.inl (a.put σ c x)
  size _ _ := card_image_le.trans (by rw [card_univ])
  sender c := by change c ∈ send b ↔ _; simp [send]
  marks _ _ := Iff.rfl
  holder := by
    rintro σ c (⟨j,x⟩|⟨u,i,v⟩) h
    · right
      change a.geo.lift σ (a.color x) c = j at h
      refine mem_image.mpr ⟨(a.perm σ c).symm x,mem_univ _,?_⟩
      have eq := a.preserve σ c ((a.perm σ c).symm x)
      rw [Equiv.apply_symm_apply] at eq
      simp [Placement.Layout.put,← eq,h]
    · change c = u at h
      subst u
      exact .inl ⟨i,v,rfl⟩
  fibers := by
    intro n i
    let wire := P.wire (D := Fin D) a.color spl addr (by simpa using pay) dp
    obtain ⟨E,he,cover⟩ := wire.size n i
    refine ⟨E.map (Equiv.sumComm _ _).toEmbedding, ?_, ?_⟩
    · simpa using he
    · intro z hz hi
      exact mem_map.mpr ⟨z.swap, cover z.swap (by cases z <;> exact hz)
        (by cases z <;> exact hi), by cases z <;> rfl⟩

variable (g : Quota C)

omit [Fintype K] [Fintype X] in
theorem available (σ : S) (F : Finset C) (hf : F.card ≤ g.h)
    (groups : Fintype.card J ≤ 2*g.h) (room : 8*(2*g.h) ≤ k) :
    ∃ w : Record (P.directory.data b g m), w.schedule = σ ∧ Disjoint w.kept F ∧
      P.directory.light b g m w := by
  apply provide_avoiding _ _ _ _ _ _ hf (by omega)
  intro J' hj _
  have size := g.size hj
  have out : (univ \ J').card = 2*g.h := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  apply (P.ticket_bound σ (univ \ J')).trans
  rw [out,Fintype.card_fin]
  omega

theorem named_cap (pay : d * Fintype.card X ≤ D) (dp : 0 < d)
    (T : Tester C (Record (P.directory.data b g m)) Record.active D loss (Fintype.card X))
    {t : ℕ} (bound : child.Cap s t) (hk : D*s ≤ t) :
    (frame B (a.shared child) (fun z => a.color z.2)
      (fun _ _ h => a.proper child hc h)
      (fun _ _ _ h => a.proper_contact child B.color ht h)
      (send b) M T).Cap s ((Fintype.card C - 2*g.h)*t) := by
  let l := labels B a child hc ht P spl addr b m pay dp
  apply shared_cap B (send b) T a child hc ht M bound hk (l.ledger g)
  intro w c _
  refine ⟨w.schedule, ?_⟩
  intro z hz
  obtain ⟨u,_,eq⟩ := mem_image.mp hz
  exact ⟨u,eq.symm⟩

end
end AlonThree.Descent
