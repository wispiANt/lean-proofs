module

public import BK.One

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n t : ℕ} {G : Graph n} {a b c d x y : V n} {H A B : Finset (V n)}

lemma link (ha : A ⊆ H) (hb : B ⊆ H) (h : cost G H < 2*(A.card*B.card)) :
    ∃ i ∈ A, ∃ j ∈ B, i = j ∨ G.adj i j := by
  by_contra! no
  exact Nat.not_le.mpr h (crossCost ha hb (disjoint_left.mpr
    fun i hi hj => (no i hi i hj).1 rfl) fun i hi j hj => (no i hi j hj).2)

lemma productBound {a b c : ℕ} (i : 1 ≤ a) (j : 1 ≤ b) (h : c+4 ≤ 2*(a+b)) :
    c < 2*(a*b) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le i
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le j
  have e : (1+u)*(1+v) = 1+u+v+u*v := by ring
  omega

/-- A link permits equality. When xy is absent, after choosing the first link
delete its two ends from their respective sides. The budget still forces a link,
since (k-1)(l-1) exceeds k+l-4. The two links need only be distinct on each side. -/
lemma links (ha : A ⊆ H) (hb : B ⊆ H) (ka : 2 ≤ A.card) (kb : 2 ≤ B.card)
    (h : cost G H + (if G.adj x y then 6 else 8) ≤ 2*(A.card+B.card)) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, c ≠ a ∧ d ≠ b ∧
      (G.adj x y ∨ a=b ∨ G.adj a b) ∧ (c=d ∨ G.adj c d) := by
  obtain ⟨c,hc,d,hd,k⟩ := link (G := G) ha hb (by
    have : 6 ≤ (if G.adj x y then 6 else 8 : ℕ) := by split <;> omega
    have i : 1 ≤ A.card := by omega
    have j : 1 ≤ B.card := by omega
    exact productBound i j (by omega))
  by_cases xy : G.adj x y
  · obtain ⟨a,aa,ac⟩ := pick (A := A) (B := {c}) (by simp; omega)
    obtain ⟨b,bb,bd⟩ := pick (A := B) (B := {d}) (by simp; omega)
    exact ⟨a,aa,b,bb,c,hc,d,hd,by simpa [eq_comm] using ac,by simpa [eq_comm] using bd,.inl xy,k⟩
  rw [if_neg xy] at h
  obtain ⟨a,aa,b,bb,l⟩ := link (G := G) ((erase_subset c A).trans ha)
    ((erase_subset d B).trans hb) (by
      rw [card_erase_of_mem hc,card_erase_of_mem hd]
      have a' : 1 ≤ A.card - 1 := by omega
      have b' : 1 ≤ B.card - 1 := by omega
      have e : A.card = (A.card - 1) + 1 := by omega
      have f : B.card = (B.card - 1) + 1 := by omega
      exact productBound a' b' (by omega))
  simp at aa bb
  exact ⟨a,aa.2,b,bb.2,c,hc,d,hd,Ne.symm aa.1,Ne.symm bb.1,.inr l,k⟩

lemma joinPath {D : Reln n} (i : D x a) (j : D b y) (k : a=b ∨ D a b) :
    Three D x y := by
  rcases k with rfl|k
  · exact .inr ⟨_,i,.inr (.inl j)⟩
  exact .inr ⟨_,i,.inr (.inr ⟨_,k,j⟩)⟩

lemma routed {D : Reln n} (he : ∀ z, z ∈ H ↔ z ≠ x ∧ z ≠ y)
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
    (i : D x a) (j : D b y) (k : D c x) (l : D y d)
    (p : Three D x y) (q : Three D y x)
    (g : ∀ u ∈ H, ∀ v ∈ H, Two D u v) : ∀ u v, Three D u v := by
  intro u v
  by_cases uv : u=v
  · exact .inl (.inl uv)
  by_cases ux : u=x
  · subst u
    by_cases vy : v=y
    · exact vy.symm ▸ p
    exact .inr ⟨a,i,g a ha v ((he v).mpr ⟨Ne.symm uv,vy⟩)⟩
  by_cases uy : u=y
  · subst u
    by_cases vx : v=x
    · exact vx.symm ▸ q
    exact .inr ⟨d,l,g d hd v ((he v).mpr ⟨vx,Ne.symm uv⟩)⟩
  have hu := (he u).mpr ⟨ux,uy⟩
  by_cases vx : v=x
  · subst v; exact appendTwo (g u hu c hc) k
  by_cases vy : v=y
  · subst v; exact appendTwo (g u hu b hb) j
  exact .inl (g u hu v ((he v).mpr ⟨vx,vy⟩))

lemma pairLow (hn : RangeOK n t) (he : ∀ z, z ∈ H ↔ z ≠ x ∧ z ≠ y)
    (ne : x ≠ y) (sz : H.card+2=n)
    (ka : 2 ≤ (nb G H x).card) (kb : 2 ≤ (nb G H y).card)
    (small : 5*cost G H ≤ 4*n)
    (budget : cost G H + (if G.adj x y then 6 else 8) ≤
      2*((nb G H x).card+(nb G H y).card)) : Wins G := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ca,db,p,q⟩ := links (A := nb G H x) (B := nb G H y) (filter_subset _ _) (filter_subset _ _)
    ka kb budget
  simp only [mem_nb] at ha hb hc hd
  let R : Reln n := fun u v =>
    (u=x ∧ v=a) ∨ (u=b ∧ v=y) ∨ (u=c ∧ v=x) ∨ (u=y ∧ v=d) ∨
    (u=x ∧ v=y) ∨ (u=a ∧ v=b ∧ a ≠ b) ∨ (u=d ∧ v=c ∧ d ≠ c)
  have aa := (he a).mp ha.1
  have bb := (he b).mp hb.1
  have cc := (he c).mp hc.1
  have dd := (he d).mp hd.1
  have hr : Anti R := by unfold Anti R; grind
  obtain ⟨D,o,r,g⟩ := core hn G H hr {a,b,c,d} (cap4 ..) (by simp [R]; grind)
  have i := r _ _ ha.2 (by simp [R])
  have j := r _ _ (G.sym hb.2) (by simp [R])
  have k := r _ _ (G.sym hc.2) (by simp [R])
  have l := r _ _ hd.2 (by simp [R])
  refine ⟨D,o,routed he ha.1 hb.1 hc.1 hd.1 i j k l ?_ ?_ ?_⟩
  · rcases p with p|p|p
    · exact .inl (.inr (.inl (r _ _ p (by simp [R]))))
    · exact joinPath i j (.inl p)
    · exact joinPath i j (.inr (r _ _ p (by simp [R,adjNe p])))
  · apply joinPath l k
    rcases q with q|q
    · exact .inl q.symm
    exact .inr (r _ _ (G.sym q) (by simp [R,(adjNe q).symm]))
  · intro u hu v hv
    apply g u hu v hv
    by_cases e : u = v
    · exact .inl e
    right
    have := comBound (G := G) hu hv e
    have := two G hu hv (Ne.symm e)
    have := hn.large
    omega
