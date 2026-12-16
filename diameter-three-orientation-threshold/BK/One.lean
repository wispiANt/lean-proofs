module

public import BK.Density

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n t : ℕ} {G : Graph n} {a b x y : V n} {H : Finset (V n)}

/-- Pay for a bad pair by deleting its endpoints. Any third vertex now has too few
missing neighbors to belong to a bad pair, even after restoring the two endpoints. -/
lemma uniqueBad (hn : RangeOK n t) (sz : H.card + 1 = n)
    (budget : 8*cost G H ≤ 17*n)
    (md : ∀ c ∈ H, n ≤ 5*((nb G H c).card+1))
    (ha : a ∈ H) (hb : b ∈ H) (bad : ¬ Good G H a b)
    (hx : x ∈ H) (xa : x ≠ a) (xb : x ≠ b) (hy : y ∈ H) :
    Good G H x y := by
  by_cases e : x = y
  · exact .inl e
  right
  have ab : a ≠ b := fun k => bad (.inl k)
  have f : 16*(common G H a b).card < n := Nat.lt_of_not_ge fun k => bad (.inr k)
  have c := comBound (G := G) ha hb ab
  have d := comBound (G := G) hx hy e
  have := md y hy
  have := deg (G := G) hy
  have := hn.large
  have l := del G ha
  have m := del G (mem_erase.mpr ⟨ab.symm,hb⟩ : b ∈ H.erase a)
  have := one G (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,hx⟩⟩ : x ∈ (H.erase a).erase b)
  have := loss G H a b
  have := loss G H a x
  have := loss G (H.erase a) b x
  omega

lemma cap2 (a b : V n) : ({a,b} : Finset _).card ≤ 2 := by
  simpa using cap a ({b} : Finset _)

lemma cap3 (a b c : V n) : ({a,b,c} : Finset _).card ≤ 3 :=
  (cap _ _).trans (Nat.add_le_add_right (cap2 b c) _)

lemma cap4 (a b c d : V n) : ({a,b,c,d} : Finset _).card ≤ 4 :=
  (cap _ _).trans (Nat.add_le_add_right (cap3 b c d) _)

def Holds (G : Graph n) (R D : Reln n) := ∀ a b, G.adj a b → R a b → D a b

/-- For degree two at the deleted vertex, force a triangle or a four-cycle. -/
lemma cyclePair (ha : a ∈ H) (hb : b ∈ H) (ne : a ≠ b)
    (budget : cost G H + 6 ≤ 2*H.card) :
    ∃ (R : Reln n) (B : Finset (V n)), Anti R ∧ B.card ≤ 4 ∧ B ⊆ H ∧
      (∀ i j, R i j → i ∈ B ∧ j ∈ B) ∧
      ∀ D, Holds G R D → Two D a b ∧ Two D b a := by
  have := comBound (G := G) ha hb ne
  by_cases ab : G.adj a b
  · have e : miss G (H.erase a) b = miss G H b := by
      ext; simp; grind [Graph.sym]
    have l := del G ha
    have m := one G (mem_erase.mpr ⟨ne.symm,hb⟩ : b ∈ H.erase a)
    rw [e] at m
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (common G H a b).card by omega)
    simp [common] at hc
    have := adjNe hc.1.2
    have := adjNe hc.2.2
    let R : Reln n := fun i j => (i=a ∧ j=b) ∨ (i=b ∧ j=c) ∨ (i=c ∧ j=a)
    refine ⟨R,{a,b,c},by unfold Anti R; grind,(cap3 a b c).trans (by decide),by simp [insert_subset_iff,ha,hb,hc.1.1],?_,?_⟩
    · simp [R]; grind
    · intro D h
      exact ⟨.inr (.inl (h _ _ ab (by simp [R]))),
        .inr (.inr ⟨c,h _ _ hc.2.2 (by simp [R]),h _ _ (G.sym hc.1.2) (by simp [R])⟩)⟩
  · have := two G ha hb ne.symm
    have low : 2 ≤ (common G H a b).card := by simp [ab] at *; omega
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (common G H a b).card by omega)
    obtain ⟨d,hd,dc⟩ := pick (A := common G H a b) (B := {c}) (by simp; omega)
    simp [common] at hc hd
    simp at dc
    have := adjNe hc.1.2
    have := adjNe hc.2.2
    have := adjNe hd.1.2
    have := adjNe hd.2.2
    let R : Reln n := fun i j =>
      (i=a ∧ j=c) ∨ (i=c ∧ j=b) ∨ (i=b ∧ j=d) ∨ (i=d ∧ j=a)
    refine ⟨R,{a,b,c,d},by unfold Anti R; grind,cap4 ..,by simp [insert_subset_iff,ha,hb,hc.1.1,hd.1.1],?_,?_⟩
    · simp [R]; grind
    · intro D h
      exact ⟨.inr (.inr ⟨c,h _ _ hc.1.2 (by simp [R]),h _ _ (G.sym hc.2.2) (by simp [R])⟩),
        .inr (.inr ⟨d,h _ _ hd.2.2 (by simp [R]),h _ _ (G.sym hd.1.2) (by simp [R])⟩)⟩

/-- Add all arcs incident with the deleted vertex, directing only i into x. -/
lemma restore (hn : RangeOK n t) (he : ∀ z, z ∈ H ↔ z ≠ x)
    (G : Graph n) {R : Reln n} (hr : Anti R) (B : Finset (V n)) (small : B.card ≤ 4)
    (supp : ∀ i j, R i j → i ∈ B ∧ j ∈ B) (i : V n) :
    ∃ D, Orients G D ∧ (∀ a ∈ H, ∀ b ∈ H, G.adj a b → R a b → D a b) ∧
      (∀ a ∈ H, ∀ b ∈ H, Good G H a b → Two D a b) ∧
      (G.adj x i → D i x) ∧ (∀ o, G.adj x o → o ≠ i → D x o) := by
  let L : Reln n := fun a b => (a ∈ H ∧ b ∈ H ∧ R a b) ∨
    (a=i ∧ b=x ∧ i ≠ x) ∨ (a=x ∧ b ≠ x ∧ b ≠ i)
  have la : Anti L := by unfold Anti L; unfold Anti at hr; grind
  obtain ⟨D,o,r,g⟩ := core hn G H la B small (by unfold L; grind)
  refine ⟨D,o,fun a ha b hb e k => r a b e (.inl ⟨ha,hb,k⟩),g,?_,?_⟩
  · exact fun e => r i x (G.sym e) (.inr (.inl ⟨rfl,rfl,(adjNe e).symm⟩))
  · exact fun o e ne => r x o e (.inr (.inr ⟨rfl,(adjNe e).symm,ne⟩))

/-- Only x has degree below n/5. A single incoming neighbor suffices when it
avoids both exceptional endpoints. Two outgoing neighbors give a choice of routes. -/
lemma oneLow (hn : RangeOK n t) (he : ∀ z, z ∈ H ↔ z ≠ x)
    (sz : H.card + 1 = n) (lo : 2 ≤ (nb G H x).card)
    (small : 16*(nb G H x).card < n)
    (budget : cost G H + 10 ≤ 2*H.card + 2*(nb G H x).card)
    (md : ∀ c ∈ H, n ≤ 5*((nb G H c).card+1)) : Wins G := by
  have big := hn.large
  have ex : ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧
      ∀ u ∈ H, u ≠ a → u ≠ b → ∀ v ∈ H, Good G H u v := by
    by_cases k : ∀ a ∈ H, ∀ b ∈ H, Good G H a b
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < H.card by omega)
      obtain ⟨b,hb,ba⟩ := pick (A := H) (B := {a}) (by simp; omega)
      exact ⟨a,ha,b,hb,by simpa [eq_comm] using ba,fun u hu _ _ => k u hu⟩
    push Not at k
    obtain ⟨a,ha,b,hb,bad⟩ := k
    exact ⟨a,ha,b,hb,fun e => bad (.inl e),fun u hu ua ub v hv =>
      uniqueBad hn sz (by omega) md ha hb bad hu ua ub hv⟩
  obtain ⟨a,ha,b,hb,ne,all⟩ := ex
  have classify (u v : V n) (hu : u ∈ H) (hv : v ∈ H) :
      Good G H u v ∨ (u=a ∧ v=b) ∨ (u=b ∧ v=a) := by
    by_cases k : Good G H u v
    · exact .inl k
    have k' : ¬ Good G H v u := fun h => k (goodSym h)
    have := fun ua ub => all u hu ua ub v hv
    have := fun va vb => all v hv va vb u hu
    have e : u ≠ v := fun h => k (.inl h)
    grind
  by_cases low : (nb G H x).card = 2
  · obtain ⟨R,B,hr,sm,sub,sup,c⟩ := cyclePair (G := G) ha hb ne (by omega)
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nb G H x).card by omega)
    obtain ⟨o,ho,oi⟩ := pick (A := nb G H x) (B := {i}) (by simp [low])
    simp at hi ho oi
    obtain ⟨D,ori,r,g,ins,outs⟩ := restore hn he G hr B sm sup i
    obtain ⟨ab,ba⟩ := c D (fun u v e f => r u (sub (sup u v f).1) v (sub (sup u v f).2) e f)
    have diam : ∀ u ∈ H, ∀ v ∈ H, Two D u v := by
      intro u hu v hv
      rcases classify u v hu hv with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact g u hu v hv h
      · exact ab
      · exact ba
    refine ⟨D,ori,?_⟩
    intro u v
    by_cases h : u = x
    · subst u
      by_cases k : v = x
      · exact .inl (.inl k.symm)
      exact .inr ⟨o,outs o ho.2 oi,diam o ho.1 v ((he v).mpr k)⟩
    by_cases k : v = x
    · subst v; exact appendTwo (diam u ((he u).mpr h) i hi.1) (ins hi.2)
    exact .inl (diam u ((he u).mpr h) v ((he v).mpr k))
  obtain ⟨i,hi,ii⟩ := pick (A := nb G H x) (B := {a,b}) (by have := cap2 a b; omega)
  obtain ⟨o,ho,oi⟩ := pick (A := nb G H x) (B := {i}) (by simp; omega)
  obtain ⟨p,hp,pi⟩ := pick (A := nb G H x) (B := {i,o}) (by have := cap2 i o; omega)
  obtain ⟨c,hc,ca⟩ := pick (A := nb G H a) (B := {a,b}) (by
    have := cap2 a b; have := md a ha; omega)
  obtain ⟨d,hd,db⟩ := pick (A := nb G H b) (B := {a,b,c}) (by
    have := cap3 a b c; have := md b hb; omega)
  simp at hi ii ho oi hp pi hc ca hd db
  let R : Reln n := fun u v => (u=a ∧ v=c) ∨ (u=b ∧ v=d)
  obtain ⟨D,ori,r,g,ins,outs⟩ := restore hn he G (R := R)
    (by unfold Anti R; grind) {a,b,c,d} (cap4 ..) (by simp [R]; grind) i
  refine ⟨D,ori,?_⟩
  intro u v
  by_cases h : u = x
  · subst u
    by_cases k : v = x
    · exact .inl (.inl k.symm)
    have hv := (he v).mpr k
    by_cases l : Good G H o v
    · exact .inr ⟨o,outs o ho.2 oi,g o ho.1 v hv l⟩
    have := classify o v ho.1 hv
    have := classify p v hp.1 hv
    exact .inr ⟨p,outs p hp.2 pi.1,g p hp.1 v hv (by grind)⟩
  have hu := (he u).mpr h
  by_cases k : v = x
  · subst v
    exact appendTwo (g u hu i hi.1 (goodSym (all i hi.1 ii.1 ii.2 u hu))) (ins hi.2)
  have hv := (he v).mpr k
  rcases classify u v hu hv with l|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (g u hu v hv l)
  · exact .inr ⟨c,r _ hu _ hc.1 hc.2 (by simp [R]),g _ hc.1 _ hv (all _ hc.1 ca.1 ca.2 _ hv)⟩
  · exact .inr ⟨d,r _ hu _ hd.1 hd.2 (by simp [R]),g _ hd.1 _ hv (all _ hd.1 db.1 db.2.1 _ hv)⟩
