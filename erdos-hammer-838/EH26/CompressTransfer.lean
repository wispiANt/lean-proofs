module

public import EH26.CompressCatalog

/-!
The only information about a pressure row needed for reindexing is its
code and its probability law. In the reverse direction the existing
off-list zero conditions make extension to the full menu literal.
-/

@[expose] public section
namespace EH26.Compress
open Erdos838.Core EH25.Opt

private theorem omit_zero {I J : List Nat} (f : Nat → Rat) (s : I.Sublist J) (u : J.Nodup)
    (z : ∀ i ∈ J, i ∉ I → f i = 0) : total I f = total J f := by
  induction s with
  | slnil => rfl
  | @cons I J i s ih =>
    obtain ⟨hu,hu'⟩ := List.nodup_cons.mp u
    rw [total,z i (by simp) (fun hi => hu (s.subset hi)),Rat.zero_add]
    exact ih hu' (fun j hj => z j (by simp [hj]))
  | @cons_cons I J i s ih =>
    obtain ⟨hu,hu'⟩ := List.nodup_cons.mp u
    rw [total,total,ih hu' (by
      intro j hj hn
      exact z j (by simp [hj]) (by grind))]

variable {b : Pack} {p : Point} {k : Nat}

/-- Extend a packed point to a point with identical sample at
every truncation. No assumption about markedness is used. -/
theorem expand (hb : b.Valid k) (hp : b.menu.Domain p) :
    b.family.menu.Domain p ∧ ∀ h : Rat → Rat,
      b.sample p h = b.family.menu.d.sample h p := by
  have s := hb.2.2.1
  have hu := (b.family.regular hb.1).entries
  have z : ∀ i, i ∉ b.keep → p.w i = 0 := hp.1.2.2
  have e : ∀ f, weighted b.keep p.w f = weighted b.family.menu.d.entries p.w f := by
    intro f
    apply omit_zero _ s hu
    intro i _ hi
    simp [z i hi]
  constructor
  · refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro i _
      by_cases hi : i ∈ b.keep
      · exact hp.1.1 i hi
      · rw [z i hi]
        exact Rat.le_refl
    · rw [← omit_zero _ s hu (fun i _ => z i)]
      exact hp.1.2.1
    · intro i hi
      exact z i (fun h => hi (s.subset h))
    · intro i _
      by_cases hi : i ∈ b.keep
      · exact hp.2.1 i hi
      · rw [hp.2.2 i hi]
        refine ⟨⟨fun _ _ => Rat.le_refl,?_,fun _ _ => rfl⟩,?_⟩
        · rw [total_const,Rat.mul_zero]
          decide
        · simp [Menu.allowed]
    · intro i hi
      exact hp.2.2 i (fun h => hi (s.subset h))
  · intro h
    have hc : b.menu.d.charge h p = b.family.menu.d.charge h p := funext (fun _ => e _)
    change Sample.mk (b.menu.d.charge h p 0)
      (weighted b.keep p.w (fun i => (b.family.menu.d.chains i).cost (b.menu.d.charge h p))) =
        b.family.menu.d.sample h p
    rw [hc,e]
    rfl

private theorem transport_sum {I J : List Nat} {r : Nat → Nat}
    (e : I.map r = J) {f g : Nat → Rat}
    (h : ∀ i ∈ I, f i = g (r i)) : total I f = total J g := by
  rw [← e,← total_map,← total_map,List.map_map]
  exact congrArg List.sum (List.map_congr_left h)

theorem transport {a : Pack} (hk : b.family.k = a.family.k)
    (r : Nat → Nat) (er : b.keep.map r = a.keep)
    (eg : ∀ i ∈ b.keep, b.family.entry i = a.family.entry (r i))
    (hp : a.menu.Domain p) :
    ∃ q, b.menu.Domain q ∧ ∀ h, b.sample q h = a.sample p h := by
  let q : Point := ⟨fun i => if i ∈ b.keep then p.w (r i) else 0,
                    fun i => if i ∈ b.keep then p.law (r i) else fun _ => 0⟩
  have hi' : ∀ i ∈ b.keep, r i ∈ a.keep := by
    intro i hi
    rw [← er]
    exact List.mem_map_of_mem hi
  have wq : ∀ i ∈ b.keep, q.w i = p.w (r i) := fun i hi => if_pos hi
  have lq : ∀ i ∈ b.keep, q.law i = p.law (r i) := fun i hi => if_pos hi
  have el : b.menu.d.letters = a.menu.d.letters := by
    change List.range (cap b.family.k - 1) = List.range (cap a.family.k - 1)
    rw [hk]
  refine ⟨q,⟨⟨?_,?_,fun i hi => if_neg hi⟩,?_,fun i hi => if_neg hi⟩,?_⟩
  · intro i hi
    rw [wq i hi]
    exact hp.1.1 _ (hi' i hi)
  · change total b.keep q.w ≤ 1
    rw [transport_sum er wq]
    exact hp.1.2.1
  · intro i hi
    have active : b.menu.active i = a.menu.active (r i) := by
      change (fun j => decide (j < (b.family.entry i).last)) =
        (fun j => decide (j < (a.family.entry (r i)).last))
      rw [eg i hi]
    unfold Menu.allowed
    rw [lq i hi,el,active]
    exact hp.2.1 _ (hi' i hi)
  · intro h
    have hc : b.menu.d.charge h q = a.menu.d.charge h p := by
      funext j
      apply transport_sum er
      intro i hi
      have prior : b.menu.d.prior i = a.menu.d.prior (r i) := by
        change (b.family.entry i).prior = (a.family.entry (r i)).prior
        rw [eg i hi]
      simp only [Design.suffixH, Design.finalH, Design.priorH, el,
        wq i hi, lq i hi, prior]
    unfold Pack.sample Design.sample
    rw [hc]
    apply congrArg (Sample.mk _)
    apply transport_sum er
    intro i hi
    change q.w i * (b.family.entry i).chains.cost _ =
      p.w (r i) * (a.family.entry (r i)).chains.cost _
    rw [wq i hi,eg i hi]

/-- All candidates of positive size S admit a witness in the smaller
catalog with unchanged size and no larger numerator. The retained
family is a true sublist of the original one. -/
theorem compress {a : Family} (ha : a ∈ Family.all k) (hk : 2 ≤ k)
    (hp : a.menu.Domain p) {h : Rat → Rat} (hz : h 0 = 0) (ho : h 1 = 0)
    (hs : 0 < (a.menu.d.sample h p).S) :
    ∃ b ∈ Pack.all k, b.family.types.Sublist a.types ∧
      ∃ q, b.menu.Domain q ∧ (b.sample q h).S = (a.menu.d.sample h p).S ∧
        (b.sample q h).N ≤ (a.menu.d.sample h p).N := by
  obtain ⟨js,s,len,q,hq,_,_,same,le⟩ := sparse_menu ha hk hp hz ho
  have ne : js ≠ [] := by
    intro he
    change 0 < a.menu.d.charge h p 0 at hs
    rw [← same, he] at hs
    exact (Rat.lt_irrefl (a:=0)) hs
  obtain ⟨b,hb,hsub,r,er,eg⟩ := crop ha s len ne
  have eq := ((Family.all_iff k _).mp (Pack.all_iff.mp hb).1).1.trans
    ((Family.all_iff k a).mp ha).1.symm
  obtain ⟨v,hv,z⟩ := transport (a:=⟨a,js⟩) (b:=b) eq r er eg hq
  refine ⟨b,hb,hsub,v,hv,?_,?_⟩
  · rw [z]
    exact congrFun same 0
  · rw [z]
    exact le

end EH26.Compress
