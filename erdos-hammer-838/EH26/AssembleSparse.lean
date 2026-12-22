module

public import EH26.AssembleUniform

/-! Strict, exact product bounds need no more than k types. The
argument compresses at a finite truncation chosen inside both strict
margins, then transfers the smaller program back to the exact tests. -/

@[expose] public section
namespace EH26.Cofinal
open EH25.Opt Erdos838.Core EH26.Geo.Words.Game EH26.Compress

def Pays (M : Menu) (z s : Rat) :=
  ∃ p, M.Domain p ∧ (M.exactS p).Lower s ∧ (M.exactN p).Upper (z*s^2)

def Price (a : Family) := Pays a.menu

/-- A program substitution may depend on the truncation used to
choose it. Once chosen it gives both exact inequalities. -/
theorem Price.replace {k : Nat} {a : Family} (m : a ∈ Family.all k) {z s : Rat}
    (w : Price a z s) {I : Type} (M : I → Menu) (P : I → Prop)
    (step : ∀ p, a.menu.Domain p → ∀ n, 0 < n → s < (a.menu.d.sample (atom n) p).S →
      ∃ b, P b ∧ (M b).Regular (cap k) ∧ ∃ q, (M b).Domain q ∧
        ((M b).d.sample (atom n) q).S = (a.menu.d.sample (atom n) p).S ∧
        ((M b).d.sample (atom n) q).N ≤ (a.menu.d.sample (atom n) p).N) :
    ∃ b, P b ∧ Pays (M b) z s := by
  obtain ⟨p,d,l,h⟩ := w
  obtain ⟨first,last⟩ := Menu.exact_match (a.regular m) d
  obtain ⟨u,su,i,lo⟩ := (first.lower_iff _).mp l
  obtain ⟨v,vz,j,hi⟩ := (last.upper_iff _).mp h
  let η := min ((u-s)/2) ((z*s^2-v)/2)
  have pr : 0 < η ∧ s < u-η ∧ v+η < z*s^2 := by
    have := Tail.half (u-s)
    have := Tail.half (z*s^2-v)
    unfold η
    rw [show min ((u-s)/2) ((z*s^2-v)/2) =
      (if (u-s)/2 ≤ (z*s^2-v)/2 then (u-s)/2 else (z*s^2-v)/2) from rfl]
    split <;> grind
  let n := terms (cap k) η + i+j
  have big : terms (cap k) η ≤ n := by unfold n; omega
  have pn := Nat.lt_of_lt_of_le (terms_pos _ _) big
  have b1 := lo n (by unfold n; omega)
  have b2 := hi n (by unfold n; omega)
  obtain ⟨b,bp,good,q,dom,es,en⟩ := step p d n pn (by grind)
  obtain ⟨f,g⟩ := Menu.exact_match good dom
  refine ⟨b,bp,q,dom,(f.lower_iff _).mpr ⟨u-η,pr.2.1,n,?_⟩,(g.upper_iff _).mpr ⟨v+η,pr.2.2,n,?_⟩⟩
  · intro t ht
    have e := (uniform pr.1 good dom big ht).1
    grind
  · intro t ht
    have e := (uniform pr.1 good dom big ht).2
    grind

theorem Price.sparse {k : Nat} (hk : 8 ≤ k) {a : Family} (m : a ∈ Family.all k)
    {z s : Rat} (sp : 0 < s) (w : Price a z s) :
    ∃ b ∈ Family.all k, b.types.Sublist a.types ∧ b.types.length ≤ k ∧ Price b z s := by
  let P := fun b : Family => b ∈ Family.all k ∧ b.types.Sublist a.types ∧ b.types.length ≤ k
  suffices ∃ b, P b ∧ Price b z s by
    obtain ⟨b,⟨bm,sub,len⟩,q⟩ := this
    exact ⟨b,bm,sub,len,q⟩
  apply w.replace m Family.menu P
  intro p d n pn lower
  have hv := anchors n pn 0 0 (by simp)
  obtain ⟨b,hb,sub,q,dq,es,en⟩ := compress m (by omega) d hv.zero hv.one
    (show 0 < (a.menu.d.sample (atom n) p).S by grind)
  have ok := Pack.all_iff.mp hb
  obtain ⟨dom,same⟩ := expand ok dq
  rw [same] at es en
  exact ⟨b.family,⟨ok.1,sub,ok.2.1⟩,b.family.regular ok.1,q,dom,es,en⟩

-- The private sublist lemma of SpeedCatalog, applied to unweighted types.
theorem common_sublist {α : Type} {xs ys zs : List α} (h : ys.Nodup)
    (sx : xs.Sublist ys) (sz : zs.Sublist ys) (m : ∀ x ∈ xs, x ∈ zs) :
    xs.Sublist zs := by
  induction sz generalizing xs with
  | slnil => exact sx
  | @cons zs ys y t ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp h
    rcases List.sublist_cons_iff.mp sx with s|⟨l,rfl,_⟩
    · exact ih hn s m
    · exact False.elim (hy (t.subset (m _ (List.mem_cons_self ..))))
  | @cons_cons zs ys y t ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp h
    have g : ∀ x ∈ xs, x ∈ ys → x ∈ zs := by
      intro x hx e
      rcases List.mem_cons.mp (m x hx) with rfl|h
      · contradiction
      · exact h
    rcases List.sublist_cons_iff.mp sx with s|⟨l,rfl,s⟩
    · exact (ih hn s (fun x hx => g x hx (s.subset hx))).cons y
    · exact (ih hn s (fun x hx => g x (List.mem_cons_of_mem _ hx) (s.subset hx))).cons_cons y

theorem screened {P : Family → Prop} {k : Nat} {z s : Rat}
    (hk : 8 ≤ k) (sp : 0 < s)
    (passes : ∀ a ∈ Speed.families Speed.screened k, Marked a → Price a z s → P a)
    {a : Family} (m : a ∈ Family.all k) (w : Marked a) (price : Price a z s) :
    ∃ b ∈ Family.all k, P b ∧ Price b z s := by
  obtain ⟨b,bm,sub,len,g⟩ := price.sparse hk m sp
  have win := hereditary k hk a m w b bm sub
  obtain ⟨eq,l,ne⟩ := (Family.all_iff _ _).mp bm
  refine ⟨b,bm,passes b (Speed.families_iff.mpr ⟨eq,?_,ne,len⟩) win g,g⟩
  exact common_sublist (Code.codes_nodup _ _) l (Speed.screened_sound k)
    (Speed.screened_covers localSigns k hk b bm win)

end EH26.Cofinal
