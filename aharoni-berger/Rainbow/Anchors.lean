module
public import Rainbow.Permanent

@[expose] public section
namespace Rainbow
open Finset Classical
variable {I X Y : Type} {E : Board I X Y} {R : Finset I} {P : Finset X}
  {A : Set (Picks I X Y)} {T V : Picks I X Y}

def anchored (A : Set (Picks I X Y)) (V : Picks I X Y) := {U | U ∈ A ∧ V ⊆ U}

theorem split_class (ha : Stable E R P A) (ht : T ∈ A) :
    ∃ V ⊆ T, Stable E R P (anchored A V) ∧
      ∀ y ∉ V.image (fun e => e.2.2), ∃ U ∈ anchored A V, Avoid {y} U := by
  let pool := T.powerset.filter fun V => Stable E R P (anchored A V)
  have hz : ∅ ∈ pool := by
    have eq : anchored A ∅ = A := by ext; simp [anchored]
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by rw [eq];exact ha⟩
  obtain ⟨V,hv,opt⟩ := exists_max_image pool Finset.card ⟨_,hz⟩
  obtain ⟨hsub,st⟩ := mem_filter.mp hv
  have sub := mem_powerset.mp hsub
  refine ⟨V,sub,st,?_⟩
  intro y hy
  by_contra bad
  have used : ∀ U ∈ anchored A V, y ∈ U.image (fun a => a.2.2) := by
    intro U hu
    by_contra h
    exact bad ⟨U,hu,fun a hat hey => h (mem_image.mpr ⟨a,hat,mem_singleton.mp hey⟩)⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp (used T ⟨ht,sub⟩)
  have hn : e ∉ V := fun he => hy (mem_image_of_mem _ he)
  have st' : Stable E R P (anchored A (insert e V)) := by
    intro U hu
    obtain ⟨hu',sub'⟩ := hu
    obtain ⟨heu,s⟩ := insert_subset_iff.mp sub'
    obtain ⟨hv',hp,hm⟩ := st U ⟨hu',s⟩
    refine ⟨hv',hp,?_⟩
    intro i hi miss b hb free
    obtain ⟨hx,hs⟩ := hm i hi miss b hb free
    refine ⟨hx,hs.1,insert_subset ?_ hs.2⟩
    obtain ⟨a,hat,eq⟩ := mem_image.mp (used _ hs)
    rcases mem_insert.mp hat with rfl | hf
    · exact False.elim (free (mem_image.mpr ⟨e,heu,eq.symm⟩))
    · have hae := hv'.2.2.2 (mem_filter.mp hf).1 heu eq
      exact mem_insert_of_mem (hae ▸ hf)
  have h := opt _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he sub),st'⟩)
  rw [card_insert_of_notMem hn] at h
  omega

theorem suppress (ha : Stable E R P A) (i : I) :
    Stable E (R.erase i) P {U | U ∈ A ∧ i ∉ U.image Prod.fst} := by
  intro U hu
  obtain ⟨hu',hn⟩ := hu
  obtain ⟨hv,hp,hm⟩ := ha U hu'
  refine ⟨⟨fun e he => ⟨mem_erase.mpr ⟨fun eq => hn (mem_image.mpr ⟨e,he,eq⟩),
    (hv.1 e he).1⟩,(hv.1 e he).2⟩,hv.2⟩,hp,?_⟩
  intro j hj miss b hb free
  obtain ⟨hx,hs⟩ := hm j (mem_erase.mp hj).2 miss b hb free
  refine ⟨hx,hs,?_⟩
  rw [image_insert]
  intro h
  exact hn (image_mono _ (filter_subset _ _) ((mem_insert.mp h).resolve_left
    (Ne.symm (mem_erase.mp hj).1)))

theorem growth {d : ℕ} (ha : Stable E R P A) (ht : T ∈ A) (fixed : ∀ U ∈ A, V ⊆ U)
    (hr : Rows E R (P.card+d)) {i : I} (hi : i ∈ R) (hn : i ∉ T.image Prod.fst) :
    ∃ W ⊆ T, ∃ C : Set (Picks I X Y), T ∈ C ∧ Stable E (R.erase i) P C ∧
      (∀ U ∈ C, W ⊆ U) ∧ V.card + d ≤ W.card := by
  let A' := {U | U ∈ A ∧ i ∉ U.image Prod.fst}
  obtain ⟨W,sub,st,free⟩ := split_class (suppress ha i) (T:=T) ⟨ht,hn⟩
  refine ⟨W,sub,anchored A' W,⟨⟨ht,hn⟩,sub⟩,st,fun _ h => h.2,?_⟩
  let Xv := V.image (fun e => e.2.1)
  let M := P \ Xv
  let Yw := W.image (fun e => e.2.2)
  have s := fixed T ht
  have cv : Xv.card = V.card := card_image_iff.mpr ((ha T ht).1.2.2.1.mono s)
  have sx : Xv ⊆ P := (image_mono _ s).trans (ha T ht).2.1.subset
  have cm := card_sdiff_of_subset sx
  have cov : ∀ b ∈ E i, b.1 ∉ M → b.2 ∈ Yw := by
    intro b hb hbm
    by_contra h
    obtain ⟨U,hu,hy⟩ := free b.2 h
    obtain ⟨hx,hs⟩ := (ha U hu.1.1).2.2 i hi hu.1.2 b hb (by
      intro hm
      obtain ⟨e,he,eq⟩ := mem_image.mp hm
      exact hy e he (mem_singleton.mpr eq))
    apply hbm
    refine mem_sdiff.mpr ⟨hx,?_⟩
    intro hit
    obtain ⟨e,he,eq⟩ := mem_image.mp hit
    rcases mem_insert.mp (fixed _ hs he) with rfl | hf
    · exact hu.1.2 (mem_image_of_mem Prod.fst (fixed U hu.1.1 he))
    · exact (mem_filter.mp hf).2 eq
  obtain ⟨hm,hx,hy⟩ := hr i hi
  have a : ((E i).filter fun b => b.1 ∈ M).card ≤ M.card :=
    card_le_card_of_injOn Prod.fst (fun _ hb => (mem_filter.mp hb).2)
      (hx.mono (fun _ hb => (mem_filter.mp hb).1))
  have b : ((E i).filter fun b => b.1 ∉ M).card ≤ W.card :=
    (card_le_card_of_injOn (t:=Yw) Prod.snd
      (fun b hb => cov b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
      (hy.mono (fun _ hb => (mem_filter.mp hb).1))).trans card_image_le
  have := card_filter_add_card_filter_not (s:=E i) (fun b => b.1 ∈ M)
  have := card_le_card sx
  unfold M at *
  omega

theorem one_shore [Fintype X] [Fintype Y] {d k h : ℕ} (hk : Lower d k)
    (hc : R.card = P.card+h+1) (hr : Rows E R (P.card+d))
    (ha : Stable E R P A) (ht : T ∈ A) (fixed : ∀ U ∈ A, V ⊆ U) :
    V.card + h*d + k ≤ P.card := by
  induction h generalizing R A V with
  | zero =>
    have pres : Present (V.image Prod.fst) A := fun _ hu => image_mono _ (fixed _ hu)
    have h := compress hk (by simpa using hc) hr ha ⟨T,ht⟩ pres
    rw [card_image_iff.mpr ((ha T ht).1.2.1.mono (fixed T ht))] at h
    simpa using h
  | succ h ih =>
    obtain ⟨hv,hp,_⟩ := ha T ht
    have eq := card_image_iff.mpr hv.2.1
    have eq' := card_image_iff.mpr hv.2.2.1
    rw [hp] at eq'
    obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show (T.image Prod.fst).card < R.card by omega)
    obtain ⟨W,_,C,ht',st,fixed',grow⟩ := growth ha ht fixed hr hi hn
    have rows : Rows E (R.erase i) (P.card+d) := fun j hj => hr j (mem_erase.mp hj).2
    have := ih (by rw [card_erase_of_mem hi];omega) rows st ht' fixed'
    rw [Nat.succ_mul]
    omega

end Rainbow
