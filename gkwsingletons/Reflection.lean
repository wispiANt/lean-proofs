module

public import Mathlib

@[expose] public section

open scoped Classical
noncomputable section
namespace GKWReflection

variable {V : Type*} [Fintype V]

def pack (D : Set V → Prop) (A : Set V) :=
  {P : Set (Set V) | (∀ B ∈ P, D B) ∧ P.Pairwise Disjoint ∧ ⋃₀ P ⊆ A}

def parts (D : Set V → Prop) (A : Set V) :=
  {P : Set (Set V) | (∀ B ∈ P, D B) ∧ P.Pairwise Disjoint ∧ ⋃₀ P = A}

def wt (w : Set V → ℝ) (P : Set (Set V)) := ∏ B ∈ P.toFinset, w B

def Z (D : Set V → Prop) (w : Set V → ℝ) (A : Set V) :=
  ∑ P ∈ (parts D A).toFinset, wt w P

theorem sum_split_aux (D E : Set V → Prop) (w : Set V → ℝ) (A : Set V)
    (h : ∀ B, D B → ¬ E B) (f : Set (Set V) → ℝ)
    (U : Set (Set (Set V))) (T : Set (Set V) → Set (Set (Set V)))
    (hUT : ∀ P Q, P ∈ U ∧ Q ∈ T P ↔
      (∀ B ∈ P, D B) ∧ (∀ B ∈ Q, E B) ∧
      (P ∪ Q).Pairwise Disjoint ∧ ⋃₀ P ∪ ⋃₀ Q = A) :
    (∑ R ∈ (parts (fun B => D B ∨ E B) A).toFinset, wt w R * f R) =
      ∑ P ∈ U.toFinset, ∑ Q ∈ (T P).toFinset, wt w P * wt w Q * f (P ∪ Q) := by
  let L (R : Set (Set V)) := {B ∈ R | D B}
  let K (R : Set (Set V)) := {B ∈ R | E B}
  have join (R) (hr : R ∈ (parts (fun B => D B ∨ E B) A).toFinset) :
      L R ∪ K R = R := by
    replace hr := Set.mem_toFinset.mp hr
    ext B
    simp only [L, K, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hb => hb.elim And.left And.left, fun hb =>
      (hr.1 B hb).elim (fun d => .inl ⟨hb,d⟩) (fun e => .inr ⟨hb,e⟩)⟩
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun R _ => ⟨L R, K R⟩) (fun p _ => p.1 ∪ p.2) ?_ ?_ join ?_ ?_
  · intro R hr
    have hj := join R hr
    replace hr := Set.mem_toFinset.mp hr
    simp only [Finset.mem_sigma, Set.mem_toFinset, hUT]
    refine ⟨fun _ hb => hb.2, fun _ hb => hb.2, ?_, ?_⟩
    · rw [hj]; exact hr.2.1
    · rw [← Set.sUnion_union, hj, hr.2.2]
  · rintro ⟨P,Q⟩ hp
    simp only [Finset.mem_sigma, Set.mem_toFinset, hUT] at hp
    exact Set.mem_toFinset.mpr ⟨fun B hb => Or.imp (hp.1 B) (hp.2.1 B) hb,
      hp.2.2.1, (Set.sUnion_union P Q).trans hp.2.2.2⟩
  · rintro ⟨P,Q⟩ hp
    simp only [Finset.mem_sigma, Set.mem_toFinset, hUT] at hp
    have hl : L (P ∪ Q) = P := by
      ext B
      exact ⟨fun hb => hb.1.resolve_right (fun b => h B hb.2 (hp.2.1 B b)),
        fun b => ⟨.inl b, hp.1 B b⟩⟩
    have hk : K (P ∪ Q) = Q := by
      ext B
      exact ⟨fun hb => hb.1.resolve_left (fun b => h B (hp.1 B b) hb.2),
        fun b => ⟨.inr b, hp.2.1 B b⟩⟩
    simp only [hl, hk]
  · intro R hr
    have hd : Disjoint (L R) (K R) :=
      Set.disjoint_left.mpr fun {B} hb hc => h B hb.2 hc.2
    have wu (P Q : Set (Set V)) (hd : Disjoint P Q) :
        wt w (P ∪ Q) = wt w P * wt w Q := by
      unfold wt
      rw [Set.toFinset_union]
      exact Finset.prod_union (Finset.disjoint_left.mpr fun _ hp hq =>
        Set.disjoint_left.mp hd (Set.mem_toFinset.mp hp) (Set.mem_toFinset.mp hq))
    have he := wu (L R) (K R) hd
    rw [join R hr] at he
    simp only [join R hr, he]

theorem sum_split (D E : Set V → Prop) (w : Set V → ℝ) (A : Set V)
    (h : ∀ B, D B → ¬ E B) (f : Set (Set V) → ℝ) :
    (∑ R ∈ (parts (fun B => D B ∨ E B) A).toFinset, wt w R * f R) =
      ∑ P ∈ (pack D A).toFinset, ∑ Q ∈ (parts E (A \ ⋃₀ P)).toFinset,
        wt w P * wt w Q * f (P ∪ Q) := by
  refine sum_split_aux D E w A h f (pack D A) (fun P => parts E (A \ ⋃₀ P)) ?_
  intro P Q
  constructor
  · rintro ⟨⟨hp,hpp,ha⟩,hq,hqq,hb⟩
    refine ⟨hp,hq,Set.pairwise_union_of_symm.mpr ⟨hpp,hqq,?_⟩,?_⟩
    · intro B hBlock C hc _
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hxq := Set.subset_sUnion_of_mem hc hy
      rw [hb] at hxq
      exact hxq.2 (Set.subset_sUnion_of_mem hBlock hx)
    · rw [hb]
      exact Set.union_sdiff_cancel ha
  · rintro ⟨hp,hq,hpair,ha⟩
    obtain ⟨hpp,hqq,hcross⟩ := Set.pairwise_union_of_symm.mp hpair
    refine ⟨⟨hp,hpp,by rw [← ha]; exact Set.subset_union_left⟩,hq,hqq,?_⟩
    rw [← ha]
    ext x
    constructor
    · intro hx
      refine ⟨.inr hx, ?_⟩
      obtain ⟨C,hc,hxc⟩ := hx
      rintro ⟨B,hb,hxb⟩
      exact Set.disjoint_left.mp (hcross B hb C hc (fun e =>
        h C (e ▸ hp B hb) (hq C hc))) hxb hxc
    · exact fun hx => hx.1.resolve_left hx.2

theorem Z_split (D E : Set V → Prop) (w : Set V → ℝ) (A : Set V)
    (h : ∀ B, D B → ¬ E B) :
    Z (fun B => D B ∨ E B) w A =
      ∑ P ∈ (pack D A).toFinset, wt w P * Z E w (A \ ⋃₀ P) := by
  simpa only [Z, mul_one, Finset.mul_sum] using sum_split D E w A h (fun _ => 1)

theorem Z_halves (D E : Set V → Prop) (w : Set V → ℝ)
    {L R A B : Set V} (h : ∀ C, D C → ¬ E C)
    (hl : ∀ C, D C → C ⊆ L) (hr : ∀ C, E C → C ⊆ R)
    (hd : Disjoint L R) (ha : A ⊆ L) (hb : B ⊆ R) :
    Z (fun C => D C ∨ E C) w (A ∪ B) = Z D w A * Z E w B := by
  have aux (P Q : Set (Set V)) :
      P ∈ parts D A ∧ Q ∈ parts E B ↔
      (∀ C ∈ P, D C) ∧ (∀ C ∈ Q, E C) ∧
      (P ∪ Q).Pairwise Disjoint ∧ ⋃₀ P ∪ ⋃₀ Q = A ∪ B := by
    constructor
    · rintro ⟨⟨hp,hpp,hpa⟩,hq,hqq,hqb⟩
      refine ⟨hp,hq,Set.pairwise_union_of_symm.mpr ⟨hpp,hqq,?_⟩,by rw [hpa,hqb]⟩
      exact fun C hc F hf _ => hd.mono (hl C (hp C hc)) (hr F (hq F hf))
    · rintro ⟨hp,hq,hpair,he⟩
      obtain ⟨hpp,hqq,_⟩ := Set.pairwise_union_of_symm.mp hpair
      have hpl : ⋃₀ P ⊆ L := Set.sUnion_subset fun C hc => hl C (hp C hc)
      have hqr : ⋃₀ Q ⊆ R := Set.sUnion_subset fun C hc => hr C (hq C hc)
      rw [Set.disjoint_left] at hd
      refine ⟨⟨hp,hpp,?_⟩,hq,hqq,?_⟩
      · ext x
        have hx := Set.ext_iff.mp he x
        simp only [Set.mem_union] at hx
        exact ⟨fun p => (hx.mp (.inl p)).resolve_right (fun b => hd (hpl p) (hb b)),
          fun a => (hx.mpr (.inl a)).resolve_right (fun q => hd (ha a) (hqr q))⟩
      · ext x
        have hx := Set.ext_iff.mp he x
        simp only [Set.mem_union] at hx
        exact ⟨fun q => (hx.mp (.inr q)).resolve_left (fun a => hd (ha a) (hqr q)),
          fun b => (hx.mpr (.inr b)).resolve_left (fun p => hd (hpl p) (hb b))⟩
  rw [Z,Z,Z,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simpa only [mul_one] using
    sum_split_aux D E w (A ∪ B) h (fun _ => 1) (parts D A) (fun _ => parts E B) aux

/-- The same full crossing family indexes both factors. -/
def side (D : Set V → Prop) (w : Set V → ℝ) (L A : Set V) (P : Set (Set V)) :=
  if ⋃₀ P ∩ L ⊆ A then Z D w (A \ ⋃₀ P) else 0

theorem Z_gram (C D E : Set V → Prop) (w : Set V → ℝ)
    {L R A B : Set V} (hc : ∀ F, C F → ¬ (D F ∨ E F)) (h : ∀ F, D F → ¬ E F)
    (hl : ∀ F, D F → F ⊆ L) (hr : ∀ F, E F → F ⊆ R)
    (hd : Disjoint L R) (ha : A ⊆ L) (hb : B ⊆ R)
    (hw : ∀ F, C F → w F = 1) :
    Z (fun F => C F ∨ D F ∨ E F) w (A ∪ B) =
      ∑ P ∈ (pack C (L ∪ R)).toFinset, side D w L A P * side E w R B P := by
  rw [Z_split C _ w _ hc]
  have hs : (pack C (A ∪ B)).toFinset ⊆ (pack C (L ∪ R)).toFinset := by
    intro P hp
    replace hp := Set.mem_toFinset.mp hp
    exact Set.mem_toFinset.mpr ⟨hp.1,hp.2.1,hp.2.2.trans (Set.union_subset_union ha hb)⟩
  symm
  refine (Finset.sum_subset hs ?_).symm.trans (Finset.sum_congr rfl ?_)
  · intro P hp hn
    replace hp := Set.mem_toFinset.mp hp
    by_cases h1 : ⋃₀ P ∩ L ⊆ A
    · have h2 : ¬ ⋃₀ P ∩ R ⊆ B := by
        intro h2
        refine hn (Set.mem_toFinset.mpr ⟨hp.1,hp.2.1,?_⟩)
        exact fun _ hx => Or.imp (fun l => h1 ⟨hx,l⟩) (fun r => h2 ⟨hx,r⟩) (hp.2.2 hx)
      simp [side, h2]
    · simp [side, h1]
  · intro P hp
    replace hp := Set.mem_toFinset.mp hp
    have h1 : ⋃₀ P ∩ L ⊆ A := fun _ hx =>
      (hp.2.2 hx.1).resolve_right fun b => Set.disjoint_left.mp hd hx.2 (hb b)
    have h2 : ⋃₀ P ∩ R ⊆ B := fun _ hx =>
      (hp.2.2 hx.1).resolve_left fun a => Set.disjoint_left.mp hd (ha a) hx.2
    have hw' : wt w P = 1 :=
      Finset.prod_eq_one fun F hf => hw F (hp.1 F (Set.mem_toFinset.mp hf))
    rw [side, side, ite_eq_left h1, ite_eq_left h2, hw', one_mul, Set.union_sdiff_distrib,
      Z_halves D E w h hl hr hd (Set.sdiff_subset.trans ha) (Set.sdiff_subset.trans hb)]

theorem Z_reflect (C D E : Set V → Prop) (w : Set V → ℝ)
    {L A B : Set V} (e : V ≃ V)
    (hc : ∀ F, C F → ¬ (D F ∨ E F)) (h : ∀ F, D F → ¬ E F)
    (hl : ∀ F, D F → F ⊆ L) (hr : ∀ F, E F → F ⊆ e '' L)
    (hd : Disjoint L (e '' L)) (ha : A ⊆ L) (hb : B ⊆ L)
    (hw : ∀ F, C F → w F = 1) (he : ∀ F, C F → e '' F = F)
    (hz : ∀ X, Z E w (e '' X) = Z D w X) :
    Z (fun F => C F ∨ D F ∨ E F) w (A ∪ e '' B) ^ 2 ≤
      Z (fun F => C F ∨ D F ∨ E F) w (A ∪ e '' A) *
      Z (fun F => C F ∨ D F ∨ E F) w (B ∪ e '' B) := by
  have gram (X Y : Set V) (hx : X ⊆ L) (hy : Y ⊆ L) :
      Z (fun F => C F ∨ D F ∨ E F) w (X ∪ e '' Y) =
        ∑ P ∈ (pack C (L ∪ e '' L)).toFinset, side D w L X P * side D w L Y P := by
    rw [Z_gram C D E w hc h hl hr hd hx (Set.image_mono hy) hw]
    refine Finset.sum_congr rfl fun P hp => ?_
    replace hp := Set.mem_toFinset.mp hp
    have heP : e '' ⋃₀ P = ⋃₀ P := by
      rw [Set.image_sUnion, Set.image_congr (g := id) (fun F hf => he F (hp.1 F hf)),
        Set.image_id]
    have hm := Set.image_subset_image_iff (s := ⋃₀ P ∩ L) (t := Y) e.injective
    rw [Set.image_inter e.injective, heP] at hm
    have hz' := hz (Y \ ⋃₀ P)
    rw [Set.image_sdiff e.injective, heP] at hz'
    simp only [side, hm, hz']
  rw [gram A B ha hb, gram A A ha ha, gram B B hb hb]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq
    (pack C (L ∪ e '' L)).toFinset (side D w L A) (side D w L B)
omit [Fintype V] in
theorem parts_image (D E : Set V → Prop) (e : V ≃ V) (A : Set V)
    (h : ∀ F, D F → E (e '' F)) (P : Set (Set V)) (hp : P ∈ parts D A) :
    Set.image e '' P ∈ parts E (e '' A) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨F,hf,rfl⟩
    exact h F (hp.1 F hf)
  · rintro _ ⟨F,hf,rfl⟩ _ ⟨G,hg,rfl⟩ hn
    exact (Set.disjoint_image_iff e.injective).mpr
      (hp.2.1 hf hg (fun e' => hn (congrArg _ e')))
  · rw [← Set.image_sUnion, hp.2.2]

theorem Z_image (D E : Set V → Prop) (w : Set V → ℝ) (e : V ≃ V)
    (h : ∀ F, D F ↔ E (e '' F)) (hw : ∀ F, D F → w (e '' F) = w F)
    (A : Set V) : Z E w (e '' A) = Z D w A := by
  have inv (F : Set V) : e '' (e.symm '' F) = F := by
    rw [Set.image_image]
    simp
  have inv' (F : Set V) : e.symm '' (e '' F) = F := by
    rw [Set.image_image]
    simp
  symm
  refine Finset.sum_bij (fun P _ => Set.image e '' P) ?_ ?_ ?_ ?_
  · intro P hp
    exact Set.mem_toFinset.mpr (parts_image D E e A (fun F => (h F).mp)
      P (Set.mem_toFinset.mp hp))
  · exact fun _ _ _ _ he =>
      Set.image_injective.mpr (Set.image_injective.mpr e.injective) he
  · intro Q hq
    have hh (F : Set V) (hf : E F) : D (e.symm '' F) :=
      (h _).mpr (by rwa [inv])
    have hp := parts_image E D e.symm (e '' A) hh Q (Set.mem_toFinset.mp hq)
    rw [inv'] at hp
    refine ⟨_, Set.mem_toFinset.mpr hp, ?_⟩
    rw [Set.image_image]
    simp only [inv, Set.image_id']
  · intro P hp
    have mem (Q : Set (Set V)) (F : Set V) : F ∈ Q.toFinset ↔ F ∈ Q := Set.mem_toFinset
    refine Finset.prod_bij (fun F _ => e '' F) ?_ ?_ ?_ ?_
    · exact fun F hf => (mem _ _).mpr ⟨F,Set.mem_toFinset.mp hf,rfl⟩
    · exact fun _ _ _ _ he => Set.image_injective.mpr e.injective he
    · intro G hg
      obtain ⟨F,hf,rfl⟩ := (mem _ _).mp hg
      exact ⟨F,Set.mem_toFinset.mpr hf,rfl⟩
    · exact fun F hf => (hw F ((Set.mem_toFinset.mp hp).1 F (Set.mem_toFinset.mp hf))).symm
end GKWReflection
