module

public import SarvateZhang.G6
public import SarvateZhang.GapPartition

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

namespace SarvateZhang

open GapPartition

/-- Label the star by its center and leaves, and orient each remaining edge by the order on the vertices. -/
theorem labelLocalFactor {s t : ℕ} (hst : s = 2*t+4) {F : Fin s → Fin s → Prop}
    (hF : Factor F) : ∃ e : ((Fin t × Fin 2) ⊕ Fin 4) ≃ Fin s,
      ∀ x y, F (e x) (e y) ↔ LocalFactorEdge x y := by
  classical
  obtain ⟨a,b,d,c, hsym, hirr, hbd, hdc, hcb, hstar, huniq⟩ := hF
  have hab : F a b := (hstar b).2 (Or.inl rfl)
  have had : F a d := (hstar d).2 (Or.inr (Or.inl rfl))
  have hac : F a c := (hstar c).2 (Or.inr (Or.inr rfl))
  have hne (x y) (h : F x y) : x ≠ y := fun hxy => hirr y (hxy ▸ h)
  have hab' := hne _ _ hab
  have had' := hne _ _ had
  have hac' := hne _ _ hac
  let S : Fin 4 → Fin s := ![a,b,d,c]
  have hSinj : Function.Injective S := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [S, eq_comm]
  let R := Set.range S
  have hR (x : Fin s) : x ∈ R ↔ x = a ∨ x = b ∨ x = d ∨ x = c := by
    change (∃ j, S j = x) ↔ _
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [S]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hsame {x y z} (hx : x ≠ a) (hy : F x y) (hz : F x z) : y = z := by
    obtain ⟨w, _, hw⟩ := huniq x hx
    exact (hw y hy).trans (hw z hz).symm
  have hRclosed {x y} (hx : x ∈ R) (h : F x y) : y ∈ R := by
    apply (hR y).2
    rcases (hR x).1 hx with rfl | rfl | rfl | rfl
    · exact Or.inr ((hstar y).1 h)
    · exact Or.inl (hsame hab'.symm h (hsym _ _ hab))
    · exact Or.inl (hsame had'.symm h (hsym _ _ had))
    · exact Or.inl (hsame hac'.symm h (hsym _ _ hac))
  let E := {p : Fin s × Fin s // p.1 < p.2 ∧ p.1 ∉ R ∧ p.2 ∉ R ∧ F p.1 p.2}
  let v (p : E × Fin 2) : Fin s := if p.2 = 0 then p.1.val.1 else p.1.val.2
  have hvout (p : E × Fin 2) : v p ∉ R := by
    by_cases h : p.2 = 0
    · simpa [v, h] using p.1.property.2.1
    · simpa [v, h] using p.1.property.2.2.1
  have hR0 : a ∈ R := ⟨0, rfl⟩
  have hane (p : E × Fin 2) : v p ≠ a := fun h => hvout p (h.symm ▸ hR0)
  let flip (p : E × Fin 2) : E × Fin 2 := (p.1, if p.2 = 0 then 1 else 0)
  have hflip (p : E × Fin 2) : F (v p) (v (flip p)) := by
    obtain ⟨p,i⟩ := p
    fin_cases i
    · simpa [v, flip] using p.property.2.2.2
    · simpa [v, flip] using hsym _ _ p.property.2.2.2
  have hvinj : Function.Injective v := by
    rintro ⟨p,i⟩ ⟨q,j⟩ hpq
    have hp := hflip (p,i)
    have hq := hflip (q,j)
    rw [← hpq] at hq
    have hu := hsame (hane (p,i)) hp hq
    have hpord := p.property.1
    have hqord := q.property.1
    fin_cases i <;> fin_cases j <;> simp [v, flip] at hpq hu
    · exact Prod.ext (Subtype.ext (Prod.ext hpq hu)) rfl
    · omega
    · omega
    · exact Prod.ext (Subtype.ext (Prod.ext hu hpq)) rfl
  have hvsurj (x : Fin s) (hx : x ∉ R) : ∃ p, v p = x := by
    obtain ⟨y, hy, _⟩ := huniq x (fun h => hx (h.symm ▸ hR0))
    have hout : y ∉ R := fun h => hx (hRclosed h (hsym _ _ hy))
    rcases lt_or_gt_of_ne (hne _ _ hy) with h | h
    · exact ⟨(⟨(x,y), h, hx, hout, hy⟩, 0), rfl⟩
    · refine ⟨(⟨(y,x), h, hout, hx, hsym _ _ hy⟩, 1), ?_⟩
      simp [v]
  let C : Set (Fin s) := Rᶜ
  let l : (E × Fin 2) ≃ C := Equiv.ofBijective (fun p => ⟨v p, hvout p⟩) ⟨
    fun _ _ hp => hvinj (congrArg Subtype.val hp),
    fun ⟨x,hx⟩ => by obtain ⟨p,hp⟩ := hvsurj x hx; exact ⟨p, Subtype.ext hp⟩⟩
  let r : Fin 4 ≃ R := Equiv.ofInjective S hSinj
  have hRcard : Fintype.card R = 4 := by simpa using (Fintype.card_congr r).symm
  have hCcard : Fintype.card C = s-4 := by
    change Fintype.card {x // x ∉ R} = s-4
    rw [Fintype.card_subtype_compl (· ∈ R), Fintype.card_fin, hRcard]
  have hEcard : Fintype.card E = t := by
    have h := Fintype.card_congr l
    rw [Fintype.card_prod, Fintype.card_fin, hCcard] at h
    omega
  let g : Fin t ≃ E := Fintype.equivOfCardEq (by simpa using hEcard.symm)
  let e : ((Fin t × Fin 2) ⊕ Fin 4) ≃ Fin s :=
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr r ((Equiv.prodCongr g (Equiv.refl _)).trans l))).trans
      (Equiv.Set.sumCompl R)
  have heL (p : Fin t × Fin 2) : e (.inl p) = v (g p.1, p.2) := rfl
  have heR (i : Fin 4) : e (.inr i) = S i := rfl
  have hmatch (p q : E × Fin 2) : F (v p) (v q) ↔ p.1 = q.1 ∧ p ≠ q := by
    constructor
    · intro h
      have he : q = flip p := hvinj (hsame (hane p) h (hflip p))
      exact ⟨by rw [he], fun he' => hirr _ (he' ▸ h)⟩
    · rintro ⟨he, hn⟩
      have hbits : q.2 ≠ p.2 := fun h => hn (Prod.ext he h.symm)
      have hf : q = flip p := by
        refine Prod.ext (show q.1 = (flip p).1 from he.symm) ?_
        change q.2 = if p.2 = 0 then 1 else 0
        revert hbits
        generalize p.2 = i
        generalize q.2 = j
        fin_cases i <;> fin_cases j <;> decide
      rw [hf]
      exact hflip p
  have hleaf (x : Fin s) (hx : x ≠ a) (hax : F a x) (y : Fin s) : F x y ↔ y = a :=
    ⟨fun h => hsame hx h (hsym _ _ hax), fun h => h.symm ▸ hsym _ _ hax⟩
  refine ⟨e, ?_⟩
  rintro (p | i) (q | j)
  · rw [heL, heL, hmatch]
    simp [LocalFactorEdge, Prod.ext_iff]
  · rw [heL, heR]
    exact iff_false_intro (fun h => hvout _ (hRclosed ⟨j,rfl⟩ (hsym _ _ h)))
  · rw [heL, heR]
    exact iff_false_intro (fun h => hvout _ (hRclosed ⟨i,rfl⟩ h))
  · rw [heR, heR]
    have hb := hleaf b hab'.symm hab
    have hd := hleaf d had'.symm had
    have hc := hleaf c hac'.symm hac
    fin_cases i <;> fin_cases j <;>
      simp [S, LocalFactorEdge, hstar, hb, hd, hc, hab', had', hac',
        hab'.symm, had'.symm, hac'.symm, hbd, hdc, hcb, hbd.symm, hdc.symm, hcb.symm]

#print axioms labelLocalFactor

end SarvateZhang
