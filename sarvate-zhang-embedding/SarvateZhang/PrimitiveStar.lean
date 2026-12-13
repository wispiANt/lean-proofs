module

public import SarvateZhang.PrimitiveStarCounts
import all SarvateZhang.SaturatedStar

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

private theorem sum_shift_subtype {q : ℕ} [NeZero q] (p : ZMod q →+ ZMod 3)
    (f : ZMod q → ℕ) : (∑ t : residueShifts p, f t) = ∑ t ∈ residueShifts p, f t :=
  Finset.sum_attach _ _

private theorem sum_star_subtype (D : Finset ℕ) (f : ℕ → Bool → ℕ) :
    (∑ u : D × Bool, f u.1 u.2) = ∑ d ∈ D, ∑ b : Bool, f d b := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_attach D (fun d : ℕ => ∑ b : Bool, f d b)

private theorem tagCount_extra (m : ZMod 3) :
    (if m = 1 then (1 : ℕ) else 0) + (if m = 2 then 1 else 0) = if m = 0 then 0 else 1 := by
  revert m
  decide

private theorem tagCount_extraDouble (m : ZMod 3) :
    (if m = 1+1 then (1 : ℕ) else 0) + (if m = 2+2 then 1 else 0) = if m = 0 then 0 else 1 := by
  revert m
  decide

set_option maxHeartbeats 2500000 in
/-- The primitive saturated layer develops the midpoint cuts only through
translations of residue zero modulo three. -/
theorem starPartition_saturated_primitive {s : ℕ} (hs : s % 6 = 4) (hs28 : 28 ≤ s) :
    NewPairPartition ((s+2)/3) s (s*((s-1)/3)) (· = .star) := by
  let r := (s-4)/6
  let q := 6*r+3
  have hq : q = s-1 := by omega
  have hq27 : 27 ≤ q := by omega
  have hodd : q % 2 = 1 := by omega
  have h3 : 3 ∣ q := by omega
  letI : NeZero q := ⟨by omega⟩
  let φ := ZMod.castHom h3 (ZMod 3)
  let p := φ.toAddMonoidHom
  let D := Finset.Icc 1 ((q-1)/2)
  let J := D × Bool
  let H := residueShifts p
  let I := (J ⊕ Bool) × H
  have hD : D.card = (q-1)/2 := by simp [D,Nat.card_Icc]
  have hH : H.card = q/3 := card_residueShifts h3
  have hI : Fintype.card I = s*((s-1)/3) := by
    change Fintype.card ((D × Bool ⊕ Bool) × H) = _
    simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe,Fintype.card_bool,hD,hH,hq]
    congr 1
    omega
  let j6 : J := (⟨6, Finset.mem_Icc.mpr ⟨by decide,by omega⟩⟩,false)
  let j8 : J := (⟨8, Finset.mem_Icc.mpr ⟨by decide,by omega⟩⟩,false)
  have hj : j6 ≠ j8 := by intro h; exact (by decide : (6 : ℕ) ≠ 8) (congrArg (fun j : J => j.1.val) h)
  let i (j : J) := regularStarMidpoint p (j.1.val : ZMod q) j.2
  let mid₀ : J ⊕ Bool → ZMod q
    | .inl j => i j
    | .inr false => 1
    | .inr true => 2
  let off : J ⊕ Bool → ZMod q
    | .inl j => j.1.val
    | .inr false => 5
    | .inr true => 1
  let center₀ : J ⊕ Bool → Option (ZMod q)
    | .inl j => if j=j6 then none else if j=j8 then some 3 else some (i j)
    | .inr false => some 4
    | .inr true => some 9
  let mid (u : I) := (u.2.val : ZMod q) + mid₀ u.1
  let a (u : I) := some (mid u+off u.1)
  let b (u : I) := some (mid u-off u.1)
  let center (u : I) := (center₀ u.1).map fun z => u.2.val+z
  have hoff (u : J ⊕ Bool) : off u ≠ 0 := by
    rcases u with ⟨d,b⟩ | b
    · have hd := Finset.mem_Icc.mp d.property
      change (d.val : ZMod q) ≠ 0
      exact zmod_natCast_ne_zero hd.1 (by omega)
    · cases b
      · exact zmod_natCast_ne_zero (d := 5) (by decide) (by omega)
      · simpa using zmod_natCast_ne_zero (n := q) (d := 1) (by decide) (by omega)
  have hpair (u : I) : midpointPartner (mid u) (a u) = b u :=
    midpointPartner_offset _ _ (hoff _)
  have hφ (k : ℕ) : φ (k : ZMod q) = (k : ZMod 3) := map_natCast φ k
  have hp (k : ℕ) : p (k : ZMod q) = (k : ZMod 3) := hφ k
  have hi6 : i j6 = 0 := by
    have h : p (6 : ZMod q) = 0 := by simpa only [Nat.cast_ofNat] using (hp 6).trans (by decide)
    simp only [i, j6, regularStarMidpoint]
    exact if_pos h
  have hi8 : i j8 = 1 := by
    have h : p (8 : ZMod q) ≠ 0 := by simpa only [Nat.cast_ofNat] using (hp 8).trans_ne (by decide : (8 : ZMod 3) ≠ 0)
    change (if p (8 : ZMod q) = 0 then 0 else if false = true then 2 else 1) = 1
    simp [h]
  have hcenter (u : J ⊕ Bool) : center₀ u ≠ some (mid₀ u+off u) ∧ center₀ u ≠ some (mid₀ u-off u) := by
    have hZ (d : ℕ) (hd : 1 ≤ d) (hD : d < q) : (d : ZMod q) ≠ 0 :=
      zmod_natCast_ne_zero hd hD
    rcases u with j | b
    · by_cases h6 : j=j6
      · simp [center₀,h6]
      · by_cases h8 : j=j8
        · subst j
          simp only [center₀, hj.symm, ite_false, ite_true, mid₀, off, hi8]
          change some (3 : ZMod q) ≠ some (1+8) ∧ some (3 : ZMod q) ≠ some (1-8)
          constructor
          · exact fun h => hZ 6 (by decide) (by omega) (by change (6 : ZMod q)=0; linear_combination -(Option.some.inj h))
          · exact fun h => hZ 10 (by decide) (by omega) (by change (10 : ZMod q)=0; linear_combination (Option.some.inj h))
        · simp only [center₀, h6,h8, ite_false,mid₀, Option.some.injEq, Option.some.inj]
          exact ⟨fun h => hoff (.inl j) (by linear_combination -(Option.some.inj h)),
            fun h => hoff (.inl j) (by linear_combination (Option.some.inj h))⟩
    · cases b
      · change some (4 : ZMod q) ≠ some (1+5) ∧ some (4 : ZMod q) ≠ some (1-5)
        exact ⟨fun h => hZ 2 (by decide) (by omega) (by change (2 : ZMod q)=0; linear_combination -(Option.some.inj h)),
          fun h => hZ 8 (by decide) (by omega) (by change (8 : ZMod q)=0; linear_combination (Option.some.inj h))⟩
      · change some (9 : ZMod q) ≠ some (2+1) ∧ some (9 : ZMod q) ≠ some (2-1)
        exact ⟨fun h => hZ 6 (by decide) (by omega) (by change (6 : ZMod q)=0; linear_combination (Option.some.inj h)),
          fun h => hZ 8 (by decide) (by omega) (by change (8 : ZMod q)=0; linear_combination (Option.some.inj h))⟩
  have ht (u : I) (z : ZMod q) :
      center u = some (u.2.val+z) → center₀ u.1 = some z := by
    intro h
    cases hc : center₀ u.1 with
    | none => simp [center,hc] at h
    | some k =>
      have hh : some (u.2.val+k) = some (u.2.val+z) := by
        simpa only [center,hc,Option.map_some] using h
      exact congrArg some (add_left_cancel (Option.some.inj hh))
  have hleft (u : I) : center u ≠ a u := fun he =>
    (hcenter u.1).1 (ht u _ (by simpa [a,mid,add_assoc] using he))
  have hright (u : I) : center u ≠ midpointPartner (mid u) (a u) := by
    rw [hpair]
    intro he
    exact (hcenter u.1).2 (ht u _ (by simpa [b,mid,add_sub_assoc] using he))
  have hd := zmod_double_bijective (n := q) (by rw [Nat.odd_iff]; exact hodd)
  have hsCard : Fintype.card (ZMod q)+1 = s := by rw [ZMod.card,hq]; omega
  rw [← hI]
  apply starPartition_of_prescribed_cuts (by omega) (by omega) hsCard hd.1 mid center a hleft hright
  intro x y hxy
  simp only [hpair,Finset.sum_add_distrib]
  have hsplit (F : J ⊕ Bool → ZMod q → ℕ) :
      (∑ u : I, F u.1 u.2) =
      (∑ j : J, ∑ t ∈ H, F (.inl j) t) + (∑ t ∈ H, F (.inr false) t) + ∑ t ∈ H, F (.inr true) t := by
    change (∑ u : (J ⊕ Bool) × H, F u.1 u.2) = _
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
    have hT (j : J ⊕ Bool) : (∑ t : H, F j t) = ∑ t ∈ H, F j t :=
      Finset.sum_attach H (F j)
    simp only [hT, sum_bool_nat, add_assoc]
  have hpD := regularStar_baseCounts r
  have hinf (y : ZMod q) :
      ((∑ u : I, (if midpointPartner (mid u) none = some y then 1 else 0 : ℕ)) +
        (∑ u : I, MG.edge (center u) (a u) none (some y))) +
        (∑ u : I, MG.edge (center u) (b u) none (some y)) =
        (s+2)/3 + (∑ u : I, MG.edge (a u) (b u) none (some y)) := by
    have hBase : (∑ u : I, (if midpointPartner (mid u) none = some y then 1 else 0 : ℕ)) =
        2*r + (if p y=0 then 0 else 1) + (if p y=1 then 1 else 0) + (if p y=2 then 1 else 0) := by
      change (∑ u : I, (fun j t => if midpointPartner (t+mid₀ j) none = some y then (1 : ℕ) else 0) u.1 u.2) = _
      rw [hsplit (fun j t => if midpointPartner (t+mid₀ j) none = some y then (1 : ℕ) else 0)]
      simp only [H, sum_residueMidpointInfinite, mid₀, show p (1 : ZMod q)=1 from φ.map_one,
        show p (2 : ZMod q)=2 from map_ofNat φ 2]
      rw [sum_star_subtype D (fun a b => if p y = p (regularStarMidpoint p (a : ZMod q) b) then (1 : ℕ) else 0)]
      exact congrArg (fun n : ℕ => n + (if p y=1 then 1 else 0) + (if p y=2 then 1 else 0)) (hpD (p y)).1
    have hEdges (sgn : Bool) :
        (∑ u : I, MG.edge (center u) (if sgn then a u else b u) none (some y)) =
        if p y=0 then 1 else 0 := by
      let O (j : J ⊕ Bool) (t : ZMod q) := t + (if sgn then mid₀ j + off j else mid₀ j - off j)
      have he (u : I) : (if sgn then a u else b u) = some (O u.1 u.2) := by
        cases sgn <;> simp [a,b,O,mid,add_assoc,add_sub_assoc]
      simp only [he]
      change (∑ u : I, (fun j t => MG.edge ((center₀ j).map (t+·)) (some (O j t)) none (some y)) u.1 u.2) = _
      rw [hsplit (fun j t => MG.edge ((center₀ j).map (t+·)) (some (O j t)) none (some y))]
      have hF (j : J) : (∑ t ∈ H, MG.edge ((center₀ (.inl j)).map (t+·)) (some (O (.inl j) t)) none (some y)) =
          if j=j6 then (if p y=0 then 1 else 0) else 0 := by
        by_cases hj6 : j=j6
        · subst j
          simp only [center₀, if_pos rfl, Option.map_none, O, mid₀, off, hi6, j6, zero_add, zero_sub]
          rw [sum_residueInfiniteEdge]
          have h6 : p (6 : ZMod q)=0 := by simpa only [Nat.cast_ofNat] using (hp 6).trans (by decide)
          have hn6 : p (-(6 : ZMod q)) = 0 :=
            (p.map_neg _).trans ((congrArg Neg.neg h6).trans neg_zero)
          cases sgn <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_ofNat,h6,hn6]
        · by_cases hj8 : j=j8 <;> simp [center₀,hj6,hj8,Ne.symm hj,MG.edge,MG.arc]
      simp only [hF, Fintype.sum_ite_eq']
      simp [center₀,MG.edge,MG.arc]
      exact Finset.sum_ite_eq_of_mem' (Finset.univ : Finset J) j6
        (fun _ => if p y=0 then (1 : ℕ) else 0) (Finset.mem_univ _)
    have hDrop : (∑ u : I, MG.edge (a u) (b u) none (some y)) = 0 := by simp [a,b,MG.edge,MG.arc]
    rw [hBase,hDrop]
    have hL := hEdges true
    have hR := hEdges false
    simp only [Bool.true_eq, Bool.false_eq_true, ite_true, ite_false] at hL hR
    rw [hL,hR]
    have he := tagCount_extra (p y)
    by_cases h0 : p y=0 <;> simp_all <;> omega
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hxy rfl).elim
  · exact hinf y
  · have hSym (u : I) : midpointPartner (mid u) (some x) = none ↔
        midpointPartner (mid u) none = some x := by
      constructor <;> intro h
      · rw [← h, midpointPartner_involutive]
      · rw [← h, midpointPartner_involutive]
    simp only [hSym, MG.edge_swap _ _ none (some x)]
    exact hinf x
  · have hne : x ≠ y := fun h => hxy (congrArg some h)
    let m := p (x+y)
    let Q (d : ZMod q) (k : ZMod 3) := if m=k then diffCount d x y else 0
    let W (g : Option (ZMod q)) (u v : ZMod q) :=
      match g with
      | none => 0
      | some c => Q (u-c) (p (c+u)) + Q (v-c) (p (c+v))
    have hW (g : Option (ZMod q)) (u v : ZMod q) :
        (∑ t ∈ H, (MG.edge (g.map (t+·)) (some (t+u)) (some x) (some y) +
          MG.edge (g.map (t+·)) (some (t+v)) (some x) (some y))) = W g u v := by
      cases g
      · simp [W,MG.edge,MG.arc]
      · simp only [Finset.sum_add_distrib,H,Option.map_some,sum_residueFiniteEdge,W,Q,m]
    have hQneg (d : ZMod q) (k : ZMod 3) : Q (-d) k = Q d k := by simp [Q,diffCount_neg]
    let F (j : J) := W (center₀ (.inl j)) (i j+off (.inl j)) (i j-off (.inl j))
    let G (j : J) := W (some (i j)) (i j+off (.inl j)) (i j-off (.inl j))
    have hreplace := sum_two_changed j6 j8 hj F G (by
      intro j h6 h8
      simp only [F,G,center₀,h6,h8,ite_false])
    have hReg : (∑ j : J, G j) =
        (∑ j : J, Q ((j.1.val : ZMod q)+j.1.val) (p (i j+i j))) +
          2*(if m=0 then 1 else 0) := by
      have hG (j : J) : G j = Q (j.1.val : ZMod q) (p (i j+i j+j.1.val)) +
          Q (j.1.val : ZMod q) (p (i j+i j-j.1.val)) := by
        dsimp only [G,W,off]
        rw [show i j + j.1.val - i j = (j.1.val : ZMod q) by abel,
          show i j - j.1.val - i j = -(j.1.val : ZMod q) by abel, hQneg]
        congr 2 <;> abel
      simp only [hG,Q]
      let f (a : ℕ) (b : Bool) := regularStarMidpoint p (a : ZMod q) b
      rw [sum_star_subtype D (fun a b =>
        ((if m = p (f a b+f a b+a) then diffCount (a : ZMod q) x y else 0) +
         (if m = p (f a b+f a b-a) then diffCount (a : ZMod q) x y else 0))),
        sum_star_subtype D (fun a b => if m = p (f a b+f a b) then diffCount ((a : ZMod q)+a) x y else 0)]
      exact regularStar_finiteBalance h3 hodd hne
    have hBase : (∑ u : I, (if midpointPartner (mid u) (some x) = some y then 1 else 0 : ℕ)) =
        2*r + (if m=0 then 0 else 1) + (if m=1+1 then 1 else 0) + (if m=2+2 then 1 else 0) := by
      change (∑ u : I, (fun j t => if midpointPartner (t+mid₀ j) (some x) = some y
        then (1 : ℕ) else 0) u.1 u.2) = _
      rw [hsplit (fun j t => if midpointPartner (t+mid₀ j) (some x) = some y then (1 : ℕ) else 0)]
      simp only [H, sum_residueMidpointFinite p hd _ x y hne, mid₀, m]
      have h1 : p (1+1 : ZMod q) = 1+1 := p.map_add _ _ |>.trans (congrArg₂ (·+·) φ.map_one φ.map_one)
      have h2 : p (2+2 : ZMod q) = 2+2 := p.map_add _ _ |>.trans (congrArg₂ (·+·) (map_ofNat φ 2) (map_ofNat φ 2))
      let f (a : ℕ) (b : Bool) := regularStarMidpoint p (a : ZMod q) b
      rw [h1,h2,sum_star_subtype D (fun a b => if p (x+y) = p (f a b+f a b) then (1 : ℕ) else 0)]
      exact congrArg (fun n : ℕ => n + (if m=1+1 then 1 else 0) + (if m=2+2 then 1 else 0)) (hpD m).2
    have hAdds : (∑ u : I, MG.edge (center u) (a u) (some x) (some y)) +
        (∑ u : I, MG.edge (center u) (b u) (some x) (some y)) =
        (∑ j : J, F j) + W (some 4) (1+5) (1-5) + W (some 9) (2+1) (2-1) := by
      rw [← Finset.sum_add_distrib]
      change (∑ u : I, (fun j t =>
        MG.edge ((center₀ j).map (t+·)) (some ((t+mid₀ j)+off j)) (some x) (some y) +
        MG.edge ((center₀ j).map (t+·)) (some ((t+mid₀ j)-off j)) (some x) (some y)) u.1 u.2) = _
      rw [hsplit (fun j t =>
        MG.edge ((center₀ j).map (t+·)) (some ((t+mid₀ j)+off j)) (some x) (some y) +
        MG.edge ((center₀ j).map (t+·)) (some ((t+mid₀ j)-off j)) (some x) (some y))]
      simp only [add_assoc,add_sub_assoc,hW,mid₀,off,F]
      rfl
    have hDrop : (∑ u : I, MG.edge (a u) (b u) (some x) (some y)) =
        (∑ j : J, Q ((j.1.val : ZMod q)+j.1.val) (p (i j+i j))) +
          Q 10 (1+1) + Q 2 (2+2) := by
      change (∑ u : I, (fun j t =>
        MG.edge (some ((t+mid₀ j)+off j)) (some ((t+mid₀ j)-off j)) (some x) (some y)) u.1 u.2) = _
      rw [hsplit (fun j t =>
        MG.edge (some ((t+mid₀ j)+off j)) (some ((t+mid₀ j)-off j)) (some x) (some y))]
      simp only [add_assoc,add_sub_assoc,H,sum_residueFiniteEdge,mid₀,off]
      have drop (i a : ZMod q) : Q (i-a-(i+a)) (p (i+(a+(i-a)))) = Q (a+a) (p (i+i)) := by
        rw [show i-a-(i+a) = -(a+a) by abel, hQneg, show i+(a+(i-a))=i+i by abel]
      change (∑ j : J, Q (i j-(j.1.val : ZMod q)-(i j+j.1.val))
        (p (i j+(j.1.val+(i j-j.1.val))))) +
        (Q (1-5-(1+5)) (p (1+(5+(1-5)))) + Q (2-1-(2+1)) (p (2+(1+(2-1))))) = _
      simp only [drop, show (5 : ZMod q)+5=10 by ring, show (1 : ZMod q)+1=2 by ring,
        show p (1+1 : ZMod q) = 1+1 from (p.map_add _ _).trans (congrArg₂ (·+·) φ.map_one φ.map_one),
        show p (2+2 : ZMod q) = 2+2 from (p.map_add _ _).trans (congrArg₂ (·+·) (map_ofNat φ 2) (map_ofNat φ 2)),
        show p (2 : ZMod q) = 1+1 from (show p (2 : ZMod q) = 2 from map_ofNat φ 2).trans (by decide)]
    have hcor : F j6 + F j8 + W (some 4) (1+5) (1-5) + W (some 9) (2+1) (2-1) =
        G j6 + G j8 + Q 10 (1+1) + Q 2 (2+2) := by
      have hF6 : F j6 = 0 := by simp [F,center₀,W]
      have hF8 : F j8 = Q 6 0 + Q 10 2 := by
        simp only [F,center₀,hj.symm,ite_false,ite_true,hi8,off,j8,W,Nat.cast_ofNat]
        have h₁ : (1+(8 : ZMod q)-3) = 6 := by ring
        have h₂ : (1-(8 : ZMod q)-3) = -10 := by ring
        have h₃ : p (3+(1+(8 : ZMod q))) = 0 := by
          rw [show 3+(1+(8 : ZMod q)) = (12 : ZMod q) by ring]
          exact (hp 12).trans (by decide)
        have h₄ : p (3+(1-(8 : ZMod q))) = 2 := by
          rw [show 3+(1-(8 : ZMod q)) = -(4 : ZMod q) by ring]
          exact (p.map_neg _).trans ((congrArg Neg.neg (hp 4)).trans (by decide))
        rw [h₁,h₂,h₃,h₄,hQneg]
      have hG6 : G j6 = Q 6 0 + Q 6 0 := by
        simp only [G,hi6,off,j6,W,Nat.cast_ofNat,zero_add,zero_sub,sub_zero,hQneg]
        have h₀ : p (6 : ZMod q)=0 := (hp 6).trans (by decide)
        have hn : p (-(6 : ZMod q))=0 := (p.map_neg _).trans ((congrArg Neg.neg h₀).trans neg_zero)
        simp only [h₀, hn]
      have hG8 : G j8 = Q 8 1 + Q 8 0 := by
        simp only [G,hi8,off,j8,W,Nat.cast_ofNat]
        have h₃ : p (1+(1+(8 : ZMod q))) = 1 := by
          rw [show 1+(1+(8 : ZMod q)) = (10 : ZMod q) by ring]
          exact (hp 10).trans (by decide)
        have h₄ : p (1+(1-(8 : ZMod q))) = 0 := by
          rw [show 1+(1-(8 : ZMod q)) = -(6 : ZMod q) by ring]
          exact (p.map_neg _).trans ((congrArg Neg.neg (hp 6)).trans (by decide))
        rw [show 1+(8 : ZMod q)-1 = 8 by ring, show 1-(8 : ZMod q)-1 = -8 by ring,h₃,h₄,hQneg]
      have h₅ : W (some 4) (1+5) (1-5) = Q 2 1 + Q 8 0 := by
        simp only [W, show 1+(5 : ZMod q)-4 = 2 by ring, show 1-(5 : ZMod q)-4 = -8 by ring,
          show 4+(1+(5 : ZMod q)) = 10 by ring, show 4+(1-(5 : ZMod q)) = 0 by ring, hQneg]
        rw [show p (10 : ZMod q)=1 from (hp 10).trans (by decide), p.map_zero]
      have h₁ : W (some 9) (2+1) (2-1) = Q 6 0 + Q 8 1 := by
        simp only [W, show 2+(1 : ZMod q)-9 = -6 by ring, show 2-(1 : ZMod q)-9 = -8 by ring,
          show 9+(2+(1 : ZMod q)) = 12 by ring, show 9+(2-(1 : ZMod q)) = 10 by ring,hQneg]
        rw [show p (12 : ZMod q)=0 from (hp 12).trans (by decide),
          show p (10 : ZMod q)=1 from (hp 10).trans (by decide)]
      rw [hF6,hF8,hG6,hG8,h₅,h₁,show (1+1 : ZMod 3)=2 by decide, show (2+2 : ZMod 3)=1 by decide]
      omega
    rw [hBase, add_assoc, hAdds,hDrop]
    have he := tagCount_extraDouble m
    by_cases h0 : m=0 <;> simp_all only [h0, ite_true, ite_false, Nat.add_zero, mul_one, mul_zero] <;> omega

#print axioms starPartition_saturated_primitive

end SarvateZhang
