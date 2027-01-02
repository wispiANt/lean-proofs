module

public import Green24.Combined

@[expose] public section

namespace Green24

def cutoff (m : Nat) (h : Profile) := if h.full then m-3 else m-2

def histSlot (a b c : Cell) (paid : Bool) (u : Nat) :=
  let x := kernel a.c b.mass u + kernel b.c c.mass u + kernel c.c a.mass u
  let y := kernel a.c b.d u + kernel b.c c.d u + kernel c.c a.d u
  if paid then smaller x (y+allowance (a.c+b.c+c.c) u) else x

def histScore (a b c : Cell) (m n : Nat) (paid : Bool) :=
  peak n fun u => histSlot a b c paid u +
    (if u=0 then peak (n-1) fun v => tailScore a b c m u (v+1)
     else peak (n-u) fun v => tailScore a b c m u v)

def histCost (m : Nat) (h : Profile) (paid : Bool) :=
  let n := cutoff m h
  let d := h.sum.d
  let r := min (K d) h.dSquares + h.dot + d*d/2
  let t := if paid then K h.sum.c+r else
    min (min (K m) (coarseInside h)) (min (K h.sum.c) h.cSquares+r)
  t + pairPeak m (histScore h.a h.c h.b m n paid) (histScore h.a h.b h.c m n paid)

def histOK (m : Nat) (h : Profile) :=
  decide (histCost m h false ≤ m*m) || decide (histCost m h true ≤ m*m)

theorem histSlot_le (a b c w : Cell) (paid : Bool) :
    rowMain a b c paid w.x w.y ≤ histSlot a b c paid w.c := by
  have aux (i j : Cell) : primary i j ⟨w.x,w.y,0⟩ ≤ kernel i.c j.mass w.c := by
    unfold primary; rw [smaller_eq]; exact Nat.min_le_left _ _
  have := aux a b
  have := aux b c
  have := aux c a
  have x := outer_slot_cap a b ⟨w.x,w.y,0⟩
  have y := outer_slot_cap b c ⟨w.x,w.y,0⟩
  have z := outer_slot_cap c a ⟨w.x,w.y,0⟩
  cases paid <;> simp only [rowMain,histSlot,partScore,if_true,if_false,Bool.false_eq_true,
    smaller_eq,Cell.c] at * <;> omega

theorem histScore_le {m n k x : Nat} {a b c w : Cell} {paid : Bool}
    (pos : 0 < w.mass) (le : w.mass ≤ n) (bnd : x ≤ boundMain a b c w paid + k) :
    x+H (m-w.mass) ≤ histScore a b c m n paid+k := by
  have e : w.c+w.d=w.mass := rfl
  have t : tailScore a b c m w.c w.d ≤
      (if w.c=0 then peak (n-1) fun v => tailScore a b c m w.c (v+1)
       else peak (n-w.c) fun v => tailScore a b c m w.c v) := by
    split
    · have h := peak_ok (f := fun z => tailScore a b c m w.c (z+1)) (show w.d-1 ≤ n-1 by omega)
      rw [show w.d-1+1=w.d by omega] at h
      exact h
    · exact peak_ok (by omega)
  have h : rowMain a b c paid w.x w.y + tailScore a b c m w.c w.d ≤ histScore a b c m n paid := by
    apply Nat.le_trans (Nat.add_le_add (histSlot_le a b c w paid) t)
    apply Nat.le_trans _ (peak_ok (show w.c ≤ n by omega))
    exact Nat.le_refl _
  unfold tailScore at h
  rw [e] at h
  unfold boundMain at bnd
  omega

theorem Data.cutoff {B U V W : List Int} {P : List Copy} (D : Data B U V P) {e : Int}
    (p : Int) (he : e=1 ∨ e=2) (toW : ∀ q ∈ Slice P e, weight q ∈ W)
    (ct : Critical B.length (Total B) W.length (cnt P e)) :
    W.length ≤ Green24.cutoff B.length (profile p B) := by
  have t := ct.2.1
  have cap := (D.outside_cap he toW).1
  have k : 2 ≤ B.length-W.length := by
    by_cases z : B.length-W.length ≤ 1
    · rw [hsmall z] at t
      omega
    omega
  unfold Green24.cutoff
  split
  · rename_i f
    by_cases eq : W.length+2=B.length
    · have := D.strict f he toW eq
      rw [show B.length-W.length=2 by omega,show H 2=1 by rfl] at t
      omega
    omega
  omega

theorem opposite_le (h : Profile) : h.opposite ≤ h.dot := by
  have aux (i : Cell) : outerSlot i i h.sum ≤ i.c*i.d :=
    Nat.le_trans (outer_slot_cap i i h.sum) (kernel_product _ _ _)
  exact Nat.add_le_add (Nat.add_le_add (aux h.a) (aux h.b)) (aux h.c)

theorem Data.hist_ok {B U V : List Int} {P : List Copy}
    (D : Data B U V P) (st : StrengthenedBelow B.length)
    (p : Int) (cp : 0 < (major p B).length) (dp : 0 < (minor p B).length)
    (crit : Critical B.length (Total B) U.length (cnt P 1) ∨ Critical B.length (Total B) V.length (cnt P 2))
    (ok : histOK B.length (profile p B) = true) :
    Budget B.length U.length V.length P.length := by
  obtain ⟨x,a⟩ := D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)
  obtain ⟨y,b⟩ := D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)
  have em {x w : Nat} (h : x ≤ Match B * w) : x ≤ 0 ∨ 0 < w := by
    cases w with
    | zero => simp at h; omega
    | succ w => omega
  have L := D.options p (.inl rfl) (W := U) (fun _ => D.first)
  have R := D.options p (.inr rfl) (W := V) (fun _ => D.second)
  let h := profile p B
  let u := cell p (negs U)
  let v := cell p (negs V)
  have lu : u.mass = U.length := by simp [u,negs]
  have lv : v.mass = V.length := by simp [v,negs]
  have l := option_left h u
  have r := option_right h v
  have aux (paid : Bool) (i j : Nat)
      (a' : cnt P 1 ≤ boundMain h.a h.c h.b u paid+i)
      (b' : cnt P 2 ≤ boundMain h.a h.b h.c v paid+j) :
      cnt P 1 + H (B.length-U.length) + (cnt P 2 + H (B.length-V.length)) ≤
        pairPeak B.length (histScore h.a h.c h.b B.length (Green24.cutoff B.length h) paid) (histScore h.a h.b h.c B.length (Green24.cutoff B.length h) paid) + i+j := by
    have left := D.cutoff p (.inl rfl) (W := U) (fun _ => D.first)
    have right := D.cutoff p (.inr rfl) (W := V) (fun _ => D.second)
    have q := pair_ok (a := histScore h.a h.c h.b B.length (Green24.cutoff B.length h) paid+i)
      (b := histScore h.a h.b h.c B.length (Green24.cutoff B.length h) paid+j) (total_le B) crit (em a) (em b)
      (fun k => by rw [← lu]; exact histScore_le (by rw [lu]; exact k.1) (by rw [lu]; exact left k) a')
      (fun k => by rw [← lv]; exact histScore_le (by rw [lv]; exact k.1) (by rw [lv]; exact right k) b')
    unfold pairPeak at *
    omega
  obtain ⟨d,e⟩ := D.costs st p cp dp
  have s : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  unfold Budget
  have cross := opposite_le (profile p B)
  simp only [Profile.sameCap,Profile.paidCap,Profile.dCost] at d e
  rcases (Bool.or_eq_true _ _).mp ok with q|q
  · have z := aux false 0 0 (Nat.le_trans L.1 l.1) (Nat.le_trans R.1 r.1)
    have := D.internal st
    have t := (D.profile_caps p).1
    have eq : h.inner ≤ coarseInside h :=
      Nat.add_le_add (Nat.add_le_add (coarse_le rfl rfl rfl rfl _) (coarse_le rfl rfl rfl rfl _))
        (coarse_le rfl rfl rfl rfl _)
    unfold h at eq
    have cost := of_decide_eq_true q
    simp only [histCost,if_false,Bool.false_eq_true] at cost
    unfold h at z
    omega
  · have z := aux true (penalty P p 1 B U) (penalty P p 2 B V)
      (Nat.le_trans L.2 (Nat.add_le_add l.2 (Nat.le_refl _)))
      (Nat.le_trans R.2 (Nat.add_le_add r.2 (Nat.le_refl _)))
    have cost := of_decide_eq_true q
    simp only [histCost,if_true] at cost
    unfold h at z
    omega

theorem hist_rotate (a b c : Cell) (m n : Nat) (p : Bool) :
    histScore a b c m n p = histScore b c a m n p := by
  have eq : histSlot a b c p = histSlot b c a p := by
    funext u
    simp only [histSlot,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  have q : tailScore a b c m = tailScore b c a m := by
    funext u v
    unfold tailScore
    omega
  unfold histScore
  rw [eq,q]

theorem hist_gray (a b c : Cell) (m : Nat) :
    histOK m ⟨gray a,gray b,gray c⟩ = histOK m ⟨a,b,c⟩ := by
  have e (x y z : Cell) (n : Nat) (p : Bool) :
      histScore (gray x) (gray y) (gray z) m n p = histScore x y z m n p := by
    simp only [histScore,histSlot,gray,tailScore,Cell.mass,Cell.c,Nat.add_zero]
  have t : (Profile.mk (gray a) (gray b) (gray c)).sum.c=(Profile.mk a b c).sum.c := by
    simp only [gray,Profile.sum,Cell.c]; omega
  have u : cutoff m ⟨gray a,gray b,gray c⟩ = cutoff m ⟨a,b,c⟩ := by
    unfold cutoff
    split <;> split <;> first | rfl | (unfold Profile.full at *; simp only [gray,Cell.c,Nat.add_zero] at *; omega)
  simp only [histOK,histCost,coarseInside,t,u,e]
  simp only [Profile.sum,Profile.cSquares,Profile.dSquares,Profile.dot,gray,coarseSlot,Cell.mass,Cell.c,Nat.add_zero]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem histSwap₁ (a b c : Cell) (m : Nat) :
    histOK m ⟨a,b,c⟩ = histOK m ⟨b,a,c⟩ := by
  have eq (p : Bool) : histCost m ⟨a,b,c⟩ p = histCost m ⟨b,a,c⟩ p := by
    have u : cutoff m ⟨a,b,c⟩ = cutoff m ⟨b,a,c⟩ := by
      unfold cutoff
      split <;> split <;> first | rfl | (unfold Profile.full at *; dsimp only at *; omega)
    have s : (Profile.mk a b c).sum=(Profile.mk b a c).sum := by
      simp only [Profile.sum,Nat.add_comm,Nat.add_left_comm]
    simp only [histCost,coarseInside,s,u]
    rw [hist_rotate b a c,hist_rotate b c a,hist_rotate c a b,pair_swap]
    simp only [Profile.cSquares,Profile.dSquares,Profile.dot,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  simp only [histOK,eq]

theorem histSwap₂ (a b c : Cell) (m : Nat) :
    histOK m ⟨a,b,c⟩ = histOK m ⟨a,c,b⟩ := by
  have eq (p : Bool) : histCost m ⟨a,b,c⟩ p = histCost m ⟨a,c,b⟩ p := by
    have u : cutoff m ⟨a,b,c⟩ = cutoff m ⟨a,c,b⟩ := by
      unfold cutoff
      split <;> split <;> first | rfl | (unfold Profile.full at *; dsimp only at *; omega)
    have s : (Profile.mk a b c).sum=(Profile.mk a c b).sum := by
      simp only [Profile.sum,Nat.add_comm,Nat.add_left_comm]
    simp only [histCost,coarseInside,s,u]
    rw [pair_swap]
    simp only [Profile.cSquares,Profile.dSquares,Profile.dot,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
  simp only [histOK,eq]

def histRows (m : Nat) (a b c : Cell) :=
  let h := Profile.mk a b c
  if h.sum.d=0 ∨ h.sum.c<h.sum.d then true else histOK m h || comboRows m a b c

def histBatch (m i j : Nat) :=
  coarseRow i fun a => coarseRow j fun b => coarseRow (m-i-j) fun c =>
    if a.key ≤ b.key ∧ b.key ≤ c.key then histRows m a b c else true

def histScreen (m : Nat) := every m fun i => every (m-i) (histBatch m i)

theorem histRows_ok {m : Nat} {a b c : Cell}
    (q : histRows m (gray a) (gray b) (gray c) = true) :
    histOK m ⟨a,b,c⟩ = true ∨ jointCheck m ⟨a,b,c⟩ = true := by
  unfold histRows at q
  dsimp only at q
  split at q
  · rename_i h
    right
    apply combo_gray
    unfold comboRows
    dsimp only
    rw [if_pos h]
  rw [hist_gray] at q
  exact ((Bool.or_eq_true _ _).mp q).imp_right combo_gray

theorem hist_screen_ok {m : Nat} (proof : histScreen m = true)
    (h : Profile) (e : h.sum.mass = m) : histOK m h = true ∨ jointCheck m h = true := by
  have aux (a b c : Cell) (s : a.mass+b.mass+c.mass = m)
      (ab : (gray a).key ≤ (gray b).key) (bc : (gray b).key ≤ (gray c).key) : histOK m ⟨a,b,c⟩ = true ∨ jointCheck m ⟨a,b,c⟩ = true := by
    have t := every_ok proof (show a.mass ≤ m by omega)
    have v := every_ok t (show b.mass ≤ m-a.mass by omega)
    have q := coarseRow_ok v a rfl
    have r := coarseRow_ok q b rfl
    have z := coarseRow_ok r c (by omega)
    apply histRows_ok
    simpa only [if_pos (And.intro ab bc)] using z
  obtain ⟨a,b,c⟩ := h
  have s : a.mass+b.mass+c.mass=m := by
    simp only [Profile.sum,Cell.mass,Cell.c] at *
    omega
  rcases Nat.le_total (gray a).key (gray b).key with ab|ba
  · rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux a b c s ab bc
    rw [comboSwap₂,histSwap₂]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux a c b (by omega) ac cb
    rw [comboSwap₁,histSwap₁]; exact aux c a b (by omega) ca ab
  · rw [comboSwap₁,histSwap₁]
    rcases Nat.le_total (gray a).key (gray c).key with ac|ca
    · exact aux b a c (by omega) ba ac
    rw [comboSwap₂,histSwap₂]
    rcases Nat.le_total (gray b).key (gray c).key with bc|cb
    · exact aux b c a (by omega) bc ca
    rw [comboSwap₁,histSwap₁]; exact aux c b a (by omega) cb ba

theorem split_of_hist {m : Nat} (ne : m ≠ 7) (proof : histScreen m = true) : SplitStep m := by
  intro st B U V P D len split _ crit
  obtain ⟨p,nep,le⟩ := choose_parity split
  have hs := hist_screen_ok proof (profile p B) (by rw [profile_sum,cell_mass,len])
  rcases hs with hs|hs
  · have dp : 0 < (minor p B).length := Nat.pos_of_ne_zero nep
    have cp : 0 < (major p B).length := by rw [← cell_c]; omega
    rw [← len] at hs crit ⊢
    exact D.hist_ok (by rw [len]; exact st) p cp dp (crit.resolve_left (by omega)) hs
  unfold jointCheck at hs
  rw [if_neg (by rw [profile_sum]; omega)] at hs
  rcases (Bool.or_eq_true _ _).mp hs with t|t
  · unfold checked at t
    rw [if_neg (by rw [profile_sum]; omega)] at t
    exact tight_ok D st p len ne (crit.resolve_left ne) t
  have dp : 0 < (minor p B).length := Nat.pos_of_ne_zero nep
  have cp : 0 < (major p B).length := by rw [← cell_c]; omega
  rw [← len] at t crit ⊢
  exact D.testBoth_ok (by rw [len]; exact st) p cp dp (crit.resolve_left (by omega)) t

end Green24
