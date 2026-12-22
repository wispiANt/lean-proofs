module

public import EH26.Half86.GraphCert

/-! Soundness of the certificate check. -/

@[expose] public section
namespace Half.Graph
open EH25.Opt Erdos838.Core EH25.Opt.Log Half.Tr

/-- What a checked record means, with F = p·G. -/
structure Spec (r : Rec) (F : Nat) (T : Tr Lf) : Prop where
  good : Good r.len r.ones r.stage T
  size : T.size ≤ 2^r.bits
  up : ∀ j v : Nat, r.up[j]? = some v → Up (j+1) T ((v:Rat)/F)
  lo : Lo T ((r.lo:Rat)/F)

theorem quot_nonneg (x y : Nat) : 0 ≤ (x:Rat)/y := by
  by_cases h : y = 0
  · subst h
    rw [Rat.div_def, show ((0:Nat):Rat) = 0 from rfl, Rat.inv_zero, Rat.mul_zero]; exact Rat.le_refl
  · refine le_div (Rat.natCast_pos.mpr (by omega)) ?_
    rw [Rat.zero_mul]; exact Rat.natCast_nonneg

/-! ### Constant words -/

theorem run_spec {r : Rec} {F : Nat} (h : r.ones = 0 ∨ r.ones = r.len) (hl : r.lo = 0) :
    ∃ T, Spec r F T := by
  refine ⟨leaf ⟨fun t => if r.ones = 0 then 0 else min t r.len, 1⟩, ⟨trivial, ?_, rfl, ?_⟩,
    Nat.pow_pos (by decide), fun j v _ => leaf_up _ _ ?_, ?_⟩
  · intro x hx
    rw [Tr.leaves, List.mem_singleton] at hx; subst hx
    by_cases z : r.ones = 0
    · simp only [z]
      exact ⟨rfl, fun _ => Nat.le_refl _, fun _ => Nat.zero_le _, fun _ _ => rfl⟩
    · simp only [if_neg z]
      have h := h.resolve_left z
      exact ⟨Nat.zero_min _, fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
  · intro x hx
    rw [Tr.leaves, List.mem_singleton] at hx; subst hx
    show (0:Rat) < 1; decide
  · exact quot_nonneg _ _
  · rw [hl]
    have : ((0:Nat):Rat)/F = 0 := by rw [Rat.div_def]; exact Rat.zero_mul _
    rw [this]; exact leaf_lo _ rfl

/-! ### Lists of options -/

theorem sum_cast (f : Ent → Nat) : ∀ os : List Ent, ((sum f os : Nat):Rat) = total os fun o => (f o:Rat)
  | [] => rfl
  | o :: os => by rw [sum, Rat.natCast_add, sum_cast f os, total]

theorem sum_mem (f : Ent → Nat) : ∀ os : List Ent, ∀ o ∈ os, f o ≤ sum f os
  | [], o, h => by cases h
  | u :: os, o, h => by
    rw [sum]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := sum_mem f os o h; omega

/-- The option of an entry, for given trees of the children. -/
def opt (D : Nat) (τ : Nat → Tr Lf) (o : Ent) : Opt := ((o.q:Rat)/D, τ o.l, τ o.r)

section
variable {t : Tab} {i F D : Nat} {τ : Nat → Tr Lf} (hτ : ∀ c < i, Spec (t.get c) F (τ c)) {s d e a b : Nat}
include hτ

theorem scan_ok (hD : 0 < D) : ∀ (os : List Ent) (lo : Nat), scan t i s d e a b lo os = true →
    Fits s d e a lo (os.map (opt D τ)) ∧ ∀ o ∈ os, 0 < o.q ∧ o.l < i ∧ o.r < i ∧
      (τ o.l).size * (τ o.r).size ≤ 2^b
  | [], _, _ => ⟨trivial, fun o h => by cases h⟩
  | o :: os, lo, h => by
    simp only [scan, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨q0,li⟩,ri⟩,hd⟩,he⟩,hlo⟩,ha⟩,sl⟩,sr⟩,hb⟩,rest⟩ := h
    obtain ⟨f, m⟩ := scan_ok hD os _ rest
    have A := hτ _ li
    have B := hτ _ ri
    have gA := A.good
    have gB := B.good
    rw [hd] at gA
    rw [he] at gB
    refine ⟨⟨?_, _, _, hlo, ha, ⟨gA.wf.weaken sl, gA.path, gA.unit, gA.pos⟩,
      ⟨gB.wf.weaken sr, gB.path, gB.unit, gB.pos⟩, f⟩, ?_⟩
    · have hD' : (0:Rat) < D := Rat.natCast_pos.mpr hD
      show (0:Rat) < (o.q:Rat)/D
      refine (Rat.lt_div_iff hD').mpr ?_
      rw [Rat.zero_mul]; exact Rat.natCast_pos.mpr q0
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · refine ⟨q0,li,ri,Nat.le_trans (Nat.mul_le_mul A.size B.size) ?_⟩
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) hb
      · exact m u hu
end

theorem logs_ok {p D : Nat} (p0 : 0 < p) : ∀ os : List Ent, logs p D os = true → ∀ o ∈ os, 0 < o.q → o.q ≤ D →
    Below (fun n => atom n ((o.q:Rat)/D)) (fun _ => (o.v:Rat)*((o.q:Rat)/D)/p) ∧
      Below (fun _ => ((o.v-1 : Nat):Rat)*((o.q:Rat)/D)/p) (fun n => atom n ((o.q:Rat)/D))
  | [], _, o, ho => by cases ho
  | u :: os, h, o, ho => by
    simp only [logs, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp ho with rfl|ho
    · exact fun q0 hq => atom_bracket q0 hq p0 h.1.1 h.1.2
    · exact logs_ok p0 os h.2 o ho

/-! ### Rows of bounds -/

theorem axpy_get (q : Nat) : ∀ (l r acc : List Nat) (j v : Nat), (axpy q l r acc)[j]? = some v →
    ∃ x y c, l[j]? = some x ∧ r[j]? = some y ∧ acc[j]? = some c ∧ v = q*(x+y)+c
  | [], _, _, j, v, h => by simp [axpy] at h
  | _ :: _, [], _, j, v, h => by simp [axpy] at h
  | _ :: _, _ :: _, [], j, v, h => by simp [axpy] at h
  | x :: l, y :: r, c :: acc, j, v, h => by
    cases j with
    | zero =>
      simp only [axpy, List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨x,y,c,rfl,rfl,rfl,h.symm⟩
    | succ j =>
      simp only [axpy, List.getElem?_cons_succ] at h ⊢
      exact axpy_get q l r acc j v h

/-- Entry j of the row of record c, 0 if there is none. -/
def ent (t : Tab) (j c : Nat) : Nat := ((t.get c).up[j]?).getD 0

theorem rows_get (t : Tab) : ∀ (os : List Ent) (acc : List Nat) (j v : Nat), (rows t os acc)[j]? = some v →
    (∀ o ∈ os, (t.get o.l).up[j]? = some (ent t j o.l) ∧ (t.get o.r).up[j]? = some (ent t j o.r)) ∧
      ∃ c, acc[j]? = some c ∧ v = c + sum (fun o => o.q*(ent t j o.l + ent t j o.r)) os
  | [], acc, j, v, h => ⟨fun o ho => (by cases ho), v, h, rfl⟩
  | o :: os, acc, j, v, h => by
    obtain ⟨m, c, hc, e⟩ := rows_get t os _ j v h
    obtain ⟨x,y,c',hx,hy,hc',e'⟩ := axpy_get _ _ _ _ _ _ hc
    have ex : ent t j o.l = x := by unfold ent; rw [hx]; rfl
    have ey : ent t j o.r = y := by unfold ent; rw [hy]; rfl
    refine ⟨fun u hu => ?_, c', hc', ?_⟩
    · rcases List.mem_cons.mp hu with rfl|hu
      · rw [ex, ey]; exact ⟨hx,hy⟩
      · exact m u hu
    · rw [sum, ex, ey]; omega

theorem covers_get {D H s : Nat} : ∀ (m : Nat) (vs cs : List Nat), covers D H s m vs cs = true →
    ∀ j v : Nat, vs[j]? = some v → ∃ c, cs[j]? = some c ∧ c + (if s ≤ m+j then H else 0) ≤ D*v
  | _, [], _, _, j, v, h => by simp at h
  | _, _ :: _, [], h, _, _, _ => by simp [covers] at h
  | m, w :: vs, c :: cs, h, j, v, hv => by
    simp only [covers, Bool.and_eq_true, Nat.ble_eq] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv ⊢
      subst hv
      refine ⟨c, rfl, ?_⟩
      have := h.1
      by_cases q : s ≤ m
      · rw [Nat.add_zero, if_pos q]; rwa [Nat.ble_eq_true_of_le q] at this
      · rw [Nat.add_zero, if_neg q]
        rw [show Nat.ble s m = false from Bool.eq_false_iff.mpr (fun e => q (Nat.le_of_ble_eq_true e))] at this
        exact this
    | succ j =>
      simp only [List.getElem?_cons_succ] at hv ⊢
      obtain ⟨x, hx, e⟩ := covers_get (m+1) vs cs h.2 j v hv
      exact ⟨x, hx, by rwa [show m + (j+1) = m+1+j by omega]⟩

theorem zeros_get (l : List Nat) (j c : Nat) (h : (l.map fun _ => 0)[j]? = some c) : c = 0 := by
  rw [List.getElem?_map] at h
  cases e : l[j]? with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; exact (Option.some.inj h).symm

/-! ### One record -/

theorem rat_le_of_eq {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem recip (x : Rat) (h : x ≠ 0) : 1/x*x = 1 := Rat.div_mul_cancel h

theorem split_recip {D p G : Rat} (hD : D ≠ 0) (hp : p ≠ 0) (hG : G ≠ 0) :
    1/(p*G) = 1/p*(1/G) ∧ 1/(D*(p*G)) = 1/D*(1/p*(1/G)) := by
  have m : ∀ {a b : Rat}, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := fun ha hb h => by
    rcases Rat.mul_eq_zero.mp h with h|h
    · exact ha h
    · exact hb h
  have a := recip D hD
  have b := recip p hp
  have c := recip G hG
  have d := recip (p*G) (m hp hG)
  have e := recip (D*(p*G)) (m hD (m hp hG))
  generalize 1/D = D' at *
  generalize 1/p = p' at *
  generalize 1/G = G' at *
  generalize 1/(p*G) = x at *
  generalize 1/(D*(p*G)) = y at *
  constructor <;> grind

theorem summand {D p G : Rat} (hD : D ≠ 0) (hp : p ≠ 0) (hG : G ≠ 0) (q x y v : Rat) :
    q/D*(x/(p*G) + y/(p*G)) + v*(q/D)/p = (q*(x+y) + G*(q*v))*(1/(D*(p*G))) ∧
      q/D*(x/(p*G) + y/(p*G)) + 0 = (q*(x+y) + 0)*(1/(D*(p*G))) := by
  obtain ⟨e, f⟩ := split_recip hD hp hG
  have o : ∀ a b : Rat, a/b = a*(1/b) := fun a b => by rw [Rat.div_def, Rat.div_def, Rat.one_mul]
  have g := recip G hG
  rw [o q D, o x (p*G), o y (p*G), o (v*(q*(1/D))) p, e, f]
  generalize 1/D = D' at *
  generalize 1/p = p' at *
  generalize 1/G = G' at *
  constructor <;> grind

/-- x/(D·F) summands and the claim. -/
theorem scale_total (os : List Ent) (D F v : Nat) (hD : 0 < D) (hF : 0 < F) (f : Ent → Nat) :
    (total os fun o => (f o : Rat)*(1/((D:Rat)*F))) = (sum f os : Nat)*(1/((D:Rat)*F)) ∧
      ((D*v : Nat):Rat)*(1/((D:Rat)*F)) = (v:Rat)/F := by
  constructor
  · rw [total_right, sum_cast]
  · have a : (D:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hD)
    have b : (F:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hF)
    have c : (D:Rat)*F ≠ 0 := fun h => by
      rcases Rat.mul_eq_zero.mp h with h|h
      · exact a h
      · exact b h
    rw [Rat.natCast_mul]
    grind

theorem dec_spec {t : Tab} {i p G : Nat} (p0 : 0 < p) (G0 : 0 < G) {τ : Nat → Tr Lf}
    (hτ : ∀ c < i, Spec (t.get c) (p*G) (τ c)) {os : List Ent} (ne : os ≠ []) {D : Nat} (eD : sum (·.q) os = D)
    (s1 : 1 ≤ (t.get i).stage) (tl : (t.get i).time ≤ (t.get i).len) (hb : os.length ≤ (t.get i).bits)
    (hs : scan t i (t.get i).stage (t.get i).time ((t.get i).len - (t.get i).time) (t.get i).ones
      ((t.get i).bits - os.length) 0 os = true)
    (hl : logs p D os = true)
    (hc : covers D (sum (fun o => G*(o.q*o.v)) os) (t.get i).stage 1 (t.get i).up
      (rows t os ((t.get i).up.map fun _ => 0)) = true)
    (hw : D*(t.get i).lo ≤ sum (fun o => o.q*((t.get o.l).lo + (t.get o.r).lo + G*(o.v-1))) os) :
    ∃ T, Spec (t.get i) (p*G) T := by
  have F0 : 0 < p*G := Nat.mul_pos p0 G0
  have D0 : 0 < D := by
    cases os with
    | nil => exact absurd rfl ne
    | cons o os =>
      simp only [scan, Bool.and_eq_true, Nat.blt_eq] at hs
      have q0 : 0 < o.q := hs.1.1.1.1.1.1.1.1.1.1
      rw [← eD, sum]
      omega
  obtain ⟨fit, mem⟩ := scan_ok hτ D0 os 0 hs
  have qD : ∀ o ∈ os, o.q ≤ D := fun o ho => by rw [← eD]; exact sum_mem (·.q) os o ho
  have lg := fun o ho => logs_ok p0 os hl o ho (mem o ho).1 (qD o ho)
  have rD : (D:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr D0)
  have rp : (p:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr p0)
  have rG : (G:Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr G0)
  have one : (total os fun o => (opt D τ o).1) = 1 := by
    have e : (total os fun o => (opt D τ o).1) = total os fun o => (o.q:Rat)*(1/D) :=
      total_congr' _ _ _ fun o _ => by show (o.q:Rat)/D = _; grind
    rw [e, total_right, ← sum_cast, eD]; grind
  have ne' : os.map (opt D τ) ≠ [] := by simpa using ne
  have cg := comb_good _ 0 ne' s1 fit
  rw [show (t.get i).time + ((t.get i).len - (t.get i).time) = (t.get i).len by omega] at cg
  have one' : (total (os.map (opt D τ)) fun o => o.1) = 1 := by rw [total_map]; exact one
  refine ⟨comb (t.get i).stage (t.get i).time (os.map (opt D τ)),
    ⟨cg.1, cg.2.1, (comb_mass _ 0 fit).trans one', cg.2.2.1⟩, ?_, ?_, ?_⟩
  · have c := comb_size (s:=(t.get i).stage) (d:=(t.get i).time) (os.map (opt D τ)) ne'
      (2^((t.get i).bits - os.length)) (fun o ho => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
        exact (mem u hu).2.2.2)
    rw [List.length_map] at c
    refine Nat.le_trans c ?_
    have : 2^os.length*2^((t.get i).bits - os.length) = 2^(t.get i).bits := by
      rw [← Nat.pow_add]; exact congrArg _ (by omega)
    rw [← this]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
  · intro j v hv
    obtain ⟨c, hc1, hc2⟩ := covers_get _ _ _ hc j v hv
    obtain ⟨m, c0, hz, e⟩ := rows_get t os _ j c hc1
    rw [zeros_get _ _ _ hz, Nat.zero_add] at e
    have u := comb_up (opt D τ) ne s1 fit one (j+1) (fun o => (ent t j o.l:Rat)/((p*G : Nat):Rat))
      (fun o => (ent t j o.r:Rat)/((p*G : Nat):Rat)) (fun o => (o.v:Rat)*((o.q:Rat)/D)/p)
      (fun o ho => (hτ _ (mem o ho).2.1).up j _ (m o ho).1)
      (fun o ho => (hτ _ (mem o ho).2.2.1).up j _ (m o ho).2)
      (fun o ho => (lg o ho).1)
    refine Below.trans u (below fun n _ => ?_)
    let f : Ent → Nat := fun o => o.q*(ent t j o.l + ent t j o.r) + if (t.get i).stage ≤ j+1 then G*(o.q*o.v) else 0
    obtain ⟨g1, g2⟩ := scale_total os D (p*G) v D0 F0 f
    have le : sum f os ≤ D*v := by
      have : sum f os = sum (fun o => o.q*(ent t j o.l + ent t j o.r)) os +
          if (t.get i).stage ≤ 1+j then sum (fun o => G*(o.q*o.v)) os else 0 := by
        clear hs fit mem lg one cg one' u hl hc hc1 hc2 e g1 g2 ne ne' eD qD m hw hb
        by_cases q : (t.get i).stage ≤ j+1
        · simp only [f, if_pos q, if_pos (show (t.get i).stage ≤ 1+j by omega)]
          induction os with
          | nil => rfl
          | cons o os ih => simp only [sum, ih]; omega
        · simp only [f, if_neg q, if_neg (show ¬(t.get i).stage ≤ 1+j by omega), Nat.add_zero]
      rw [this, ← e]; exact hc2
    rw [← g2]
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) ?_)
    · rw [← g1]
      refine total_le _ _ _ fun o _ => ?_
      simp only [f, opt]
      by_cases q : (t.get i).stage ≤ j+1
      · simp only [if_pos q, Rat.natCast_add, Rat.natCast_mul]
        exact rat_le_of_eq (summand rD rp rG _ _ _ _).1
      · simp only [if_neg q, Rat.natCast_add, Rat.natCast_mul]
        exact rat_le_of_eq (summand rD rp rG _ _ _ 0).2
    · refine le_div (Rat.mul_pos (Rat.natCast_pos.mpr D0) (Rat.natCast_pos.mpr F0)) ?_
      rw [Rat.zero_mul]; decide
  · have u := comb_lo (opt D τ) ne s1 fit one (fun o => ((t.get o.l).lo:Rat)/((p*G : Nat):Rat))
      (fun o => ((t.get o.r).lo:Rat)/((p*G : Nat):Rat)) (fun o => ((o.v-1 : Nat):Rat)*((o.q:Rat)/D)/p)
      (fun o ho => (hτ _ (mem o ho).2.1).lo) (fun o ho => (hτ _ (mem o ho).2.2.1).lo)
      (fun o ho => (lg o ho).2)
    refine Below.trans (below fun n _ => ?_) u
    obtain ⟨g1, g2⟩ := scale_total os D (p*G) (t.get i).lo D0 F0
      (fun o => o.q*((t.get o.l).lo + (t.get o.r).lo + G*(o.v-1)))
    rw [← g2]
    refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hw) ?_) ?_
    · refine le_div (Rat.mul_pos (Rat.natCast_pos.mpr D0) (Rat.natCast_pos.mpr F0)) ?_
      rw [Rat.zero_mul]; decide
    · rw [← g1]
      refine total_le _ _ _ fun o _ => ?_
      simp only [opt, Rat.natCast_add, Rat.natCast_mul]
      have := (summand rD rp rG o.q (t.get o.l).lo (t.get o.r).lo ((o.v-1 : Nat):Rat)).1
      rw [this]
      exact rat_le_of_eq (congrArg (· * _) (by grind))

theorem rec_ok {t : Tab} {i p G : Nat} (p0 : 0 < p) (G0 : 0 < G) (h : okRec p G t i = true)
    (ih : ∀ c < i, ∃ T, Spec (t.get c) (p*G) T) : ∃ T, Spec (t.get i) (p*G) T := by
  unfold okRec at h
  split at h
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    exact run_spec h.1 h.2
  · next o os e =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨s1,tl⟩,hb⟩,hs⟩,hl⟩,hc⟩,hw⟩ := h
    have : ∀ c, ∃ T, c < i → Spec (t.get c) (p*G) T := by
      intro c
      by_cases q : c < i
      · obtain ⟨T, hT⟩ := ih c q
        exact ⟨T, fun _ => hT⟩
      · exact ⟨leaf ⟨fun _ => 0, 0⟩, fun z => absurd z q⟩
    obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice this
    exact dec_spec p0 G0 hτ (List.cons_ne_nil o os) rfl s1 tl hb hs hl hc hw

theorem spec_all {t : Tab} {n p G : Nat} (p0 : 0 < p) (G0 : 0 < G) (h : ∀ i < n, okRec p G t i = true)
    (i : Nat) (hi : i < n) : ∃ T, Spec (t.get i) (p*G) T := by
  induction i using Nat.strongRecOn with
  | ind i ih => exact rec_ok p0 G0 (h i hi) fun c hc => ih c hc (by omega)

/-! ### The certificate -/

theorem okFrom_mem {p G m : Nat} {t : Tab} : ∀ {c : Nat}, okFrom p G t m c = true → ∀ i, m ≤ i → i < m+c →
    okRec p G t i = true
  | 0, _, i, h1, h2 => by omega
  | c+1, h, i, h1, h2 => by
    simp only [okFrom, Bool.and_eq_true] at h
    by_cases q : i = m+c
    · rw [q]; exact h.1
    · exact okFrom_mem h.2 i h1 (by omega)

/-- All records below m pass. -/
def Cert.Upto (c : Cert) (m : Nat) : Prop := ∀ i < m, okRec c.prec c.gain c.tab i = true

theorem Cert.upto_zero (c : Cert) : c.Upto 0 := fun i h => absurd h (Nat.not_lt_zero i)

/-- Parts checked in separate theorems can be put together. -/
theorem Cert.Upto.next {c : Cert} {m : Nat} (h : c.Upto m) {l : Nat} (p : c.part m l = true) : c.Upto (m+l) := by
  intro i hi
  by_cases q : i < m
  · exact h i q
  · exact okFrom_mem p i (by omega) hi

theorem under_get {R : Nat} : ∀ (m : Nat) (vs : List Nat), under R m vs = true → ∀ j v : Nat, vs[j]? = some v → v < R*(m+j)
  | _, [], _, j, v, h => by simp at h
  | m, w :: vs, h, j, v, hv => by
    simp only [under, Bool.and_eq_true, Nat.blt_eq] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv; exact h.1
    | succ j =>
      rw [show m + (j+1) = m+1+j by omega]
      exact under_get (m+1) vs h.2 j v (by simpa using hv)

/-- Finitely many eventual bounds hold from a common index on. -/
theorem common {P : Nat → Nat → Prop} : ∀ k : Nat, (∀ j < k, ∃ N, ∀ n ≥ N, P j n) →
    ∃ N, ∀ n ≥ N, ∀ j < k, P j n
  | 0, _ => ⟨0, fun _ _ j h => by omega⟩
  | k+1, h => by
    obtain ⟨N, a⟩ := common k fun j hj => h j (by omega)
    obtain ⟨M, b⟩ := h k (by omega)
    refine ⟨max N M, fun n hn j hj => ?_⟩
    by_cases q : j = k
    · rw [q]; exact b n (by omega)
    · exact a n (by omega) j (by omega)

/-- **Finite graph certificates.** All records pass and the final inequality
holds, so the leading coefficient is at most yn/yd. -/
theorem bound_of_graph (c : Cert) (all : c.Upto c.n) (hf : c.fin = true) :
    EH26.Cofinal.Bound EH26.Flat82.FlatFamily ((c.yn:Rat)/c.yd) := by
  simp only [Cert.fin, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk,hn⟩,p0⟩,G0⟩,yn0⟩,yd0⟩,sk⟩,hb⟩,ul⟩,hu⟩,l1⟩,fin⟩ := hf
  obtain ⟨T, S⟩ := spec_all p0 G0 all (c.n-1) (by omega)
  generalize c.tab.get (c.n-1) = r at *
  have F0 : (0:Rat) < ((c.prec*c.gain : Nat):Rat) := Rat.natCast_pos.mpr (Nat.mul_pos p0 G0)
  generalize c.prec*c.gain = F at *
  have yd' : (0:Rat) < c.yd := Rat.natCast_pos.mpr yd0
  have yn' : (0:Rat) < c.yn := Rat.natCast_pos.mpr yn0
  have half : ∀ {x y : Nat}, x < y → ∃ z : Rat, 0 < z ∧ (x:Rat)/F + z ≤ (y:Rat)/F := by
    intro x y h
    refine ⟨1/F, (Rat.lt_div_iff F0).mpr (by rw [Rat.zero_mul]; decide), ?_⟩
    have h := Rat.natCast_le_natCast.mpr (show x+1 ≤ y from h)
    rw [Rat.natCast_add] at h
    refine le_div F0 ?_
    have a := Rat.div_mul_cancel (a:=(x:Rat)) (Rat.ne_of_gt F0)
    have b := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt F0)
    rw [Rat.add_mul, a, b]; exact h
  refine bound_of_tree hk S.good sk ?_ (ρ:=(c.rho:Rat)/F) (s:=((r.lo-1 : Nat):Rat)/F)
    (s':=((r.lo-1 : Nat):Rat)/F + 1/(2*F)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := S.size
    have q : 2^r.bits ≤ cap c.k := Nat.pow_le_pow_right (by decide) hb
    have := T.size_pos
    omega
  · exact quot_nonneg _ _
  · refine (Rat.lt_div_iff F0).mpr ?_
    rw [Rat.zero_mul]; exact Rat.natCast_pos.mpr (by omega)
  · have : (0:Rat) < 1/(2*F) := (Rat.lt_div_iff (by grind)).mpr (by rw [Rat.zero_mul]; decide)
    grind
  · refine (Rat.lt_div_iff yd').mpr ?_
    rwa [Rat.zero_mul]
  · have q := common c.k (P:=fun j n => 1 ≤ j → E 0 T n - E j T n ≤ (c.rho:Rat)/F*j) (by
      intro j hj
      by_cases j0 : j = 0
      · exact ⟨0, fun _ _ h => by omega⟩
      · obtain ⟨v, hv⟩ : ∃ v, r.up[j-1]? = some v := ⟨r.up[j-1]'(by omega), List.getElem?_eq_getElem _⟩
        have lt := under_get 1 _ hu (j-1) v hv
        rw [show 1+(j-1) = j by omega] at lt
        have u := S.up (j-1) v hv
        rw [show j-1+1 = j by omega] at u
        obtain ⟨z, z0, zl⟩ := half lt
        obtain ⟨N, hN⟩ := Below.eventual u z0
        refine ⟨N, fun n hn _ => Rat.le_trans (hN n hn) (Rat.le_trans zl ?_)⟩
        rw [Rat.natCast_mul]
        have : (c.rho:Rat)*(j:Rat)/F = (c.rho:Rat)/F*j := by grind
        rw [this]; exact Rat.le_refl)
    obtain ⟨N, hN⟩ := q
    exact ⟨N, fun n hn j hj j1 => hN n hn j hj j1⟩
  · have z0 : (0:Rat) < 1/(2*F) := (Rat.lt_div_iff (by grind)).mpr (by rw [Rat.zero_mul]; decide)
    obtain ⟨N, hN⟩ := Below.eventual S.lo z0
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    have e : ((r.lo-1 : Nat):Rat) + 1 = r.lo := by
      have := Rat.natCast_add (r.lo-1) 1
      rw [show r.lo - 1 + 1 = r.lo by omega] at this
      exact this.symm
    have f : (r.lo:Rat)/F = ((r.lo-1 : Nat):Rat)/F + 1/(2*F) + 1/(2*F) := by
      rw [← e]
      have := Rat.ne_of_gt F0
      grind
    rw [f] at h
    grind
  · have q := Rat.natCast_lt_natCast.mpr fin
    simp only [Rat.natCast_mul, cast_pow] at q
    have FF : (0:Rat) < (F:Rat)^2*c.yd := by
      rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]
      exact Rat.mul_pos (Rat.mul_pos F0 F0) yd'
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt FF)
    have a := Rat.ne_of_gt F0
    have b := Rat.ne_of_gt yd'
    have e1 : (c.rho:Rat)/F*r.len*((F:Rat)^2*c.yd) = (c.rho:Rat)*r.len*F*c.yd := by grind
    have e2 : (c.yn:Rat)/c.yd*(((r.lo-1 : Nat):Rat)/F)^2*((F:Rat)^2*c.yd) = (c.yn:Rat)*((r.lo-1 : Nat):Rat)^2 := by
      have x := Rat.div_mul_cancel (a:=((r.lo-1 : Nat):Rat)) a
      have y := Rat.div_mul_cancel (a:=(c.yn:Rat)) b
      generalize ((r.lo-1 : Nat):Rat)/F = w at *
      generalize (c.yn:Rat)/c.yd = z at *
      rw [← x, ← y]; grind
    rw [e1, e2]; exact q

/-- The leading coefficient of Erdős–Hammer #838 is at most yn/yd. -/
theorem coefficient_of_graph (c : Cert) (all : c.Upto c.n)
    (hf : c.fin = true) :
    EH26.Joint.coefficient ≤ EH26.Sweep.Scalar.Field.Uni.R.rat ((c.yn:Rat)/c.yd) :=
  EH26.Flat82.upper_bound (bound_of_graph c all hf)

end Half.Graph
