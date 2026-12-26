module

public import KSConcentration
public import KSRectLimit
public import KSSelect

@[expose] public section

/-! Aggregate the finite and limiting estimates, keeping the radius used
for the good rows independent of the depth used to squeeze the Hall gap. -/
namespace KSAssembly
open Finset KS KSAttachment KSRandom KSScalar KSLocal KSRect Filter Topology
noncomputable section

abbrev Rel (n : ℕ) := Fin n → Fin n → Prop
abbrev Event := ∀ n, Rel n → Prop
def Cost (c z : ℝ) (P : Event) : Prop :=
  ∀ᶠ n : ℕ in atTop, mass (c/n) (fun s : Board n => ¬ P n (net s)) ≤ z

variable {c z z' δ ε η : ℝ} {P Q : Event}

theorem Cost.flip (h : Cost c z P) : Cost c z (fun n E => P n (rev E)) := by
  unfold Cost at *
  filter_upwards [h] with n hn
  rw [KSRandom.transpose (c/n) (fun E : Rel n => ¬ P n E)]
  exact hn

theorem Cost.both (hc : 0 ≤ c) (a : Cost c z P) (b : Cost c z' Q) :
    Cost c (z+z') (fun n E => P n E ∧ Q n E) := by
  unfold Cost at *
  filter_upwards [valid hc,a,b] with n hn ha hb
  refine le_trans (cover hn.2.1 hn.2.2.le (B := fun s => ¬ P n (net s))
    ({()} : Finset Unit) (fun _ s => ¬ Q n (net s)) ?_) ?_
  · intro s h
    by_cases g : P n (net s)
    · exact .inr ⟨(),by simp,fun t => h ⟨g,t⟩⟩
    exact .inl g
  rw [sum_singleton]
  exact add_le_add ha hb

theorem Cost.weaken (hc : 0 ≤ c) (a : Cost c z P)
    (h : ∀ n : ℕ, 0 < (n:ℝ) → ∀ E, P n E → Q n E) : Cost c z Q := by
  unfold Cost at *
  filter_upwards [valid hc,a] with n hn ha
  exact (mass_mono hn.2.1 hn.2.2.le fun s => mt (h n hn.1 (net s))).trans ha

def ColOK (c η : ℝ) : Event := fun n E =>
  |((D (rev E)).card : ℝ)/n - g c ((D E).card/n)| ≤ η
def TouchOK (c η : ℝ) : Event := fun n E =>
  |((nbr E (D E)).card : ℝ)/n -
    (1-(1+c*((D E).card/n))*g c ((D E).card/n))| ≤ η

theorem colOK (hc : 0 ≤ c) (he : 0 < η) (hz : 0 < z) : Cost c z (ColOK c η) := by
  unfold Cost ColOK
  simp only [not_le]
  exact cols_tail hc he hz

theorem touchOK (hc : 0 ≤ c) (he : 0 < η) (hz : 0 < z) : Cost c z (TouchOK c η) := by
  unfold Cost TouchOK
  simp only [not_le]
  exact touched_tail hc he hz

def Enough (c η : ℝ) (t : ℕ) : Event := fun n E =>
  seq c (t+1)-η ≤ ((senders E t).card:ℝ)/n
def FewHits (c η : ℝ) (t : ℕ) : Event := fun n E =>
  ((doubleHits E (t+1)).card:ℝ)/n ≤ 1-(1+c*seq c (t+1))*g c (seq c (t+1))+η
def Many (c δ : ℝ) (K t : ℕ) : Event := fun n E =>
  (alpha c - δ)*n ≤ (good E K t).card

theorem message_ratio {n : ℕ} (hn : 0 < (n:ℝ)) (E : Rel n) (u : ℕ) :
    ((senders E u).card:ℝ)/n - (doubleHits E (u+1)).card/n ≤
    ((D E).card:ℝ)/n - (nbr E (D E)).card/n := by
  have h := message_bound E u
  have a := deficit E
  rw [← sub_div,← sub_div,div_le_div_iff_of_pos_right hn]
  have ht : ((senders E u).card:ℝ) + (nbr E (D E)).card ≤ (D E).card + ((doubleHits E (u+1)).card:ℝ) := by
    exact_mod_cast (show (senders E u).card + (nbr E (D E)).card ≤
      (D E).card + (doubleHits E (u+1)).card by omega)
  linarith

theorem ratio_mem {n : ℕ} (hn : 0 < (n:ℝ)) (S : Finset (Fin n)) :
    (S.card:ℝ)/n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast (card_le_univ S).trans (Fintype.card_fin n).le)⟩

/-- The events determining the orientation without any reference to a core. -/
def Oriented (c δ ε : ℝ) (u : ℕ) : Event := fun n E =>
  (beta c - δ)*n ≤ (D (rev E)).card ∧
  ((D E).card:ℝ) - (senders E u).card ≤ ε*n

def OnOneSide (P : Event) : Event := fun n E => P n E ∨ P n (rev E)

theorem choose_orientation (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (hd : 0 < δ) (he : 0 < ε) :
    ∃ η > 0, ∃ u : ℕ, ∀ z > 0, Cost c z (Enough c η u) → Cost c z (FewHits c η u) →
      Cost c (6*z) (OnOneSide (Oriented c δ ε u)) := by
  obtain ⟨η,hη,u,sel⟩ := touched_selection hc hne (sub_lt_self _ hd) (sub_lt_self _ hd) he
  refine ⟨η,hη,u,?_⟩
  intro b hb en few
  have a := colOK hc.le hη hb
  have all := Cost.both hc.le (Cost.both hc.le (Cost.both hc.le a a.flip)
    (touchOK hc.le hη hb)) (Cost.both hc.le (Cost.both hc.le en en.flip) few)
  rw [show 6*b = b+b+b+(b+b+b) by ring]
  refine Cost.weaken hc.le all ?_
  rintro n hn E ⟨⟨⟨y,x⟩,w⟩,⟨⟨hu,hv⟩,hi⟩⟩
  have pick := sel u le_rfl _ (ratio_mem hn (D E)) _ (ratio_mem hn (D (rev E)))
    _ _ _ _ x y w (message_ratio hn E u) hi hu hv
  have side (F : Rel n) (b : beta c - δ ≤ ((D (rev F)).card:ℝ)/n)
      (g : ((D F).card:ℝ)/n ≤ ((senders F u).card:ℝ)/n + ε) :
      Oriented c δ ε u n F := by
    refine ⟨(le_div_iff₀ hn).mp b,?_⟩
    rw [← div_le_iff₀ hn,sub_div]
    linarith
  exact pick.2.2.imp (fun r => side E r.1 r.2) (fun r => side (rev E) r.1 r.2)

def Exact : Event := fun n E => nu E = n - max (iso E) (iso (rev E))

theorem cost_exact (hc : 0 ≤ c) (hz : 0 < z)
    (hd : 0 < δ) (rate : ratio c δ < 1)
    {K t u : ℕ} (se : Small c δ ε (volume K (2*t+1)))
    (many : Cost c z (Many c δ K t))
    (orient : Cost c (6*z) (OnOneSide (Oriented c δ ε u))) :
    Cost c (10*z) Exact := by
  let safe : Event := fun n E => ¬ rare c δ ε n K t E
  have no : Cost c z safe := by
    unfold Cost safe
    simp only [not_not]
    exact (rare_tendsto hc hd rate se).eventually (ge_mem_nhds hz)
  have all := Cost.both hc (Cost.both hc many many.flip)
    (Cost.both hc orient (Cost.both hc no no.flip))
  rw [show 10*z = z+z+(6*z+(z+z)) by ring]
  refine Cost.weaken hc all ?_
  rintro n _ E ⟨⟨l,r⟩,o,a,b⟩
  by_contra fail
  have fail' := failure_rare (u := u) (c := c) (δ := δ) (ε := ε) (K := K) (t := t)
    (E := E) (Fintype.card_fin n) fail (o.imp (fun x => ⟨l,x⟩) (fun x => ⟨r,x⟩))
  exact fail'.elim a b

/-- Two local limit estimates needed by the global reduction. -/
def GoodLaw (c : ℝ) := ∀ t : ℕ, ∀ η > (0:ℝ), ∀ z > (0:ℝ),
    ∀ᶠ K : ℕ in atTop, Cost c z
      (fun n E => seq c (t+1)-η ≤ ((good E K t).card:ℝ)/n)

def HitLaw (c : ℝ) := ∀ t : ℕ, ∀ η > (0:ℝ), ∀ z > (0:ℝ),
    Cost c z (FewHits c η t)

theorem cost_target (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (gl : GoodLaw c) (hl : HitLaw c) (hz : 0 < z) : Cost c z Exact := by
  have hz' := show 0 < z/10 by positivity
  obtain ⟨δ,hd,rate⟩ := choose_delta hc hne
  obtain ⟨a,ha,t,ht⟩ := coarse_senders hc (sub_lt_self (alpha c) hd)
  obtain ⟨K,hK⟩ := (gl t a ha (z/10) hz').exists
  have many : Cost c (z/10) (Many c δ K t) :=
    Cost.weaken hc.le hK fun n hn _ g => (le_div_iff₀ hn).mp ((ht t le_rfl).trans g)
  obtain ⟨ε,se⟩ := choose_eps c hd (volume K (2*t+1))
  obtain ⟨η,he,u,sel⟩ := choose_orientation hc hne hd se.pos
  obtain ⟨J,hJ⟩ := (gl u η he (z/10) hz').exists
  have en : Cost c (z/10) (Enough c η u) := by
    refine Cost.weaken hc.le hJ ?_
    classical
    intro n hn E x
    exact x.trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) hn.le)
  have r := cost_exact hc.le hz' hd rate se many (sel _ hz' en (hl u η he _ hz'))
  rwa [show 10*(z/10) = z by ring] at r

theorem mass_compl {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (A : Finset V → Prop) :
    mass p (fun s => ¬A s) = 1 - mass p A := by
  rw [← avg_ind,← avg_ind,← avg_const (V := V) p 1,← avg_sub]
  apply avg_congr
  intro s
  by_cases h : A s <;> simp [ind,h]

theorem finish (hc : 0 < c) (hne : c ≠ Real.exp 1)
    (gl : GoodLaw c) (hl : HitLaw c) :
    Tendsto (fun n : ℕ => mass (c/n) (fun s : Board n => Exact n (net s))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have half := half_pos hε
  have low := cost_target hc hne gl hl half
  unfold Cost at low
  filter_upwards [low,valid hc.le] with n l hn
  rw [mass_compl] at l
  have upper : mass (c/n) (fun s : Board n => Exact n (net s)) ≤ 1 := by
    rw [← avg_ind]
    exact (avg_mono hn.2.1 hn.2.2.le (g := fun _ => 1)
      (fun s => (ind_bounds _).2)).trans (avg_const _ _).le
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem empty_exact (n : ℕ) : Exact n (net (∅ : Board n)) := by
  let E := net (∅ : Board n)
  have term : Terminal E := fun _ _ h => (notMem_empty _ h.1)
  have canon := canonical (Peels.refl E) term
  have l : live E = ∅ := by ext; simp [E,net]
  change nu E = _
  have ex := (exact_iff E rfl).mpr (Or.inl (show nu (core E) = (live (core E)).card by
    rw [← canon.1]
    exact Nat.le_antisymm (live_bound E) (by simp [l])))
  simpa only [Fintype.card_fin] using ex

theorem zero_case (n : ℕ) : mass (0 / (n:ℝ)) (fun s : Board n => Exact n (net s)) = 1 := by
  rw [zero_div]
  have empty (s : Board n) : weight 0 s = 0 ∨ s = ∅ := by
    by_cases h : s = ∅
    · exact .inr h
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp h
    exact .inl (by rw [weight,prod_eq_zero hx (by rfl),zero_mul])
  rw [← avg_ind]
  refine Eq.trans ?_ (avg_const (V := Fin n × Fin n) 0 1)
  unfold avg
  apply sum_congr rfl
  intro s _
  rcases empty s with h | rfl
  · rw [h,zero_mul,zero_mul]
  · simp only [ind_yes (empty_exact n)]

#print axioms finish
#print axioms zero_case
end
end KSAssembly
