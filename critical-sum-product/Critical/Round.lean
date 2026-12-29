module
public import Critical.Balance
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open EF Finset Real Filter Topology Critical.Tree MeasureTheory
namespace Critical.Cert
variable {r k t : ℕ} {p : Fin r → ℝ} {ε η c γ s : ℝ} {X : Cells r k}

def floorMass (r : ℕ) : ℝ := (1/2:ℝ)^(r+1)
def distance (p : Fin r → ℝ) (ε : ℝ) (X : Cells r k) :=
  ∑ i, deviation (1-p i) ε (X i)

def Rounding (p : Fin r → ℝ) (ε η δ : ℝ) : Prop :=
  ∀ {t k : ℕ} {P : Data r}, Admissible p t P → floorMass r ≤ root P →
    ∀ R, Hits t (fun i => mid ε η (P k i)) R →
    root P + δ*distance p ε (P k) - cost p R ≤ Mn p t k

theorem uniform_round (hr : 3 ≤ r) (hs : s ∈ Set.Ioo (1:ℝ) 2) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ p : Fin r → ℝ, Parameters p →
      (∀ i j, i ≠ j → Good (1-p i) (1-p j) s) → ∃ η : ℝ, 0 < η ∧ Rounding p ε η δ := by
  let c := 1/(((r-1 : ℕ):ℝ)^s)
  let γ := s/2
  have hc : 0 < c := by
    have : 0 < r-1 := by omega
    unfold c; positivity
  have hg : γ ∈ Set.Ioo (0:ℝ) 1 := by unfold γ; constructor <;> linarith [hs.1,hs.2]
  let m := floorMass r
  let B := (m/2)^(r-1)
  let δ := m^(r-1)/2
  have hm : 0 < m := by unfold m floorMass; positivity
  have hb : 0 < B := by unfold B; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have du : δ ≤ 1 := by
    have u : m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold δ
    linarith [pow_le_one₀ hm.le u (n := r-1)]
  obtain ⟨ε,he,em,eb,ed⟩ := choose_cut (r := r) (by omega) hm hb hd hc hg.2
  refine ⟨ε,δ,he,hd,fun p hp good => ?_⟩
  let f := fun i => (ε^(1/(1-p i)))^(r-1)
  obtain ⟨i₀,_,a₀⟩ := exists_min_image univ f ⟨⟨0,by omega⟩,mem_univ _⟩
  refine ⟨f i₀,by unfold f; positivity,?_⟩
  intro t k P h z R u
  let a := fun i => P 0 i ∅
  let b := fun i => μ (1-p i) (big ε (P k i))
  let l := fun i => smallMass (1-p i) ε (P k i)
  let e := fun i => deficitMass (1-p i) ε (P k i)
  have hx (i A) : P k i A ∈ Set.Icc (0:ℝ) 1 := ⟨h.cube.1 _ _ _,h.cube.2 _ _ _⟩
  have data (i) : 0 ≤ l i ∧ l i ≤ ε ∧ 0 ≤ e i ∧ b i+l i ≤ 1 ∧
      a i = b i+l i-e i ∧ deviation (1-p i) ε (P k i) = l i+e i := by
    have y := mass_data (hp.omit i) he (hx i)
    simp only [sub_sub_cancel] at y
    unfold a
    rw [h.law.base k]
    exact y
  have al (i) : m ≤ a i := z.trans (prod_coord (x := a) (fun j => h.cube.1 _ _ _)
    (fun j => h.cube.2 _ _ _) i)
  have bl (i) : m/2 ≤ b i := by
    obtain ⟨_,a',b',_,c',_⟩ := data i
    linarith [al i]
  have en (i) := (data i).2.2.1
  have ln (i) := (data i).1
  have tel := telescope hm.le al (fun i => (mass_mem (hp.omit i) _).1) ln en
    (fun i => (data i).2.2.2.1) (fun i => (data i).2.2.2.2.1)
  let F := Mn p t k + cost p R - ∏ i, b i
  have hf : 0 ≤ F := sub_nonneg.mpr (remove_cover hp he (fun i => a₀ i (mem_univ _))
    (fun A v i => section_reverse hp h v i) u)
  have cn : 0 ≤ cost p R := sum_nonneg fun i _ => (mass_mem (hp.omit i) _).1
  have g (i) : B*(l i/ε) ≤ F + (∑ j, e j)/(c*ε^γ) := by
    refine (averaged (c := c) hp (by positivity) he hc hg (fun A v j => expand hp hs good h v j) hx bl i).trans
      (add_le_add ?_ le_rfl)
    change Mn p t k - (∏ j, b j) ≤ F
    unfold F
    linarith
  have y := sum_le_sum (s := univ) fun i _ => g i
  rw [← mul_sum,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at y
  have d := balance hb (by positivity) he eb ed hf (sum_nonneg fun j _ => en j) y
  have eq : distance p ε (P k) = (∑ i, l i)+(∑ i, e i) := by
    unfold distance
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (data i).2.2.2.2.2
  rw [eq]
  change (∏ i, a i) + _ - _ ≤ _
  unfold F δ at d
  have q := mul_le_of_le_one_left (sum_nonneg (s := univ) fun i _ => ln i) du
  unfold δ at q ⊢
  linarith only [tel,d,q]

theorem round_small (hp : Parameters p) (hr : 3 ≤ r) :
    ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ Rounding p ε η δ := by
  obtain ⟨s,hs,g⟩ := good_exists hp hr
  obtain ⟨ε,δ,a,b,w⟩ := uniform_round hr hs
  obtain ⟨η,d,f⟩ := w p hp g
  exact ⟨ε,η,δ,a,d,b,f⟩

def Witness (t : ℕ) (ε η : ℝ) (X : Cells r k) : Prop :=
  ∃ A : Fin r → PointSet k, k-(univ.biUnion A).card < t ∧ ∀ i, X i (A i) ∈ Set.Icc ε (1-η)

theorem strictly_better (hp : Parameters p) {δ : ℝ} (hd : 0 < δ) (g : Rounding p ε η δ)
    {P : Data r} (h : Admissible p t P) (l : floorMass r ≤ root P)
    (v : ¬ ∃ A : Fin r → PointSet k, k-(univ.biUnion A).card < t ∧
      ∀ i, A i ∈ mid ε η (P k i)) : Binary P k ∨ root P < Mn p t k := by
  have a := g h l (fun _ => (∅ : Family k))
    ⟨fun _ => empty_subset _,fun A b u => (v ⟨A,b,u⟩).elim⟩
  simp [cost,μ] at a
  by_cases b : Binary P k
  · exact Or.inl b
  right
  unfold Binary at b
  push Not at b
  obtain ⟨i,A,e,f⟩ := b
  have w (j) (B : PointSet k) : 0 < atomMass (1-p j) B := wt_pos (hp.omit j) _ _
  have d : 0 < distance p ε (P k) := by
    refine sum_pos' (fun j _ => sum_nonneg fun B _ => mul_nonneg (w j B).le (abs_nonneg _))
      ⟨i,mem_univ _,sum_pos' (fun B _ => mul_nonneg (w i B).le (abs_nonneg _))
        ⟨A,mem_univ _,mul_pos (w i A) (abs_pos.mpr (sub_ne_zero.mpr ?_))⟩⟩
    split <;> assumption
  exact (lt_add_of_pos_right _ (mul_pos hd d)).trans_le a

theorem maximizer_witness (hp : Parameters p) {δ : ℝ} (hd : 0 < δ) (g : Rounding p ε η δ)
    {P : Data r} (h : Admissible p t P) (e : root P = M p t) (n : ¬ Binary P k) :
    Witness t ε η (P k) := by
  have a := (gaussian_le_G (c := fun _ => 0) (by simp) p).trans (G_le_M hp t)
  simp only [gaussian,normalMass,zero_div,Phi_half,prod_const,card_univ,Fintype.card_fin] at a
  have l : floorMass r ≤ root P := by
    rw [e,floorMass,pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num : (1:ℝ)/2 ≤ 1)).trans a
  by_contra v
  apply (not_lt.mpr ((Mn_le_M hp t k).trans e.ge))
  refine (strictly_better hp hd g h l ?_).resolve_left n
  rintro ⟨A,b,w⟩
  exact v ⟨A,b,fun i => ⟨((big_mem _ _).mp (mem_filter.mp (w i)).1).le,(mem_filter.mp (w i)).2⟩⟩
end Critical.Cert
