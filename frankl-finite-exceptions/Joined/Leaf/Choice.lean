module

public import Joined.Leaf.Inclusion
public import Joined.NodeDesignAvailable

@[expose] public section

/-! The designs of 33.3: for the full, the marked and the uniform choice there is a fitting
sorted design whose inclusion probabilities are those of `Long/Shift.lean`. -/

open Finset Filter Window WindowTree WindowRanks WindowShort WindowLong Window.Pairs LastTools
open scoped Topology BigOperators Pointwise

namespace WindowMean

/-- Inclusion probabilities for `e` marked holes, `f` marked repeats and weights `w`. -/
noncomputable def designInclusion {a : Parameters} (b : Split a) (z e f : ℕ) (w : Fin a.n → ℝ)
    (x : Fin a.n) : ℝ :=
  if x ∈ initialSegment a.n b.m then
    markedPart (initialSegment a.n b.m) w (holes a z) e b.m x
  else markedPart (initialSegment a.n b.m)ᶜ w (repeats a z) f b.N x

/-- For floor `β` there is a design with the row mean `shift`. -/
def HasDesigns (s : Sequence) (K : ℕ → ℕ) (p : (i : ℕ) → PrecisionScore (s.params i).n)
    (β : ℝ) (shift : ℕ → ℕ → ℝ) : Prop :=
  ∀ Q : ℕ, 12000 < Q → ∀ᶠ i in atTop,
    let b := Split.pure (s.params i) (K i)
    ∀ X : Parts b, ∑ x ∈ initialSegment (s.params i).n b.m, (p i).coeff x = 0 →
      ∑ x ∈ (initialSegment (s.params i).n b.m)ᶜ, (p i).coeff x = 0 →
    ∃ (D : Design b) (q : Fin (s.params i).n → ℝ),
      D.Fits (rootOffset Q (s.params i).r) (p i).scale β (p i).coeff X.φ X.ψ ∧ D.Sorted ∧
      (D.slots:ℤ) = (s.params i).u+(s.params i).t-rootOffset Q (s.params i).r ∧
      D.Includes X (p i).coeff q ∧
      shift Q i = rowMean b (rootOffset Q (s.params i).r) (p i).coeff q

theorem markedPart_map {α γ : Type*} [DecidableEq α] [DecidableEq γ] (φ : α ↪ γ) (I : Finset α)
    (w : γ → ℝ) (h k m : ℕ) (y : α) :
    markedPart (I.map φ) w h k m (φ y) = markedPart I (fun x => w (φ x)) h k m y := by
  unfold markedPart; rw [wincl_map]

theorem markedPart_all {α : Type*} [DecidableEq α] (I : Finset α) (w : α → ℝ) (h m : ℕ) (x : α) :
    markedPart I w h h m x = wincl I w h {x} := by simp [markedPart]

theorem markedPart_none {α : Type*} [DecidableEq α] (I : Finset α) (w : α → ℝ) (h m : ℕ) (x : α) :
    markedPart I w h 0 m x = h/m := by
  have : wincl I w 0 {x} = 0 := by simp [wincl,wmean]
  simp [markedPart,this]

theorem repeats_eq {a : Parameters} {z v : ℕ} (h : (v:ℤ) = a.u+a.t-z) : repeats a z = v := by
  unfold repeats; omega

theorem le_slots {a : Parameters} {z v k : ℕ} (h : (v:ℤ) = a.u+a.t-z) (hu : 0 ≤ a.u)
    (hk : k+z ≤ a.t) : k ≤ v := by omega

/-- One index: the design with given numbers of marks and given weights. -/
theorem design_of_marks {a : Parameters} {b : Split a} (X : Parts b) {z e f u : ℕ} {S β : ℝ}
    {c w : Fin a.n → ℝ} (A : Row b.m) (label : Fin u ↪ Fin b.N) (hA : A.card+z = a.t)
    (hu : b.N+u+z = a.r*b.g) (hu' : (u:ℤ) = a.u+a.t-z) (M : Row b.m) (T : Row b.N) (hM : M ⊆ A)
    (hMe : M.card = e) (hT : T ⊆ univ.map label) (hTf : T.card = f)
    (hpre : T = (univ.filter fun j : Fin u => j.val < T.card).map label)
    (hs : f ≤ a.r ∨ f = u) (hw : ∀ x, 0 < w x)
    (hi : NodeWeights a.r b.K e S β (fun x => w (X.φ x)) fun x => c (X.φ x))
    (ho : NodeWeights a.r b.g f S β (fun x => w (X.ψ x)) fun x => c (X.ψ x)) :
    ∃ D : Design b, D.Fits z S β c X.φ X.ψ ∧ D.Sorted ∧ (D.slots:ℤ) = a.u+a.t-z ∧
      D.Includes X c (designInclusion b z e f w) := by
  classical
  let D : Design b := ⟨u,A,M,label,T,fun x => w (X.φ x),fun x => w (X.ψ x)⟩
  have hh : holes a z = A.card := by unfold holes; omega
  have hr : repeats a z = u := by unfold repeats; omega
  subst hMe hTf
  refine ⟨D,⟨hM,hT,hpre,hA,hu,hi,ho⟩,?_,hu',?_⟩
  · refine hs.imp id fun h => ?_
    exact eq_of_subset_of_card_le hT (by rw [card_map,card_univ,Fintype.card_fin]; exact h.ge)
  · refine design_includes D X (fun _ => hw _) (fun _ => hw _) hM hT c _ (fun y => ?_) fun y => ?_
    · have : X.φ y ∈ initialSegment a.n b.m := by rw [← X.map_φ]; simp
      unfold designInclusion
      rw [ite_eq_left this,← X.map_φ,markedPart_map,hh]
    · have : X.ψ y ∉ initialSegment a.n b.m := by
        rw [← mem_compl,← X.map_ψ]; simp
      unfold designInclusion
      rw [ite_eq_right this,← X.map_ψ,markedPart_map,hr]

theorem abs_signedCoeff {n : ℕ} (m : ℕ) (c : Fin n → ℝ) (x : Fin n) :
    |signedCoeff m c x| = |c x| := by unfold signedCoeff; split_ifs <;> simp

theorem weights_one {n r g e : ℕ} {S β : ℝ} (hβ : β ≤ 1) (c : Fin n → ℝ) :
    NodeWeights r g e S β (fun _ => 1) c :=
  Or.inl ⟨fun _ => hβ,fun _ => by simp⟩

variable {δ₀ : ℝ} {s : Sequence} {K : ℕ → ℕ} {p : (i : ℕ) → PrecisionScore (s.params i).n}

theorem full_designs (h : LongCounterexample δ₀ s K p) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    HasDesigns s K p ε fun Q i =>
      rowMean (Split.pure (s.params i) (K i)) (rootOffset Q (s.params i).r) (p i).coeff
        (fullInclusion (Split.pure (s.params i) (K i)) (rootOffset Q (s.params i).r) fun x =>
          1 - fullTilt ε (signedCoeff (Split.pure (s.params i) (K i)).m (p i).coeff x)) := by
  intro Q hQ
  filter_upwards [node_design_available h.1 h.2.2.1 h.2.2.2.2.1 hQ] with i hi b X _ _
  obtain ⟨hz,hu,hu',A,label,hA,hex⟩ := hi
  obtain ⟨M,T,hM,hMe,hT,hTf,hpre⟩ := hex _ _ le_rfl le_rfl
  set w : Fin (s.params i).n → ℝ := fun x => 1 - fullTilt ε (signedCoeff b.m (p i).coeff x)
  have hw (x) : ε ≤ w x := by
    have := min_le_left (1-ε) (2*signedCoeff b.m (p i).coeff x)
    change ε ≤ 1-min _ _; linarith
  have hw' (x) : |w x-1| ≤ (↑(2:ℕ):ℝ)*|(p i).coeff x| := by
    rw [← abs_signedCoeff b.m]
    set y := signedCoeff b.m (p i).coeff x
    have : w x-1 = -min (1-ε) (2*y) := by change 1-min _ _-1 = _; ring
    rw [this,abs_neg,Nat.cast_ofNat]
    have h₁ := le_abs_self y
    have h₂ := neg_abs_le y
    have h₃ := abs_nonneg y
    exact abs_le.mpr ⟨le_min (by linarith) (by linarith),(min_le_right _ _).trans (by linarith)⟩
  obtain ⟨D,hD,hs,hsl,hinc⟩ := design_of_marks (S := (p i).scale) (β := ε) (c := (p i).coeff)
    (w := w) X A label hA hu hu' M T hM hMe hT hTf hpre (Or.inr rfl) (fun x => hε.trans_le (hw x))
    (Or.inl ⟨fun x => hw _,fun x => hw' _⟩) (Or.inl ⟨fun x => hw _,fun x => hw' _⟩)
  refine ⟨D,_,hD,hs,hsl,hinc,?_⟩
  congr 1
  funext x
  have hr : repeats (s.params i) (rootOffset Q (s.params i).r) =
      (s.params i).r*b.g-b.N-(12*(s.params i).r/Q+1) := repeats_eq hu'
  unfold fullInclusion designInclusion
  split_ifs
  · exact (markedPart_all _ _ _ _ _).symm
  · rw [← hr]; exact (markedPart_all _ _ _ _ _).symm

theorem marked_designs (h : LongCounterexample δ₀ s K p) {ε₀ : ℝ} (hε : 0 < ε₀)
    (hε' : ε₀ ≤ 1/1000) (inside : Bool) :
    HasDesigns s K p 1 fun Q i =>
      rowMean (Split.pure (s.params i) (K i)) (rootOffset Q (s.params i).r) (p i).coeff
        (markedInclusion (Split.pure (s.params i) (K i)) (rootOffset Q (s.params i).r)
          ⌊ε₀ * (s.params i).r⌋₊ inside fun x => 1 + 1 / (p i).scale^2 *
            (if inside then ((Split.pure (s.params i) (K i)).K : ℝ)
              else (Split.pure (s.params i) (K i)).g) *
            adverse (signedCoeff (Split.pure (s.params i) (K i)).m (p i).coeff x)) := by
  intro Q hQ
  filter_upwards [node_design_available h.1 h.2.2.1 h.2.2.2.2.1 hQ,
    h.1.2.1.eventually_ge_atTop 1000] with i hi hr b X _ _
  obtain ⟨hz,hu,hu',A,label,hA,hex⟩ := hi
  obtain ⟨-,ht,hu₀,-⟩ := h.1.1 i
  set k := ⌊ε₀ * (s.params i).r⌋₊ with hk
  have hk₁ : 1000*k ≤ (s.params i).r := by
    have h₁ : (k:ℝ) ≤ ε₀*(s.params i).r := Nat.floor_le (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (s.params i).r : (0:ℝ) ≤ _)
    have : (1000*k:ℝ) ≤ (s.params i).r := by linarith
    exact_mod_cast this
  have hzr : 1000*(12*(s.params i).r/Q) ≤ (s.params i).r := by
    have h₁ : 12*(s.params i).r/Q ≤ 12*(s.params i).r/12000 := Nat.div_le_div_left hQ.le (by norm_num)
    omega
  have hkt : k ≤ (s.params i).t-(12*(s.params i).r/Q+1) := by omega
  have hku : k ≤ (s.params i).r*b.g-b.N-(12*(s.params i).r/Q+1) := le_slots hu' hu₀ (by omega)
  have hrep : repeats (s.params i) (rootOffset Q (s.params i).r) =
      (s.params i).r*b.g-b.N-(12*(s.params i).r/Q+1) := repeats_eq hu'
  set G : ℝ := if inside then (b.K : ℝ) else b.g with hG
  set w : Fin (s.params i).n → ℝ := fun x => 1 + 1 / (p i).scale^2 * G *
    adverse (signedCoeff b.m (p i).coeff x) with hw
  have hG₀ : 0 ≤ G := by rw [hG]; split_ifs <;> positivity
  have hpos (x) : 0 < w x := by
    have := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1/(p i).scale^2) hG₀)
      (adverse_nonneg (signedCoeff b.m (p i).coeff x))
    change 0 < 1+_; linarith
  have hadv (x) : adverse (signedCoeff b.m (p i).coeff x) ≤ |(p i).coeff x| := by
    rw [← abs_signedCoeff b.m]; exact adverse_le _
  cases inside
  · obtain ⟨M,T,hM,hMe,hT,hTf,hpre⟩ := hex 0 k (Nat.zero_le _) hku
    obtain ⟨D,hD,hs,hsl,hinc⟩ := design_of_marks (S := (p i).scale) (β := 1) (c := (p i).coeff)
      (w := fun x => if x ∈ initialSegment (s.params i).n b.m then 1 else w x) X A label hA hu hu'
      M T hM hMe hT hTf hpre (Or.inl (by omega)) (fun x => by
        split_ifs
        exacts [one_pos,hpos x]) (by
        have hx (x) : X.φ x ∈ initialSegment (s.params i).n b.m := by rw [← X.map_φ]; simp
        simp only [hx,ite_true]
        exact weights_one le_rfl _) (by
        have hx (x) : X.ψ x ∉ initialSegment (s.params i).n b.m := by
          rw [← mem_compl,← X.map_ψ]; simp
        simp only [hx,ite_false]
        exact Or.inr ⟨by omega,fun x => adverse (signedCoeff b.m (p i).coeff (X.ψ x)),
          fun _ => adverse_nonneg _,fun x => hadv _,by simp [hw,hG]⟩)
    refine ⟨D,_,hD,hs,hsl,hinc,?_⟩
    congr 1
    funext x
    unfold markedInclusion designInclusion
    simp only [Bool.false_eq_true,ite_false]
    split_ifs with hx
    · exact (markedPart_none _ _ _ _ _).symm
    · unfold markedPart
      have : wincl (initialSegment (s.params i).n b.m)ᶜ
          (fun x => if x ∈ initialSegment (s.params i).n b.m then 1 else w x) k {x} =
          wincl (initialSegment (s.params i).n b.m)ᶜ w k {x} := by
        unfold wincl wmean es
        have hc : ∀ Y ∈ powersetCard k (initialSegment (s.params i).n b.m)ᶜ,
            ∏ x ∈ Y, (if x ∈ initialSegment (s.params i).n b.m then 1 else w x) = ∏ x ∈ Y, w x :=
          fun Y hY => prod_congr rfl fun y hy =>
            ite_eq_right (mem_compl.mp ((mem_powersetCard.mp hY).1 hy))
        rw [sum_congr rfl hc,sum_congr rfl fun Y hY => by rw [hc Y hY]]
      rw [this]; rfl
  · obtain ⟨M,T,hM,hMe,hT,hTf,hpre⟩ := hex k 0 hkt (Nat.zero_le _)
    obtain ⟨D,hD,hs,hsl,hinc⟩ := design_of_marks (S := (p i).scale) (β := 1) (c := (p i).coeff)
      (w := fun x => if x ∈ initialSegment (s.params i).n b.m then w x else 1) X A label hA hu hu'
      M T hM hMe hT hTf hpre (Or.inl (Nat.zero_le _)) (fun x => by
        split_ifs
        exacts [hpos x,one_pos]) (by
        have hx (x) : X.φ x ∈ initialSegment (s.params i).n b.m := by rw [← X.map_φ]; simp
        simp only [hx,ite_true]
        exact Or.inr ⟨by omega,fun x => adverse (signedCoeff b.m (p i).coeff (X.φ x)),
          fun _ => adverse_nonneg _,fun x => hadv _,by simp [hw,hG]⟩) (by
        have hx (x) : X.ψ x ∉ initialSegment (s.params i).n b.m := by
          rw [← mem_compl,← X.map_ψ]; simp
        simp only [hx,ite_false]
        exact weights_one le_rfl _)
    refine ⟨D,_,hD,hs,hsl,hinc,?_⟩
    congr 1
    funext x
    unfold markedInclusion designInclusion
    simp only [ite_true]
    split_ifs with hx
    · unfold markedPart
      have : wincl (initialSegment (s.params i).n b.m)
          (fun x => if x ∈ initialSegment (s.params i).n b.m then w x else 1) k {x} =
          wincl (initialSegment (s.params i).n b.m) w k {x} := by
        unfold wincl wmean es
        have hc : ∀ Y ∈ powersetCard k (initialSegment (s.params i).n b.m),
            ∏ x ∈ Y, (if x ∈ initialSegment (s.params i).n b.m then w x else 1) = ∏ x ∈ Y, w x :=
          fun Y hY => prod_congr rfl fun y hy => ite_eq_left ((mem_powersetCard.mp hY).1 hy)
        rw [sum_congr rfl hc,sum_congr rfl fun Y hY => by rw [hc Y hY]]
      rw [this]; rfl
    · exact (markedPart_none _ _ _ _ _).symm

theorem rowMean_const {a : Parameters} {b : Split a} {z : ℕ} {c q : Fin a.n → ℝ} {A B : ℝ}
    (h₁ : ∑ x ∈ initialSegment a.n b.m, c x = 0) (h₂ : ∑ x ∈ (initialSegment a.n b.m)ᶜ, c x = 0)
    (e₁ : ∀ x ∈ initialSegment a.n b.m, q x = A) (e₂ : ∀ x ∈ (initialSegment a.n b.m)ᶜ, q x = B) :
    rowMean b z c q = 0 := by
  unfold rowMean
  rw [sum_congr rfl fun x hx => by rw [e₁ x hx],sum_congr (s₁ := (initialSegment a.n b.m)ᶜ) rfl
    fun x hx => by rw [e₂ x hx],← sum_mul,← sum_mul,h₁,h₂]
  ring

/-- The uniform design has shift 0. -/
theorem uniform_designs (h : LongCounterexample δ₀ s K p) :
    HasDesigns s K p 1 fun _ _ => 0 := by
  intro Q hQ
  filter_upwards [node_design_available h.1 h.2.2.1 h.2.2.2.2.1 hQ] with i hi b X h₁ h₂
  obtain ⟨hz,hu,hu',A,label,hA,hex⟩ := hi
  obtain ⟨M,T,hM,hMe,hT,hTf,hpre⟩ := hex 0 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨D,hD,hs,hsl,hinc⟩ := design_of_marks (S := (p i).scale) (β := 1) (c := (p i).coeff)
    (w := fun _ => 1) X A label hA hu hu' M T hM hMe hT hTf hpre (Or.inl (Nat.zero_le _))
    (fun _ => one_pos) (weights_one le_rfl _) (weights_one le_rfl _)
  refine ⟨D,_,hD,hs,hsl,hinc,?_⟩
  refine (rowMean_const (A := (holes (s.params i) (rootOffset Q (s.params i).r):ℝ)/b.m)
    (B := (repeats (s.params i) (rootOffset Q (s.params i).r):ℝ)/b.N) h₁ h₂ (fun x hx => ?_) fun x hx => ?_).symm
  · exact (ite_eq_left hx).trans (markedPart_none _ _ _ _ _)
  · exact (ite_eq_right (mem_compl.mp hx)).trans (markedPart_none _ _ _ _ _)

end WindowMean
