module

public import PachTardos.Capture

@[expose] public section

namespace PT.Height
open Finset PT.Rank
variable {α : Type*} {I J : Finset α} {w : α → ℝ} {A : ℝ}
  {K k : ℤ} {f g : Face α} {p q : Finset α → ℝ}

lemma normalize {U V e e' d d' X Y : ℝ}
    (ha : 1 ≤ A) (hv : 0 < V)
    (he : 0 < e) (he' : 0 < e') (hd : 0 < d) (hd' : 0 < d')
    (hx : 0 < X) (hy : 0 < Y)
    (h1 : (X+U*e')*(Y-V*(A*d)) ≤ X*Y)
    (h2 : (X-U*(A*e))*(Y+V*d') ≤ X*Y)
    (hs : (1+A)*(V*(A*d)) < Y) :
    (e'/e-1)*(d'/d) < A*(A+1) := by
  have hA : 0 < A := by linarith
  apply core_price (a := U*(A*e)/X) (c := V*(A*d)/Y)
    ha (div_pos he' he) (div_pos hd' hd) (by positivity)
  · rw [← mul_div_assoc,div_lt_iff₀ hy,one_mul]
    exact hs
  · field_simp
    linarith only [h1]
  · field_simp
    linarith only [h2]

lemma atom_ratio (hk : 0 ≤ k) :
    atom w I (k+1) / atom w I k = ratio w I k.toNat := by
  simp only [atom,if_neg hk.not_gt,if_neg (show ¬ k+1 < 0 by omega),
    show (k+1).toNat = k.toNat+1 by omega,ratio]

variable [DecidableEq α]

/-- The active-point bounds apply to the entire absent slices. The two
changes capture strictly less on the required side, except possibly when
both levels are zero, where activity forces slack on at least one side. -/
theorem price (h : Good J K (I.card : ℤ) f g) (hs : Shift J f g)
    (ho : Maximal w I J A p q K I.card f g) (hk : K-I.card < k) (hl : k < I.card)
    (hw : ∀ i ∈ I, 1 ≤ w i) (hp : ∀ Z ⊆ J, 0 < p Z) (hq : ∀ Z ⊆ J, 0 < q Z)
    (hn : ∃ Z ⊆ J, flat f g k Z) (hK : 0 ≤ K) (ha : 1 ≤ A)
    (hx : 0 < massL w I J A p f g) (hy : 0 < massR w I J A q K f g)
    (hact : ∃ Z ⊆ J, f Z ≠ g Z)
    (hab : (1+A)*absent w I J A p f ≤ massL w I J A p f g)
    (hab' : (1+A)*absent w I J A q (fun Z => K-g Z) ≤ massR w I J A q K f g) :
    ∃ u v : ℕ, u ≤ v ∧ v < I.card ∧ (u:ℤ)+v = K ∧
      (ratio w I u - 1) * ratio w I v < A*(A+1) := by
  obtain ⟨hk0,hl0⟩ := interior h hs ho hk hl hw hp hq hn hK hx hy
  obtain ⟨h1,h2⟩ := changes h hs ho hk hl
  have hu := block_pos hp hn
  have hv := block_pos hq hn
  have he := atom_pos hw hk0 hl.le
  have he' := atom_pos (k := k+1) hw (by omega) (by omega)
  have hd := atom_pos hw hl0 (by omega)
  have hd' := atom_pos (k := K-k+1) hw (by omega) (by omega)
  have hA : 0 < A := by linarith
  have hA' : 0 < 1+A := by linarith
  have left (hle : k ≤ K-k)
      (hc : 0 < K-k ∨ ∃ Z ⊆ J, ¬flat f g k Z ∧ 0 ≤ K-g Z) :
      ∃ u v : ℕ, u ≤ v ∧ v < I.card ∧ (u:ℤ)+v = K ∧
        (ratio w I u - 1) * ratio w I v < A*(A+1) := by
    have hh := capture (d := fun Z => K-g Z) hw hA hq
      (fun Z _ hz => congrArg (fun t => K-t) hz.2) hn hc
    refine ⟨k.toNat,(K-k).toNat,by omega,by omega,by omega,?_⟩
    rw [← atom_ratio hk0,← atom_ratio hl0]
    exact normalize (U := block J p f g k) ha hv he he' hd hd' hx hy h1 h2
      ((mul_lt_mul_of_pos_left hh hA').trans_le hab')
  have right (hle : K-k ≤ k)
      (hc : 0 < k ∨ ∃ Z ⊆ J, ¬flat f g k Z ∧ 0 ≤ f Z) :
      ∃ u v : ℕ, u ≤ v ∧ v < I.card ∧ (u:ℤ)+v = K ∧
        (ratio w I u - 1) * ratio w I v < A*(A+1) := by
    have hh := capture (d := f) hw hA hp (fun Z _ hz => hz.1) hn hc
    refine ⟨(K-k).toNat,k.toNat,by omega,by omega,by omega,?_⟩
    rw [← atom_ratio hl0,← atom_ratio hk0]
    apply normalize (U := block J q f g k) ha hu hd hd' he he' hy hx
    · rw [mul_comm,mul_comm (massR _ _ _ _ _ _ _ _)]
      exact h2
    · rw [mul_comm,mul_comm (massR _ _ _ _ _ _ _ _)]
      exact h1
    · exact (mul_lt_mul_of_pos_left hh hA').trans_le hab
  by_cases hle : k ≤ K-k
  · by_cases hpos : 0 < K-k
    · exact left hle (Or.inl hpos)
    obtain ⟨Z,hz,hnz⟩ := hact
    have hnf : ¬flat f g k Z := fun hh => hnz (hh.1.trans hh.2.symm)
    have hh := h.edge Z hz
    by_cases hg : 0 ≤ K-g Z
    · exact left hle (Or.inr ⟨Z,hz,hnf,hg⟩)
    · exact right (by omega) (Or.inr ⟨Z,hz,hnf,by omega⟩)
  · exact right (by omega) (Or.inl (by omega))
end PT.Height
