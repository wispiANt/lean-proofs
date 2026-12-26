module
public import KSUordWords
@[expose] public section

/-! Retain at most two edges per vertex before applying a union bound.
The threshold on the total number of edges is preserved by padding with
other observed edges if necessary. -/
namespace ULocal
open KS KSRandom Finset KSAttachment
noncomputable section
variable {V : Type} [LinearOrder V] {W : Finset V} {θ ρ z p D κ c : ℝ} {q m n : ℕ}

theorem trim_ord (hρ : 0 ≤ ρ) {s : Finset (V × V)} (h : reg θ ρ W (U.net s)) :
    ∃ q ≤ 2*W.card, (1-ρ)*W.card ≤ (q:ℝ) ∧ ∃ w ∈ ordBoxes W θ q, w ⊆ s := by
  classical
  let J := inside W (U.net s)
  have mk (i j : V) (hi : i ∈ W) (hj : j ∈ W) (e : U.net s i j) : U.key i j ∈ J := by
    rcases lt_or_gt_of_ne e.1 with lt | lt
    · rw [U.key,min_eq_left lt.le,max_eq_right lt.le]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,lt,e⟩
    rw [U.key,min_eq_right lt.le,max_eq_left lt.le]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,lt,U.sym s _ _ e⟩
  have small (v : V) : ∃ T ⊆ J, T.card ≤ 2 ∧ (v ∈ W → highDeg W (U.net s) v →
      ∀ w : Finset (V × V), T ⊆ w → highDeg W (U.net w) v) := by
    by_cases g : v ∈ W ∧ highDeg W (U.net s) v
    · obtain ⟨hv,x,hx,y,hy,ne,ex,ey⟩ := g
      refine ⟨{U.key v x,U.key v y},insert_subset (mk _ _ hv hx ex)
        (singleton_subset_iff.mpr (mk _ _ hv hy ey)),?_,?_⟩
      · simpa using card_insert_le (U.key v x) {U.key v y}
      exact fun _ _ _ sub => ⟨x,hx,y,hy,ne,⟨ex.1,sub (by simp)⟩,ey.1,sub (by simp)⟩
    exact ⟨∅,empty_subset _,by simp,fun a b => False.elim (g ⟨a,b⟩)⟩
  choose T ht hb hg using small
  have sub : W.biUnion T ⊆ J := by
    intro e he
    obtain ⟨v,_,he⟩ := mem_biUnion.mp he
    exact ht v he
  have count : (W.biUnion T).card ≤ 2*W.card := by
    refine card_biUnion_le.trans ?_
    simpa [mul_comm] using (sum_le_sum (s := W) (fun i _ => hb i))
  let q := min (2*W.card) J.card
  obtain ⟨w,inc,le,eq⟩ := exists_subsuperset_card_eq sub
    (show (W.biUnion T).card ≤ q from le_min count (card_le_card sub)) (min_le_right _ _)
  refine ⟨q,min_le_left _ _,?_,w,mem_ordBoxes.mpr ⟨⟨le.trans (filter_subset _ _),eq⟩,
    fun _ he => (mem_filter.mp (le he)).2.1,?_⟩,?_⟩
  · unfold q
    rw [Nat.cast_min]
    exact le_min (by push_cast; nlinarith) h.1
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h.2
    intro v hv
    obtain ⟨a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨a,fun d => b (hg v a d w (fun _ hh => inc (mem_biUnion.mpr ⟨v,a,hh⟩)))⟩
  rintro ⟨i,j⟩ hw
  obtain ⟨lt,_,e⟩ := (mem_filter.mp (le hw)).2
  rwa [U.key,min_eq_left lt.le,max_eq_right lt.le] at e

def ordFactor (p z : ℝ) (q : ℕ) := (q.factorial:ℝ) * (2*p/z^2)^q

theorem ord_term (hp : 0 ≤ p) (hz : 0 < z) (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D) :
    ((ordBoxes W θ q).card : ℝ)*p^q ≤ ordFactor p z q * (z^2/2)^W.card *
      Real.exp (W.card*(3*z+D*θ)) := by
  have cen : ((2*q).factorial : ℝ) ≤ 2^(2*q)*q.factorial*q.factorial := by
    have h := Nat.mul_le_mul_right q.factorial
      (Nat.mul_le_mul_right q.factorial (Nat.choose_le_two_pow (q+q) q))
    rw [Nat.add_choose_mul_factorial_mul_factorial,← two_mul] at h
    exact_mod_cast h
  have raw := (ord_word_bound (W:=W) (θ:=θ) (q:=q) hz hD hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cen (by positivity)) (by positivity))
  have fp : (0:ℝ) < q.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [mul_assoc _ (_ * _)] at raw
  refine (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr raw)
    (show 0 ≤ p^q by positivity)).trans ?_
  unfold ordFactor
  apply le_of_eq
  rw [mul_pow (z^2/2),← Real.exp_natCast_mul,
    show (W.card:ℝ)*(3*z+D*θ) = W.card*(3*z) + D*(θ*W.card) by ring,
    Real.exp_add,div_pow (2*p),mul_pow (2:ℝ) p,← pow_mul z 2 q,show 2*q=q+q by omega,
    pow_add,pow_add]
  field_simp

theorem factor_step (p z : ℝ) (q : ℕ) :
    ordFactor p z (q+1) = ordFactor p z q * ((q+1:ℕ)*(2*p/z^2)) := by
  unfold ordFactor
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

theorem factor_bound (hp : 0 ≤ p) (hz : 0 < z) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (scale : 4*p*m ≤ z^2) (lb : z^2 ≤ (κ*p)*m) (kn : 0 ≤ κ)
    (lo : (1-ρ)*m ≤ (q:ℝ)) (hi : q ≤ 2*m) :
    ordFactor p z q ≤ ordFactor p z m * Real.exp (m*(κ*ρ)) := by
  have nn (i : ℕ) : 0 ≤ ordFactor p z i := by unfold ordFactor; positivity
  rcases le_total m q with ge | le
  · refine le_trans ?_ (le_mul_of_one_le_right (nn m) (Real.one_le_exp (by positivity)))
    clear lo
    induction ge with
    | refl => exact le_rfl
    | @step i h ih =>
      rw [factor_step]
      refine le_trans (mul_le_of_le_one_right (nn _) ?_) (ih (by omega))
      rw [← mul_div_assoc,div_le_one (by positivity)]
      have h : ((i+1:ℕ):ℝ) ≤ 2 * m := by exact_mod_cast hi
      linarith [mul_le_mul_of_nonneg_right h hp]
  have qlo : (m:ℝ) ≤ 2*q := by nlinarith
  have step (i : ℕ) (h : q ≤ i) : ordFactor p z i ≤ ordFactor p z (i+1) * Real.exp κ := by
    rw [factor_step,mul_assoc]
    apply le_mul_of_one_le_right (nn _)
    have high : (m:ℝ) ≤ 2 * ((i+1:ℕ):ℝ) :=
      qlo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num))
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h' := mul_le_mul_of_nonneg_right high hp
    have e : κ ≤ Real.exp κ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    linarith only [lb,mul_le_mul h' e kn (by positivity)]
  have steps (i : ℕ) (h : q ≤ i) :
      ordFactor p z q ≤ ordFactor p z i * Real.exp (κ*((i:ℝ)-q)) := by
    induction h with
    | refl => simp
    | @step i h ih =>
      refine ih.trans ((mul_le_mul_of_nonneg_right (step i h) (Real.exp_pos _).le).trans ?_)
      rw [mul_assoc,← Real.exp_add,Nat.cast_succ]
      exact le_of_eq (by congr 2; ring)
  exact (steps _ le).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left lo kn])) (nn _))

theorem ord_mass [Fintype V] (hp : 0 ≤ p) (hq : p ≤ 1) (hz : 0 < z)
    (hD : Real.exp (-D) ≤ z^3) (hd : 0 ≤ D) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (scale : 4*p*W.card ≤ z^2) (lb : z^2 ≤ (κ*p)*W.card) (kn : 0 ≤ κ) :
    mass p (fun s => reg θ ρ W (U.net s)) ≤
      ↑(2*W.card+1) * (W.card.factorial * p^W.card *
        Real.exp (W.card*(3*z+D*θ+κ*ρ))) := by
  classical
  let C := fun (q : ℕ) (s : Finset (V × V)) =>
    (1-ρ)*W.card ≤ (q:ℝ) ∧ ∃ w ∈ ordBoxes W θ q, w ⊆ s
  refine (KSRect.union_bound hp hq (range (2*W.card+1)) C ?_).trans ?_
  · intro s hs
    obtain ⟨q,hq,h⟩ := trim_ord hρ hs
    exact ⟨q,mem_range.mpr (Nat.lt_succ_of_le hq),h⟩
  conv_rhs => rw [← nsmul_eq_mul,← card_range (2*W.card+1),← sum_const]
  apply sum_le_sum
  intro q hq'
  by_cases low : (1-ρ)*W.card ≤ (q:ℝ)
  swap
  · have zero : mass p (C q) = 0 := by simp [mass,C,low]
    rw [zero]
    positivity
  have est := factor_bound hp hz hρ hρ' scale lb kn low (Nat.le_of_lt_succ (mem_range.mp hq'))
  refine le_trans ?_ ((ord_term (W:=W) (θ:=θ) (q:=q) hp hz hD hd).trans ?_)
  · refine (KSRect.union_bound hp hq (ordBoxes W θ q) (fun w => cylinder w ∅) ?_).trans ?_
    · rintro x ⟨_,w,hw,sub⟩
      exact ⟨w,hw,sub,disjoint_empty_left _⟩
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w hw
    exact le_of_eq (by rw [cyl _ _ (disjoint_empty_right _),(mem_ordBoxes.mp hw).1.2]; simp)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right est (by positivity))
    (by positivity)).trans ?_
  unfold ordFactor
  rw [mul_add (W.card:ℝ) (_+_) _, Real.exp_add, mul_right_comm _ (Real.exp _),mul_assoc,
    mul_assoc (W.card.factorial:ℝ) _ ((z^2/2)^W.card),← mul_pow, show 2*p/z^2*(z^2/2) = p by field_simp]
  exact le_of_eq (by ring)

end
end ULocal
