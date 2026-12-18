module

public import ThreeWise.Boundary
public import ThreeWise.Sections

@[expose] public section

open Finset
noncomputable section
namespace ThreeWise
variable {n u l a b c : ℕ} {E F G : Family (n+1)}

theorem M_step (n u : ℕ) : 8*M n u ≤ M (n+1) (u+1) := by
  obtain ⟨⟨l,a,b,c⟩,hp,e⟩ := exists_mem_eq_sup (params u) ⟨(u,0,0,0),by simp⟩ (productValue n)
  have hh : (l+1,a,b,c) ∈ params (u+1) := by rw [mem_params] at hp ⊢; omega
  unfold M
  rw [e]
  refine le_trans ?_ (le_sup (f := productValue (n+1)) hh)
  simp only [productValue,Nat.add_sub_add_right,pow_succ]
  exact le_of_eq (by ring)

def ShiftForm {m : ℕ} (u : ℕ) (A B C : Family m) : Prop :=
  ∃ l a b c, (l,a,b,c) ∈ params u ∧ productValue m (l,a,b,c) = M m u ∧
    A = ball (initial m (m-l)) a ∧ B = ball (initial m (m-l)) b ∧
    C = ball (initial m (m-l)) c

theorem ShiftForm.canonical {A B C : Family n} (h : ShiftForm u A B C) : Canonical u A B C := by
  obtain ⟨l,a,b,c,hp,e,ha,hb,hc⟩ := h
  exact ⟨l,a,b,c,hp,e,_,initial_card (Nat.sub_le _ _),ha,hb,hc⟩

theorem form_zero {A B C : Family n} (hu : u < n)
    (ha : A = ball univ a) (hb : B = ball univ b) (hc : C = ball univ c)
    (hs : a+b+c = u) (hp : M n u ≤ A.card*B.card*C.card) : ShiftForm u A B C := by
  rw [ha,hb,hc] at hp ⊢
  simp only [card_ball,card_fin,Nat.sub_self,pow_zero,one_mul] at hp
  have h := balanced_max hu.le hs
  exact ⟨0,a,b,c,mem_params.mpr ⟨by omega,h.2 hp⟩,by simpa [productValue] using le_antisymm h.1 hp,
    by simp,by simp,by simp⟩

def freq (E : Family (n+1)) : ℝ := (upper E).card / (E.card:ℝ)

theorem Normal.pos (h : Normal E) : 0 < (E.card:ℝ) := by
  exact_mod_cast card_pos.mpr ⟨_,h.empty⟩

theorem Normal.half (h : Normal E) : freq E ≤ 1/2 := by
  unfold freq
  rw [div_le_iff₀ h.pos]
  have hx := card_le_card (upper_subset h.down)
  have h1 : 2*((upper E).card:ℝ) ≤ E.card := by
    exact_mod_cast (show 2*(upper E).card ≤ E.card by have := section_card E; omega)
  linarith

theorem Normal.rare (h : Normal E) (he : freq E < 191/1000) : Rare E (Fin.last n) := by
  unfold freq at he
  rw [upper_card,div_lt_iff₀ h.pos] at he
  exact_mod_cast (show 1000*(degree E (Fin.last n):ℝ) < 191*E.card by linarith)

theorem Normal.free (h : Normal E) (he : 1/2 ≤ freq E) : upper E = lower E := by
  unfold freq at he
  rw [le_div_iff₀ h.pos] at he
  have hh : E.card ≤ 2*(upper E).card := by
    exact_mod_cast (show (E.card:ℝ) ≤ 2*(upper E).card by linarith)
  exact eq_of_subset_of_card_le (upper_subset h.down) (by have := section_card E; omega)

private theorem fork {x y z : ℝ} (hy : y ≤ x) (hz : z ≤ x) (hx : x ≤ 1/2)
    (h : 8*x*(1-y)*(1-z) ≤ 1) :
    x < 191/1000 ∨ (1/2 ≤ x ∧ 1/2 ≤ y ∧ 1/2 ≤ z) := by
  by_cases hr : x < 191/1000
  · exact Or.inl hr
  have h0 : 0 ≤ 8*x := by linarith
  have c1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hy 1) h0) (show 0 ≤ 1-z by linarith)
  have c2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hz 1)
    (mul_nonneg h0 (show 0 ≤ 1-x by linarith))
  have eq : x = 1/2 := by
    by_contra he
    have hpos : 0 < 6*x - 4*x^2 - 1 := by
      nlinarith [mul_nonneg (show 0 ≤ x-191/1000 by linarith) (show 0 ≤ 1/2-x by linarith)]
    linarith only [h,c1,c2,mul_pos hpos (sub_pos.mpr (lt_of_le_of_ne hx he))]
  right
  subst x
  have hz0 := mul_nonneg (show 0 ≤ 1/2-y by linarith) (show 0 ≤ 1/2-z by linarith)
  exact ⟨le_rfl,by linarith,by linarith⟩

private def ShiftBound (n u : ℕ) :=
  ∀ A B C : Family n, Normal A → Normal B → Normal C → Cross u A B C →
    M n u ≤ A.card*B.card*C.card → ShiftForm u A B C

private theorem section_bound (ih : ShiftBound n u) (he : Normal E) (hf : Normal F)
    (hg : Normal G) (hc : Cross (u+1) E F G) (hu : u < n) :
    (upper E).card*(lower F).card*(lower G).card ≤ M n u := by
  rcases (upper E).eq_empty_or_nonempty with h|h
  · simp [h]
  by_contra! ht
  have h := ih _ _ _ (upper_normal he h) (lower_normal hf) (lower_normal hg)
    (section_cross hc) ht.le
  exact ht.ne (canonical_attains hu h.canonical).2.symm

private theorem section_freq (ih : ShiftBound n u) (he : Normal E) (hf : Normal F)
    (hg : Normal G) (hc : Cross (u+1) E F G) (hu : u < n)
    (hp : M (n+1) (u+1) ≤ E.card*F.card*G.card) :
    8*freq E*(1-freq F)*(1-freq G) ≤ 1 := by
  have ll (A : Family (n+1)) (ha : Normal A) :
      1-freq A = (lower A).card/(A.card:ℝ) := by
    have h : ((lower A).card:ℝ)+(upper A).card = A.card := by exact_mod_cast section_card A
    unfold freq
    have := ha.pos
    field_simp
    linarith
  rw [ll F hf,ll G hg,freq]
  have h1 := he.pos
  have h2 := hf.pos
  have h3 := hg.pos
  have le := (Nat.mul_le_mul_left 8 (section_bound ih he hf hg hc hu)).trans
    ((M_step n u).trans hp)
  have le' : 8*((upper E).card:ℝ)*(lower F).card*(lower G).card ≤ (E.card:ℝ)*F.card*G.card := by
    exact_mod_cast (by simpa only [mul_assoc] using le :
      8*(upper E).card*(lower F).card*(lower G).card ≤ E.card*F.card*G.card)
  field_simp
  linarith only [le']

private theorem trichotomy {x y z : ℝ} (hx : x ≤ 1/2) (hy : y ≤ 1/2) (hz : z ≤ 1/2)
    (h1 : 8*x*(1-y)*(1-z) ≤ 1) (h2 : 8*y*(1-z)*(1-x) ≤ 1)
    (h3 : 8*z*(1-x)*(1-y) ≤ 1) :
    (x < 191/1000 ∧ y < 191/1000 ∧ z < 191/1000) ∨
    (1/2 ≤ x ∧ 1/2 ≤ y ∧ 1/2 ≤ z) := by
  rcases le_total y x with h|h
  · rcases le_total z x with t|t
    · rcases fork h t hx h1 with he|he
      · exact Or.inl ⟨he,h.trans_lt he,t.trans_lt he⟩
      exact Or.inr he
    · rcases fork t (h.trans t) hz h3 with he|⟨a,b,c⟩
      · exact Or.inl ⟨t.trans_lt he,(h.trans t).trans_lt he,he⟩
      exact Or.inr ⟨b,c,a⟩
  · rcases le_total z y with t|t
    · rcases fork t h hy h2 with he|⟨a,b,c⟩
      · exact Or.inl ⟨h.trans_lt he,he,t.trans_lt he⟩
      exact Or.inr ⟨c,a,b⟩
    · rcases fork (h.trans t) t hz h3 with he|⟨a,b,c⟩
      · exact Or.inl ⟨(h.trans t).trans_lt he,t.trans_lt he,he⟩
      exact Or.inr ⟨b,c,a⟩

private theorem free_step (ih : ShiftBound n u) (he : Normal E) (hf : Normal F)
    (hg : Normal G) (hc : Cross (u+1) E F G) (hu : u < n)
    (hp : M (n+1) (u+1) ≤ E.card*F.card*G.card)
    (e : upper E = lower E) (f : upper F = lower F) (g : upper G = lower G) :
    ShiftForm (u+1) E F G := by
  have eq : E.card*F.card*G.card = 8*((lower E).card*(lower F).card*(lower G).card) := by
    rw [← section_card E,← section_card F,← section_card G,e,f,g]
    ring
  rw [eq] at hp
  have hle := section_bound ih he hf hg hc hu
  rw [e] at hle
  have hge : M n u ≤ (lower E).card*(lower F).card*(lower G).card := by
    have := M_step n u
    omega
  have hh := section_cross hc
  rw [e] at hh
  obtain ⟨l,a,b,c,hp',hv,hA,hB,hC⟩ :=
    ih _ _ _ (lower_normal he) (lower_normal hf) (lower_normal hg) hh hge
  refine ⟨l+1,a,b,c,?_,?_,?_,?_,?_⟩
  · rw [mem_params] at hp' ⊢
    omega
  · have hm : M (n+1) (u+1) = 8*M n u := by have := M_step n u; omega
    rw [hm,← hv]
    simp only [productValue,Nat.add_sub_add_right,pow_succ]
    ring
  · rw [Nat.add_sub_add_right]; exact free_lift (by omega) hA e
  · rw [Nat.add_sub_add_right]; exact free_lift (by omega) hB f
  · rw [Nat.add_sub_add_right]; exact free_lift (by omega) hC g

private theorem shifted_induction (hu : u < n) : ShiftBound n u := by
  induction u generalizing n with
  | zero =>
    intro E F G he hf hg hc hp
    obtain ⟨ha,hb,hc⟩ := zero_cross ⟨⟨_,he.empty⟩,⟨_,hf.empty⟩,⟨_,hg.empty⟩,hc⟩
    have eq : ({∅} : Family n) = ball univ 0 := by simp [rank_zero]
    exact form_zero hu (ha.trans eq) (hb.trans eq) (hc.trans eq) rfl hp
  | succ u ih =>
    obtain _|n := n
    · omega
    have hn : u < n := by omega
    intro E F G he hf hg hc hp
    have h1 := section_freq (ih hn) he hf hg hc hn hp
    have h2 := section_freq (ih hn) hf hg he hc.rotate hn
      (by simpa [mul_comm,mul_assoc,mul_left_comm] using hp)
    have h3 := section_freq (ih hn) hg he hf hc.rotate.rotate hn
      (by simpa [mul_comm,mul_assoc,mul_left_comm] using hp)
    rcases trichotomy he.half hf.half hg.half h1 h2 h3 with ⟨e,f,g⟩|⟨e,f,g⟩
    · obtain ⟨_,_,a,b,c,hs,ha,hb,hc⟩ := rare_case hu hc he.right hf.right hg.right
        he.empty hf.empty hg.empty (he.rare e) (hf.rare f) (hg.rare g) Fin.le_last hp
      exact form_zero hu ha hb hc hs hp
    exact free_step (ih hn) he hf hg hc hn hp (he.free e) (hf.free f) (hg.free g)

theorem shifted_product {A B C : Family n} (hu : u < n) (ha : Normal A) (hb : Normal B)
    (hc : Normal C) (h : Cross u A B C) :
    A.card*B.card*C.card ≤ M n u ∧ (A.card*B.card*C.card = M n u ↔ ShiftForm u A B C) := by
  have ht := shifted_induction hu A B C ha hb hc h
  have eq (hf : ShiftForm u A B C) := (canonical_attains hu hf.canonical).2
  exact ⟨le_of_not_gt (fun he => he.ne (eq (ht he.le)).symm),fun he => ht he.ge,eq⟩

end ThreeWise
