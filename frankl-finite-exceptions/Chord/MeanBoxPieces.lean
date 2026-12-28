module

public import Chord.MeanBoxTailCheck

@[expose] public section

/-! The tests of a band, made from its δ pieces. -/

namespace Chord.AnalyticKernel.MeanBox

deriving instance DecidableEq for Test

/-- δ in [d₀,d₁] uses A₀,A₁ = p₀,p₁ for s > 0 and q₀,q₁ for s < 0. Units 2^-20. -/
structure Piece where
  (d₀ d₁ p₀ p₁ q₀ q₁ b : Nat)

def stepBound (v : Nat) : Nat := if v ≤ 3840 then 192*v/5+1 else 149797

/-- The test at the end `d` of a piece starting at `e`, for the band ending at v. -/
def mkTest (lo pos : Bool) (v e d A₀ A₁ b : Nat) : Test :=
  let fp := if pos then d else 1048576-d
  let fn := if pos then 0 else d-1048576
  if lo then ⟨true,fp,fn,0,480248-23*d/100,83886,1048576+e,1048576+e,0,1048576,A₀,A₁,b,stepBound v⟩ else
    let c := 2055208+e
    if v ≤ 1792 then ⟨false,fp,fn,408943-2*d/100,0,115343,c,166*c/100+1,0,1740637,A₀,A₁,b,stepBound v⟩ else
    if v ≤ 6912 then ⟨false,fp,fn,408943-2*d/100,0,115343,927*c/1000,c,76547,1048576,A₀,A₁,b,stepBound v⟩ else
      ⟨false,fp,fn,408943-2*d/100,0,115343,927*c/1000,c,524288,0,A₀,A₁,b,stepBound v⟩

def ends (lo pos : Bool) (v : Nat) (p : Piece) : List Test :=
  let A₀ := if pos then p.p₀ else p.q₀
  let A₁ := if pos then p.p₁ else p.q₁
  [mkTest lo pos v p.d₀ p.d₀ A₀ A₁ p.b,mkTest lo pos v p.d₀ p.d₁ A₀ A₁ p.b]

def expand (pos : Bool) (v : Nat) (low up : List Piece) : List Test :=
  low.flatMap (ends true pos v) ++ up.flatMap (ends false pos v)

/-- The pieces cover [s,e]. -/
def chain (e : Nat) : Nat → List Piece → Bool
  | _,[] => false
  | s,p :: ps => Nat.ble p.d₀ s && Nat.ble p.d₁ 2097152 && (Nat.ble e p.d₁ || chain e p.d₁ ps)

def bandCheck (v : Nat) (low up : List Piece) : Bool :=
  chain 1142948 (699050-(128*v/5+1)) low && chain 1174406 ((2097152-64*v)/3) up && Nat.ble v 8192

noncomputable def tails (pos : Bool) (m₀ m₁ : Nat) (T : List Test) : Bool :=
  let th₀ := if pos then 16384-m₁ else m₀
  let th₁ := if pos then 16384-m₀ else m₁
  corner 34359738368 (th₁*2097152) fun N _ _ _ => prim (th₀*2097152) fun E _ _ =>
    seq ((N-2048)*16/2048) fun r₀ => seq ((E+2048)/2048+1) fun q => seq (17179869184/th₀+4) fun rh =>
      T.all fun t => bandOK m₀ m₁ t && tailOK pos m₀ m₁ r₀ q rh t

theorem chain_sound {e : ℕ} {x : ℝ} (he : x ≤ e) : ∀ {s : ℕ} {ps : List Piece}, chain e s ps = true → (s : ℝ) ≤ x →
    ∃ p ∈ ps, (p.d₀ : ℝ) ≤ x ∧ x ≤ p.d₁ ∧ p.d₁ ≤ 2097152 := by
  intro s ps
  induction ps generalizing s with
  | nil => intro h; exact absurd h (by simp [chain])
  | cons p ps ih =>
    intro h hs
    simp only [chain,Bool.and_eq_true] at h
    have h₀ : (p.d₀ : ℝ) ≤ s := by exact_mod_cast Nat.le_of_ble_eq_true h.1.1
    have h₁ := Nat.le_of_ble_eq_true h.1.2
    rcases le_total x p.d₁ with hx | hx
    · exact ⟨p,List.mem_cons_self,h₀.trans hs,hx,h₁⟩
    · rcases Bool.or_eq_true _ _ |>.mp h.2 with h | h
      · have : (e : ℝ) ≤ p.d₁ := by exact_mod_cast Nat.le_of_ble_eq_true h
        exact ⟨p,List.mem_cons_self,h₀.trans hs,he.trans this,h₁⟩
      · obtain ⟨q,hq,h⟩ := ih h hx
        exact ⟨q,List.mem_cons_of_mem _ hq,h⟩

/-- Cover and tail together: every test holds for every a > 0. -/
theorem value_nonneg {pos : Bool} {m₀ m₁ : ℕ} {T : List Test} (hm : m₁ ≤ 8192)
    (hC : cover pos 20 0 16384 m₀ m₁ T = true) (hT : tails pos m₀ m₁ T = true)
    {a μ f M V h : ℝ} (ha : 0 < a) (hμ : 0 < μ) (h₀ : (m₀ : ℝ)/16384 ≤ μ) (h₁ : μ ≤ (m₁ : ℝ)/16384)
    {t : Test} (ht : t ∈ T) (P : Param t μ f M V h) : 0 ≤ value t pos a μ f M V h := by
  have hmr : (m₁ : ℝ) ≤ 8192 := by exact_mod_cast hm
  have hμ₁ : μ ≤ 1/2 := by linarith
  have hm₀ : m₀ ≤ 8192 := by
    have : (m₀ : ℝ) ≤ 8192 := by linarith
    exact_mod_cast this
  set th₀ := if pos then 16384-m₁ else m₀ with hth₀
  set th₁ := if pos then 16384-m₀ else m₁ with hth₁
  have hθ : (th₀ : ℝ)/16384 ≤ tilt pos μ ∧ tilt pos μ ≤ (th₁ : ℝ)/16384 := by
    rw [hth₀,hth₁]; unfold tilt
    cases pos
    · exact ⟨h₀,h₁⟩
    · simp only [ite_true]
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; push_cast; constructor <;> linarith
  have hE {n : ℕ} (hn : n ≤ 16384) : Exact (n*2097152) ((n : ℝ)/16384*16) :=
    ⟨by push_cast; ring,by omega,by omega⟩
  have hb₀ : th₀ ≤ 16384 := by rw [hth₀]; split_ifs <;> omega
  have hb₁ : th₁ ≤ 16384 := by rw [hth₁]; split_ifs <;> omega
  have hE' : Exact 34359738368 16 := by refine ⟨?_,?_,?_⟩ <;> norm_num
  unfold tails at hT
  simp only [← hth₀,← hth₁] at hT
  obtain ⟨N,_,_,_,hT,hN,_,_,_⟩ := corner_sound hE' (hE hb₁) hT
  obtain ⟨E,_,_,hT,hq,_,_⟩ := prim_sound (hE hb₀) hT
  simp only [seq_eq] at hT
  have hall := List.all_eq_true.mp hT t ht
  rw [Bool.and_eq_true] at hall
  obtain ⟨hB,hT⟩ := hall
  have hg := good_of_param P hB
  rcases le_total a 16 with h16 | h16
  · exact cover_sound (by omega) 20 hC le_rfl le_rfl ha (by push_cast; linarith) (by push_cast; linarith) h₀ h₁ t ht hg
  · have hth0 : 0 < tilt pos μ := by unfold tilt; cases pos <;> simp <;> linarith
    refine tail_sound P hB h₀ h₁ hμ (by linarith) h16 ?_ ?_ ?_ hT
    · have h₂ := p_mono (a := 16) (by norm_num) h16 hθ.2
      have h₃ := hN.lo (N₀_pos (by norm_num) _).le
      have h₄ := fl ((N-2048)*16) 2048
      push_cast at h₃ h₄ ⊢; linarith
    · have h₂ : Real.exp (-(tilt pos μ*a)) ≤ Real.exp (-((th₀ : ℝ)/16384*16)) := by
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        exact mul_le_mul hθ.1 h16 (by norm_num) hth0.le
      have h₃ := (hq.mono (by norm_num : (174 : ℝ) ≤ 2048)).hi
      have h₄ := cl (E+2048) (d := 2048) (by norm_num)
      push_cast at h₃ h₄ ⊢; linarith
    · intro hp
      have ht0 : 0 < th₀ := by rw [hth₀,hp]; simp only [ite_true]; omega
      have htr : (0 : ℝ) < th₀ := by exact_mod_cast ht0
      have ht2 : (8192 : ℝ) ≤ th₀ := by
        have : 8192 ≤ th₀ := by rw [hth₀,hp]; simp only [ite_true]; omega
        exact_mod_cast this
      have h₂ := tilt_p_le (a := a) (mul_pos hth0 ha).le
      have h₃ := Real.exp_pos (-(tilt pos μ*a))
      have h₄ := cl 17179869184 ht0
      have hy : 1048575/1048576 ≤ Y a := by unfold Y; linarith [exp_neg_large h16]
      set r := a*ratio a (tilt pos μ*a) with hr
      have e : a*N₀ a (tilt pos μ*a) = r*Y a := by rw [hr,ratio]; have := (Y_pos ha).ne'; field_simp
      have hr0 : 0 < r := mul_pos ha (ratio_pos ha _)
      have h₅ : (th₀ : ℝ)/16384*(r*(1048575/1048576)) ≤ 1 := by
        have h₆ : (th₀ : ℝ)/16384*(r*(1048575/1048576)) ≤ tilt pos μ*(r*Y a) :=
          mul_le_mul hθ.1 (mul_le_mul_of_nonneg_left hy hr0.le) (by positivity) hth0.le
        rw [← e] at h₆; linarith
      have h₇ : 1048575*r ≤ 17179869184/th₀ := by rw [le_div_iff₀ htr]; linarith
      have h₈ : r ≤ 3 := by nlinarith
      push_cast at h₄ ⊢; linarith

end Chord.AnalyticKernel.MeanBox
