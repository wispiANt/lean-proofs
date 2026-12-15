module
public import Fusible.CAnchor

@[expose] public section
namespace FusibleNumber.TheoremC.GridProof
open GapA2 Cell Splits UpperChain UpperWire EnxLimit
noncomputable section

/-- Undo only successor frames lying strictly too high. The return includes
all chain coordinates; in particular it allows equality at a successor bottom. -/
theorem undo (f : ℚ) : ∀ X : {z : ℚ // IsFusible z}, 1 ≤ X.val →
    ∀ r, InW X.val r → f < X.val+1 → ∃ i F t, Chain X.val r i F t ∧ InW F t ∧ 1 ≤ F ∧
      hmax F ≤ hmax X.val ∧ f<F+1 ∧ (¬ IsSucc F ∨ F+1-2*gapOf F ≤ f) ∧ CS X.val r F t i 0 := by
  intro X
  induction X using wellFounded_lt.induction with
  | h X rec =>
    intro X1 r w top
    by_cases adm : ¬ IsSucc X.val ∨ X.val+1-2*gapOf X.val ≤ f
    · exact ⟨0,X.val,r,.nil _ _,w,X1,le_rfl,top,adm,CS.nil _ _⟩
    push Not at adm
    obtain ⟨G,t,st⟩ := step_exists X.property (by linarith) w
    have eq := st.succ_eq adm.1
    obtain ⟨hG,wt⟩ := step_next st
    have lt : G<X.val := by linarith [gapOf_pos G]
    have hg : hmax X.val = hmax G+1 := eq ▸ hmax_succ hG
    have gg : gapOf G = 2*gapOf X.val := by
      unfold gapOf; rw [hg,pow_succ (2:ℚ) (hmax G+1)]; field_simp
    have G1 : 1 ≤ G := by
      by_contra! bad
      have xne : X.val ≠ 1 := by intro e; exact R2.one_lim.2 (e ▸ adm.1)
      exact MonP.no_between hG R2.one_fus bad (by linarith [lt_of_le_of_ne X1 (Ne.symm xne)])
    obtain ⟨i,F,v,c,wv,F1,hm,tv,ad,cs⟩ := rec ⟨G,hG⟩ lt G1 t wt (by linarith [adm.2])
    change hmax F ≤ hmax G at hm
    have one : CS X.val r G t 1 0 := by
      intro τ
      have hh := step_cnt_succ st X.property adm.1 τ
      simpa using hh
    exact ⟨i+1,F,v,.cons st c,wv,F1,by omega,tv,ad,by simpa [Nat.add_comm 1 i] using one.comp cs⟩

theorem abs_to_scaled {F f t : ℚ} (p : Pw (F+1-f) (F+1-t)) : Pw (Edef F f) (Edef F t) := by
  intro τ hτ
  rw [RunLow32.cnt_edef] at hτ
  rw [RunLow32.cnt_edef,RunLow32.cnt_edef]
  have hh := p _ hτ
  rwa [show τ-1-((hmax F:ℤ)+1) = τ-((hmax F:ℤ)+1)-1 by ring]

/-- Counting on a power grid. The reference count after i shifts can be
smaller but never larger at the same threshold. A zero prefix on the reflected
side is handled by i≥1; equality at i=0 is dealt with by the caller. -/
theorem counts {B R d : ℚ} {i k : ℕ} (b0 : 0<B) (d0 : 0<d) (dk : d ≤ 1/2^k)
    (cs : ∀ τ : ℤ, cnt R τ = cnt d (τ-i) - i)
    (g : Grid B k ∨ (Grid (B-d) k ∧ (B≠d ∨ 1≤i))) : Pw B R := by
  intro τ hτ
  have cs' := cs τ
  have dτ := cnt_le_add d (τ-i) i
  rw [sub_add_cancel] at dτ
  have pos : 0<cnt d τ := by omega
  have neg : τ < -(k:ℤ) := by
    by_contra! ge
    have p : (2:ℚ)^(-(k:ℤ)) ≤ 2^τ := zpow_le_zpow_right₀ (by norm_num) ge
    rw [zpow_neg,zpow_natCast,← one_div] at p
    have := cnt_small d0 (dk.trans p); omega
  let n := (-(k:ℤ)-τ).toNat
  have ne : (n:ℤ) = -(k:ℤ)-τ := by dsimp [n]; omega
  have bound : cnt d τ ≤ n := by
    have hh := cnt_le_add d τ n
    rw [show τ+(n:ℤ) = -(k:ℤ) by omega] at hh
    have z0 := cnt_small d0 (j := -(k:ℤ)) (by rwa [zpow_neg,zpow_natCast,← one_div])
    omega
  rcases g with ⟨m,em⟩ | ⟨⟨m,em⟩,hz⟩
  · have mp : 0 < (m:ℚ) := by rw [em] at b0; exact (div_pos_iff_of_pos_right (by positivity)).mp b0
    obtain ⟨N,eN⟩ := Int.eq_ofNat_of_zero_le (show 0≤m by exact_mod_cast mp.le)
    subst m
    have Np : 1 ≤ N := by exact_mod_cast (show 0<(N:ℤ) by exact_mod_cast mp)
    rw [em,Int.cast_natCast,cnt_scale,show τ-1+(k:ℤ) = -((n+1:ℕ):ℤ) by omega,cnt_nat_neg N Np]
    omega
  · rcases eq_or_ne m 0 with eq|nz
    · subst m
      have eq : B=d := by simpa using sub_eq_zero.mp (by simpa using em : B-d=0)
      have hi := hz.resolve_left (not_not.mpr eq)
      have hh := cnt_le_add d (τ-i) (i-1)
      rw [show τ-(i:ℤ)+((i-1:ℕ):ℤ) = τ-1 by omega] at hh
      rw [eq]; omega
    · have mp : 0<m := by
        by_contra! bad
        have m1 : (m:ℚ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        have hh := div_le_div_of_nonneg_right m1 (by positivity : (0:ℚ) ≤ 2^k)
        rw [neg_div] at hh; linarith
      obtain ⟨N,eN⟩ := Int.eq_ofNat_of_zero_le mp.le
      subst m
      let D := d*2^k
      have D0 : 0<D := mul_pos d0 (by positivity)
      have D1 : D≤1 := (le_div_iff₀ (by positivity)).mp dk
      have ed : d = D/2^k := by dsimp [D]; field_simp
      have eb : B=((N:ℚ)+D)/2^k := by rw [add_div,← ed]; push_cast at em; linarith
      rw [eb,cnt_scale,cnt_split1 N _ (by omega) D D0 D1]
      have step := cnt_succ d (τ-1)
      rw [sub_add_cancel] at step
      have tailEq : cnt d (τ-1) = cnt D (τ-1+k) := by conv_lhs => rw [ed,cnt_scale]
      have pop := SE1.pc_pos' N (by omega)
      omega

/-- Geometric grid lemma for a designated point: either its absolute position
or its reflected difference is on the grid. No depth IH. -/
theorem certificate {u x r f : ℚ} {k : ℕ} (ih : IH u) (hx : IsFusible x) (x1 : 1≤x)
    (hr : IsFusible r) (ru : r<u) (wr : InW x r) (top : f<x+1) (hxk : hmax x ≤ k)
    (dg : x+1-r ≤ 1/2^k) (grid : Grid f k ∨ Grid (r-f) k) :
    ∃ i ≤ depth r, let F := Anchor.lastFrame x r i; let t := orbit i r
                   f=t ∨ (InW F t ∧ f<F+1 ∧ (¬ IsSucc F ∨ F+1-2*gapOf F ≤ f) ∧ Pw (Edef F f) (Edef F t)) := by
  obtain ⟨i,F,t,c,w,F1,hm,ft,ad,cs⟩ := undo f ⟨x,hx⟩ x1 r wr top
  obtain ⟨_,id,rt,fy⟩ := Anchor.prefixInfo c ih hx hr ru F1
  refine ⟨i,id,?_⟩
  dsimp only; rw [rt,fy]
  by_cases eq : f=t
  · exact Or.inl eq
  have b0 : 0 < F+1-f := by linarith
  have d0 : 0 < x+1-r := by linarith [wr.2]
  have gF := gridF (c.exact ih hx hr wr ru).1 (hm.trans hxk)
  refine Or.inr ⟨w,ft,ad,abs_to_scaled (counts b0 d0 dg (by simpa [CS] using cs) ?_)⟩
  rcases grid with gf|gd
  · exact Or.inl (gSub (gAdd gF (gOne _)) gf)
  · have g := gAdd (gSub gF (gridF hx hxk)) gd
    rw [show F-x+(r-f) = (F+1-f)-(x+1-r) by ring] at g
    refine Or.inr ⟨g,?_⟩
    cases i with
    | zero => left; change x=F at fy; change r=t at rt; intro e; apply eq; linarith
    | succ i => exact Or.inr (Nat.succ_pos _)

end
end FusibleNumber.TheoremC.GridProof
