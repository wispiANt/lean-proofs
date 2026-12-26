module

public import FourPSD.Values
public import FourPSD.Blocks

@[expose] public section

noncomputable section
namespace Four.Cert
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "Operator" => E →L[ℝ] E

private lemma rawZ (P : Path E) (i j : Idx) : raw P 0 i j = ⟪v P i, v P j⟫ := rfl

private theorem goodWord (P : Path E) (k : ℕ) (a b p q : Fin 3 → Idx)
    (I J K L : Path E → Operator) (hI : ∀ T, (I T).IsPositive) (hJ : ∀ T, (J T).IsPositive)
    (hK : ∀ T, (K T).IsPositive) (hL : ∀ T, (L T).IsPositive)
    (hw : ∀ T i j, raw T k i j = ‖I T * J T * K T * L T‖ * ⟪v T i, v T j⟫)
    (hp : ∀ T i, v T (p i) = J T (I T (v T (a i))))
    (hq : ∀ T i, v T (q i) = K T (L T (v T (b i)))) :
    Good (fun i j => ev (env P) (blk (fun i j => e k (a i) (a j))
      (fun i j => e 0 (p i) (q j)) (fun i j => e k (b i) (b j)) i j)) := by
  have h (T : Path E) := Good.N (hI T) (hJ T) (hK T) (hL T)
    (fun i => v T (a i)) (fun i => v T (b i))
  convert Good.add (h P) (h P.rev) using 1
  funext i j
  cases i <;> cases j <;> simp only [blk, block, Sum.elim_inl, Sum.elim_inr,
    ev_e, hw, rawZ, hp, hq]

private theorem goodPal (P : Path E) (k : ℕ) (a p : Fin 3 → Idx)
    (I J : Path E → Operator) (hI : ∀ T, (I T).IsPositive) (hJ : ∀ T, (J T).IsPositive)
    (hw : ∀ T i j, raw T k i j = ‖I T * J T * J T * I T‖ * ⟪v T i, v T j⟫)
    (hp : ∀ T i, v T (p i) = J T (I T (v T (a i)))) :
    Good (fun i j => ev (env P) (e k (a i) (a j) - e 0 (p i) (p j))) := by
  have h (T : Path E) := Good.pal (hI T) (hJ T) (fun i => v T (a i))
  convert Good.add (h P) (h P.rev) using 1
  funext i j
  simp only [ev_sub, ev_e, hw, rawZ, hp]
  ring

private lemma armAA (P : Path E) (n : Fin 3) :
    v P (pAAAA n) = P.A (P.A (v P (endA n))) := by
  fin_cases n
  · change P.A (P.u) = P.A (P.A (P.x))
    rw [P.ax]
  · change P.u = P.A (P.A (P.r))
    rw [P.ar, P.ax]
  · rfl

private lemma armBB (P : Path E) (n : Fin 3) :
    v P (pBBBB n) = P.B (P.B (v P (endB n))) := by
  fin_cases n
  · change P.B (P.p) = P.B (P.B (P.u))
    rw [P.bu]
  · change P.B (P.r) = P.B (P.B (P.q))
    rw [P.bq]
  · rfl

private lemma armBA (P : Path E) (n : Fin 3) :
    v P (qAAAB n) = P.A (P.B (v P (endB n))) := by
  fin_cases n
  · change P.A (P.p) = P.A (P.B (P.u))
    rw [P.bu]
  · change P.x = P.A (P.B (P.q))
    rw [P.bq, P.ar]
  · rfl

private lemma armAB (P : Path E) (n : Fin 3) :
    v P (qAABA n) = P.B (P.A (v P (endA n))) := by
  fin_cases n
  · change P.p = P.B (P.A (P.x))
    rw [P.ax, P.bu]
  · change P.B (P.x) = P.B (P.A (P.r))
    rw [P.ar]
  · rfl

private lemma armCB (P : Path E) (n : Fin 3) :
    v P (qAABC n) = P.B (P.C (v P (endC n))) := by
  fin_cases n
  · change P.r = P.B (P.C (P.v))
    rw [P.cv, P.bq]
  · change P.B (P.s) = P.B (P.C (P.p))
    rw [P.cp]
  · rfl

private lemma armDB (P : Path E) (n : Fin 3) :
    v P (qAABD n) = P.B (P.D (v P (endD n))) := by
  fin_cases n
  · change P.B (P.v) = P.B (P.D (P.y))
    rw [P.dy]
  · change P.B (P.y) = P.B (P.D (P.s))
    rw [P.ds]
  · rfl

private lemma armAC (P : Path E) (n : Fin 3) :
    v P (qABCA n) = P.C (P.A (v P (endA n))) := by
  fin_cases n
  · change P.C (P.u) = P.C (P.A (P.x))
    rw [P.ax]
  · change P.C (P.x) = P.C (P.A (P.r))
    rw [P.ar]
  · rfl

theorem goodNAAAA (P : Path E) : Good (fun i j => ev (env P) (bNAAAA i j)) :=
  goodPal P 1 endA pAAAA Path.A Path.A Path.hA Path.hA
    (fun _ _ _ => rfl) armAA

theorem goodNBBBB (P : Path E) : Good (fun i j => ev (env P) (bNBBBB i j)) :=
  goodPal P 2 endB pBBBB Path.B Path.B Path.hB Path.hB
    (fun _ _ _ => rfl) armBB

theorem goodNAAAB (P : Path E) : Good (fun i j => ev (env P) (bNAAAB i j)) :=
  goodWord P 3 endA endB pAAAB qAAAB Path.A Path.A Path.A Path.B
    Path.hA Path.hA Path.hA Path.hB (fun _ _ _ => rfl) armAA armBA

theorem goodNAABA (P : Path E) : Good (fun i j => ev (env P) (bNAABA i j)) :=
  goodWord P 4 endA endA pAABA qAABA Path.A Path.A Path.B Path.A
    Path.hA Path.hA Path.hB Path.hA (fun _ _ _ => rfl) armAA armAB

theorem goodNAABB (P : Path E) : Good (fun i j => ev (env P) (bNAABB i j)) :=
  goodWord P 5 endA endB pAABB qAABB Path.A Path.A Path.B Path.B
    Path.hA Path.hA Path.hB Path.hB (fun _ _ _ => rfl) armAA armBB

theorem goodNABBA (P : Path E) : Good (fun i j => ev (env P) (bNABBA i j)) :=
  goodPal P 6 endA pABBA Path.A Path.B Path.hA Path.hB
    (fun _ _ _ => rfl) armAB

theorem goodNABAB (P : Path E) : Good (fun i j => ev (env P) (bNABAB i j)) :=
  goodWord P 7 endA endB pABAB qABAB Path.A Path.B Path.A Path.B
    Path.hA Path.hB Path.hA Path.hB (fun _ _ _ => rfl) armAB armBA

theorem goodNAABC (P : Path E) : Good (fun i j => ev (env P) (bNAABC i j)) :=
  goodWord P 8 endA endC pAABC qAABC Path.A Path.A Path.B Path.C
    Path.hA Path.hA Path.hB Path.hC (fun _ _ _ => rfl) armAA armCB

theorem goodNAABD (P : Path E) : Good (fun i j => ev (env P) (bNAABD i j)) :=
  goodWord P 9 endA endD pAABD qAABD Path.A Path.A Path.B Path.D
    Path.hA Path.hA Path.hB Path.hD (fun _ _ _ => rfl) armAA armDB

theorem goodNABBC (P : Path E) : Good (fun i j => ev (env P) (bNABBC i j)) :=
  goodWord P 10 endA endC pABBC qABBC Path.A Path.B Path.B Path.C
    Path.hA Path.hB Path.hB Path.hC (fun _ _ _ => rfl) armAB armCB

theorem goodNABBD (P : Path E) : Good (fun i j => ev (env P) (bNABBD i j)) :=
  goodWord P 11 endA endD pABBD qABBD Path.A Path.B Path.B Path.D
    Path.hA Path.hB Path.hB Path.hD (fun _ _ _ => rfl) armAB armDB

theorem goodNBABC (P : Path E) : Good (fun i j => ev (env P) (bNBABC i j)) :=
  goodWord P 12 endB endC pBABC qBABC Path.B Path.A Path.B Path.C
    Path.hB Path.hA Path.hB Path.hC (fun _ _ _ => rfl) armBA armCB

theorem goodNABCA (P : Path E) : Good (fun i j => ev (env P) (bNABCA i j)) :=
  goodWord P 13 endA endA pABCA qABCA Path.A Path.B Path.C Path.A
    Path.hA Path.hB Path.hC Path.hA (fun _ _ _ => rfl) armAB armAC

end Four.Cert
