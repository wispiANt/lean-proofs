module
public import OneSymbol.Blocks

@[expose] public noncomputable section
namespace OneSymbol
open Finset MvPolynomial
variable {n k l : ℕ} {F : Finset (Fin n → Fin k)}
  {G : Subgroup (Equiv.Perm (Fin n))} {g : Equiv.Perm (Fin n)}

def renameSites (g : Equiv.Perm (Fin n)) : RF n l ≃+* RF n l :=
  IsFractionRing.ringEquivOfRingEquiv
    (renameEquiv ℚ (g.prodCongr (Equiv.refl (Fin l)))).toRingEquiv

theorem rename_generic (e : Letters k l) (i : Fin n) (a : Fin k) :
    renameSites g (generic e i a) = generic e (g i) a := by
  unfold generic
  rcases h : e a with _ | (_ | j)
  · simp [value]
  · simp [value]
  · unfold value
    unfold renameSites embed
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    simp [renameEquiv]

def pullWords (hF : StableWords G F) (hg : g ∈ G) : F ≃ F where
  toFun x := ⟨x.val ∘ g, hF _ (G.inv_mem hg) x.val x.property⟩
  invFun x := ⟨x.val ∘ g.symm, hF _ hg x.val x.property⟩
  left_inv x := by apply Subtype.ext; ext; simp
  right_inv x := by apply Subtype.ext; ext; simp

def move (g : Equiv.Perm (Fin n)) (f : Coeff (RF n l) n) : Coeff (RF n l) n :=
  fun S => renameSites g (f (S.map g.symm.toEmbedding))

def sendWeights (hF : StableWords G F) (hg : g ∈ G) (w : F → RF n l) : F → RF n l :=
  fun x => renameSites g (w (pullWords hF hg x))

theorem send_moment (hF : StableWords G F) (hg : g ∈ G) (w : F → RF n l)
    (V : Finset (Fin n)) (u : Tests n k (RF n l)) :
    moment (sendWeights hF hg w) V u =
      renameSites g (moment w (V.map g.symm.toEmbedding)
        (fun j a => (renameSites g).symm (u (g j) a))) := by
  unfold moment
  rw [map_sum]
  refine Fintype.sum_equiv (pullWords hF hg) _ _ ?_
  intro x
  rw [map_mul,prod_map,map_prod]
  congr 1
  apply prod_congr rfl
  intro i _
  simp [pullWords]

theorem map_complement (g : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    Vᶜ.map g.toEmbedding = (V.map g.toEmbedding)ᶜ := by
  ext i
  obtain ⟨j,rfl⟩ := g.surjective i
  change g.toEmbedding j ∈ _ ↔ g.toEmbedding j ∈ _
  simp

theorem move_layers (hF : StableWords G F) (hg : g ∈ G) (e : Letters k l)
    {f : Coeff (RF n l) n} (hf : f ∈ layers F (generic e)) :
    move g f ∈ layers F (generic e) := by
  intro d
  obtain ⟨w,hw,he⟩ := hf d
  refine ⟨sendWeights hF hg w, ?_, ?_⟩
  · intro V hv u
    rw [send_moment, hw _ (by simpa using hv), map_zero]
  intro V hv
  unfold move
  rw [map_complement, he _ (by simpa using hv), send_moment]
  have eq : (fun j a => (renameSites g).symm (generic e (g j) a)) = generic e := by
    funext j a
    rw [← rename_generic, RingEquiv.symm_apply_apply]
  rw [eq]

end OneSymbol
