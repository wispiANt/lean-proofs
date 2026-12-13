module

public import SarvateZhang.PackedCertificate
import all SarvateZhang.PackedCertificate

@[expose] public section

namespace SarvateZhang

variable {r : ℕ}

/-- Pack a square matrix one row at a time, keeping the intermediate
lists short even for the largest old orders. -/
def packSquare (bits : ℕ) (f : Fin r → Fin r → ℕ) : ℕ :=
  (List.ofFn fun i : Fin r => packVector bits (f i) <<< (bits * (r * i.val))).sum

theorem packSquare_eq (bits : ℕ) (f : Fin r → Fin r → ℕ) :
    packSquare bits f = packVector bits (fun i : Fin (r*r) =>
      let a : Fin r × Fin r := finProdFinEquiv.symm i
      f a.1 a.2) := by
  simp only [packSquare, packVector, List.sum_ofFn, Nat.shiftLeft_eq]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin r × Fin r ≃ Fin (r*r)), Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change _ = f x y * 2 ^ (bits * (y.val + r*x.val))
  rw [Nat.mul_add, pow_add, mul_assoc]

variable [NeZero r]

/-- Each number encodes a block by three base-r digits. -/
def readTriple (r : ℕ) [NeZero r] (t : ℕ) : List (Fin r) :=
  [Fin.ofNat r t, Fin.ofNat r (t/r), Fin.ofNat r (t/r/r)]

def tripleValue (r bits t : ℕ) : ℕ :=
  let x := t % r
  let y := t / r % r
  let z := t / r / r % r
  let w := fun a b => 1 <<< (bits * (b + r*a))
  w x y + (w x z + (w y x + (w y z + (w z x + w z y))))

omit [NeZero r] in
private theorem triple_events {x y z : Fin r} (h : [x,y,z].Nodup) :
    trianglePairEvents [x,y,z] = [finProdFinEquiv (x,y), finProdFinEquiv (x,z),
      finProdFinEquiv (y,x), finProdFinEquiv (y,z), finProdFinEquiv (z,x), finProdFinEquiv (z,y)] := by
  simp at h
  simp [trianglePairEvents, List.erase_cons, h.1.1, h.1.2, h.2]

def TripleAudit (r : ℕ) [NeZero r] (bits : ℕ) (l : List ℕ) (n p : ℕ) : Prop :=
  l.all (fun t => decide (readTriple r t).Nodup) = true ∧
  l.length = n ∧ (l.map (tripleValue r bits)).sum = p

variable {bits n p : ℕ} {l : List ℕ}

theorem TripleAudit.append {v : List ℕ} {m q : ℕ}
    (h : TripleAudit r bits l n p) (g : TripleAudit r bits v m q) :
    TripleAudit r bits (l ++ v) (n+m) (p+q) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨hd,he,hf⟩ := g
  simp [TripleAudit, ha, hb, hc, hd, he, hf, List.sum_append]

private theorem audit_events (ht : l.all (fun t => decide (readTriple r t).Nodup) = true) :
    ((l.map (readTriple r)).flatMap trianglePairEvents).length = 6 * l.length ∧
    packIndices bits ((l.map (readTriple r)).flatMap trianglePairEvents) =
      (l.map (tripleValue r bits)).sum := by
  induction l with
  | nil => simp [packIndices]
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true] at ht
    obtain ⟨hl, hp⟩ := ih ht.2
    rw [List.map_cons, List.flatMap_cons, show readTriple r t = [Fin.ofNat r t, Fin.ofNat r (t/r), Fin.ofNat r (t/r/r)] from rfl, triple_events (of_decide_eq_true ht.1)]
    constructor
    · simp [hl, Nat.mul_add, Nat.add_comm]; omega
    · unfold packIndices at hp ⊢
      rw [List.map_append, List.sum_append, hp, List.map_cons (f := tripleValue r bits), List.sum_cons]
      rfl

theorem batchFill {s k : ℕ} [NeZero (n+s)] {m : ℕ}
    (quota : Fin s → Fin s → ℕ) (h : TripleAudit (n+s) bits l m p)
    (hb : 0 < bits) (hk : k < 2^bits) (hq : ∀ x y, quota x y < 2^bits)
    (hlen : 6 * m < 2^bits)
    (he : p = packSquare bits (fun x y : Fin (n+s) =>
      if x = y then 0 else localMultiplicity k quota (finSumFinEquiv.symm x) (finSumFinEquiv.symm y))) :
    IsLocalFill k quota (certificateBlocks (decodeLocalCertificate (l.map (readTriple (n+s))))) := by
  obtain ⟨ht, hm, hp⟩ := h
  obtain ⟨hl, hc⟩ := audit_events (bits := bits) ht
  have hf : [l.map (readTriple (n+s))].flatten = l.map (readTriple (n+s)) := by simp
  have hv := localFill_of_packedCertificates (n := n) quota [l.map (readTriple (n+s))]
    hb hk hq (by
      rw [hf]
      apply List.all_eq_true.mpr
      intro u hu
      obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hu
      exact decide_eq_true ⟨of_decide_eq_true (List.all_eq_true.mp ht _ ht'), rfl⟩)
    (by rw [hf, hl, hm]; exact hlen)
    (by rw [packedTriangles_flatten, hf, hc, hp, he, packSquare_eq])
  rwa [hf] at hv

end SarvateZhang
