module
public import KSUrectFinish
public import KSUforce

@[expose] public section

/-!
Uniform resistance of the warning process to a small adversarial deletion.

A failure supplies a closed collection of late arrivals, with a tunable
lower bound on each component size. The collection includes its activating
rows and the full attachment exposure uses undirected edge coordinates.
The proof first excludes dense sets with many exceptional attachments,
then counts near-alternating role assignments on the remaining sets.
Only the two stable scalar branches determine the limiting rate.
-/
namespace U

theorem robust_all {c : ℝ} (hc : 0 < c) (hne : c ≠ Real.exp 1) : Robust c :=
  URect.robust_of_extract hc hne (fun hd hz he => URect.force hc hd hz he)

#print axioms robust_all
end U
