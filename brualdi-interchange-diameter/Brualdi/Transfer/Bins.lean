module

public import Brualdi.Transfer.Partition
public import Brualdi.Packing

@[expose] public section

namespace BipartiteFeedback

open Brualdi.Partition Finset
variable {r c m : ℕ}

def restrictRows (f : Alloc r m) (k : Fin m) (P : Fin c → Finset (Fin r)) (x : Fin c) :=
  (P x).filter fun i => f i = k

end BipartiteFeedback
