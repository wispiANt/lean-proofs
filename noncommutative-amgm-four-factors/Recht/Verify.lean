module

public import Recht.Gp
public import Recht.Hp
public import Recht.Gm
public import Recht.Hm
public import Recht.Words

@[expose] public section

namespace Recht.Four
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
theorem upper_check : blank (collect (diff 10000 1 Gp Hp)) = true := by decide +kernel
theorem lower_check : blank (collect (diff 2000 (-1) Gm Hm)) = true := by decide +kernel
