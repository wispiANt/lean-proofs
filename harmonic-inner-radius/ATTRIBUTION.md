# Source attribution

The redistributed sources retain their upstream licenses and copyright notices. The license texts are in [PaperLib](vendor/PaperLib/LICENSE) and [Tau Ceti](vendor/TauCeti/LICENSE). Neither upstream root contains a NOTICE file.

* [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib) supplies 32 modules. The root Lake file builds this library. Challenge specializes the definitions to the disk, and Solution proves equality with PaperLib’s quantities.
* [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti) supply 579 modules in the included source archive. The solution builds the local modules directly. Challenge imports Mathlib alone. No paper-specific module is required.

Of the 611 redistributed source files, 605 are byte-identical to the pinned upstream sources. All upstream author and proof credits are preserved. The links below give the original files and full upstream author credits for every modified file.

* [PaperLib/Analysis/Complex/Schwarzian/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Complex/Schwarzian/Basic.lean) — anonymous checks given private names.
* [PaperLib/Analysis/Nevanlinna/LogDeriv.lean](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Nevanlinna/LogDeriv.lean) — anonymous checks given private names.
* [TauCeti/Analysis/Complex/Conformal/DiscInjection.lean](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Complex/Conformal/DiscInjection.lean) — anonymous checks given private names.
* [TauCeti/Analysis/Complex/Conformal/Poincare/Topology.lean](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Complex/Conformal/Poincare/Topology.lean) — anonymous checks given private names.
* [PaperLib/Analysis/Complex/HyperbolicDomain/Density.lean](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/Complex/HyperbolicDomain/Density.lean) — add direct imports and a proof of existence of a centered cover, use it for the same choice predicate, and expose the density definition. Proof irrelevance makes this choice definitionally equal to the original.
* [PaperLib/Analysis/HarmonicMapping/Schwarzian.lean](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/HarmonicMapping/Schwarzian.lean) — expose the harmonic Schwarzian and its norm without changing their formulas.
