# Third-party Lean sources

The following directories contain unmodified Lean modules. Their original
copyright and attribution text is retained. File digests and topological
order are in [upstream.sha256](Pilot/upstream.sha256).

- PaperLib, from Google DeepMind's [Formal Papers v4.36.0](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Topology/BorsukUlam).
  Eight modules supply the Euclidean Borsuk–Ulam theorem.
  [Apache License 2.0](PaperLib/LICENSE).
- The Tau Ceti contributors, [TauCeti d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti).
  Three modules supply equivariant homotopy and ball actions.
  [Apache License 2.0](TauCeti/LICENSE).

Mathlib is a Lake dependency pinned in [lakefile.toml](lakefile.toml).
