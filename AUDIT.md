# Kernel and axiom checks

The dependency closure contains 49 local proof modules. The [Lean output](audit/types-and-axioms.txt) records 343 explicit theorems and 18 selected definitions or structures. Each recorded item was queried with #check and #print axioms. The list excludes automatically generated recursors. The allowed set consists of propext, Classical.choice and Quot.sound. See the [declaration inventory](audit/inventory.json) for each actual subset and [module receipts](audit/kernel.json) for source hashes and local replay dates. Some support modules were replayed in earlier builds. The query run covers the combined import graph. Polar supplies spectral lemmas. SectorPolar supplies root geometry.

FirstThree and Distribution are unconditional for their stated parameter ranges. DiskBridge and OrderLink expose their witness, finite comparison and analytic inputs. The ranking tables have no end-to-end Lean proof.

The checker runs as a separate process with the same Lean kernel implementation. Neither a release signature nor external verification is implied. The reproduction command fresh additionally replays the designated root modules with their imported environments rebuilt by the checker.

## Fresh replay

[Recorded checks](audit/fresh.json) list the actual fresh entry points for this build. Each replays the imported proof graph. Earlier support-module receipt dates are retained separately. The sources and external arithmetic tables can be verified without relying on these records.
