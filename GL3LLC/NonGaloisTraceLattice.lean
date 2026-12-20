import GL3LLC.CheckNonGaloisTraceLattice

/-!
Non-Galois trace lattices for the stationary cubic argument.

The proof is developed and checked in `CheckNonGaloisTraceLattice`; this file is the
production-facing namespace and exports only the proved interfaces needed by the
stationary-qc construction.
-/

namespace GL3LLC.NonGaloisTraceLattice

open LanglandsFirstMainLemma

alias trace_mem_lattice_floor_of_traceDual :=
  CheckNonGaloisTraceLattice.trace_mem_lattice_floor_of_traceDual

alias traceDual_lattice_zero_of_separable :=
  CheckNonGaloisTraceLattice.traceDual_lattice_zero_of_separable

alias trace_mem_lattice_floor_of_separable :=
  CheckNonGaloisTraceLattice.trace_mem_lattice_floor_of_separable

alias trace_mem_lattice_floor_of_separable_stationary :=
  CheckNonGaloisTraceLattice.trace_mem_lattice_floor_of_separable_stationary

end GL3LLC.NonGaloisTraceLattice
