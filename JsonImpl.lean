/-
`JsonImpl`: a copy of the JSON parser and printers of `Lean.Data.Json` in which every
`partial` definition is re-declared so as to possess defining equations.

The data types `Lean.Json` and `Lean.JsonNumber` are those of the toolchain; only functions
are copied. The correspondence with the toolchain text is checked by `scripts/check_copy.py`.
-/
import JsonImpl.ParsecOrder
import JsonImpl.TreeMapWf
import JsonImpl.Number
import JsonImpl.Parser
import JsonImpl.Printer
