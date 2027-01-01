module

public import JsonLib.Internal.Machine
public import JsonLib.Internal.Packed
public import JsonLib.Internal.Marks
public import JsonLib.Internal.Scan
public import JsonLib.Internal.Index
public import JsonLib.Internal.Text
public import JsonLib.Internal.Digits
public import JsonLib.Internal.NumberScan
public import JsonLib.Number
public import JsonLib.Compare
public import JsonLib.OfFloat
public import JsonLib.Types
public import JsonLib.Options
public import JsonLib.Errors
public import JsonLib.Doc
public import JsonLib.Members
public import JsonLib.Reader
public import JsonLib.Lines
public import JsonLib.Json
public import JsonLib.Internal.Entries
public import JsonLib.Internal.Direct
public import JsonLib.Internal.DirectProof
public import JsonLib.Read
public import JsonLib.Edit
public import JsonLib.Pointer
public import JsonLib.Equal
public import JsonLib.Internal.Write
public import JsonLib.Write
public import JsonLib.Internal.FromText
public import JsonLib.FromJson
public import JsonLib.FromTree
public import JsonLib.Fields
public import JsonLib.Internal.FromFields
public import JsonLib.Internal.FromVariants
public import JsonLib.Internal.Cursor
public import JsonLib.Internal.TextWindow
public import JsonLib.Internal.FieldsWindow
public import JsonLib.Deriving
public import JsonLib.DerivingToJson
public import JsonLib.Internal.Append
public import JsonLib.ToJson
public import JsonLib.Internal.Object
public import JsonLib.Fixed
public import JsonLib.TreeMap
public import JsonLib.Literals
public import JsonLib.Canonical
public import JsonLib.Stream

/-!
# JsonLib

JSON reading and writing for Lean. Use typed data when you know the shape, an indexed `Doc` for selected values and
original input bytes, or a `Json` tree to construct and edit values. Streaming readers work with documents, JSON Lines,
and array elements.

The [JsonLib guide](../usage/) groups the public operations by task and gives their guarantees. `JsonLib.Interop`
provides conversions for Lean's core JSON types. Names in `JsonLib.Internal` and `JsonLib.Deriving` are implementation
details.
-/
