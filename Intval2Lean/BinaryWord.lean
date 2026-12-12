import Lean.Elab.Term

namespace Intval2Lean.BinaryWord
open Lean Elab Term

private structure Sidecar where
  path : System.FilePath
  modified : IO.FS.SystemTime
  bytes : ByteArray

/-- Each module snapshots the current sidecar. The data never enter an olean
environment extension. The elaborated declarations contain ordinary Nat literals. -/
private initialize sidecarCache : EnvExtension (Option Sidecar) ←
  registerEnvExtension (pure none)

private def sidecarBytes (path : System.FilePath) : TermElabM ByteArray := do
  let info ← path.metadata
  if let some cached := sidecarCache.getState (← getEnv) then
    if cached.path == path && cached.modified == info.modified &&
        cached.bytes.size == info.byteSize.toNat then return cached.bytes
  let bytes ← IO.FS.readBinFile path
  unless bytes.size == info.byteSize.toNat do throwError "sidecar size changed while reading {path}"
  modifyEnv fun env => sidecarCache.setState env (some ⟨path, info.modified, bytes⟩)
  return bytes

/-- Balanced conversion bounds the size of the intermediate integers. -/
private partial def bigEndianNat (bytes : ByteArray) (start count : Nat) : Nat := Id.run do
  if count ≤ 8 then
    let mut acc : UInt64 := 0
    for pos in [start:start+count] do acc := (acc <<< 8) + bytes[pos]!.toUInt64
    return acc.toNat
  let mid := count / 2
  return (bigEndianNat bytes start mid <<< (8 * (count-mid))) +
    bigEndianNat bytes (start+mid) (count-mid)

/-- Embed one unsigned big-endian byte field at a zero-based offset. Resolve
the file relative to the current Lean source, just as `include_str` does. -/
elab "word_at% " file:str offset:num count:num : term => do
  let source := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let path := source.parent.getD "." / file.getString
  let bytes ← sidecarBytes path
  let start := offset.getNat
  let size := count.getNat
  unless start + size ≤ bytes.size do
    throwErrorAt count "field at byte {start} with length {size} exceeds {bytes.size}-byte sidecar {path}"
  return mkRawNatLit (bigEndianNat bytes start size)

end Intval2Lean.BinaryWord
