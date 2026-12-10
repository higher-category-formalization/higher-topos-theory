module

public import HigherToposTheory.Chapter1.EdgeHomotopies
public import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Edge homotopy and opposition

Reversing a simplex exchanges the first and last faces of a triangle.
It exchanges the two endpoint conventions for homotopy, and the
conventions agree in a quasicategory (HTT Remark 1.2.3.6).
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- Reverse an edge in the actual opposite simplicial set. -/
@[expose]
def opEdge (f : SSet.Edge x y) :
    SSet.Edge (X := X.op) (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
  SSet.Edge.mk (SSet.opObjEquiv.symm f.edge)
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 2).rev = 0 from rfl,
      SSet.Edge.tgt_eq])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 2).rev = 1 from rfl,
      SSet.Edge.src_eq])

@[simp]
theorem opEdge_edge (f : SSet.Edge x y) :
    (opEdge f).edge = SSet.opObjEquiv.symm f.edge := rfl

private theorem opEdge_id (x : X _⦋0⦌) :
    opEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv (X := X).symm x) := by
  apply SSet.Edge.ext
  simp only [opEdge_edge, SSet.Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
    show (0 : Fin 1).rev = 0 from rfl]

/-- A homotopy of parallel edges with the degenerate edge at their common source. -/
@[expose]
def SourceHomotopic (f g : SSet.Edge x y) : Prop :=
  Nonempty (SSet.Edge.CompStruct (SSet.Edge.id x) f g)

private def opTriangle {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct f g h) :
    SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h) :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm t.simplex)
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge])
    (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge])

private def unopTriangle {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct (opEdge g) (opEdge f) (opEdge h)) :
    SSet.Edge.CompStruct f g h :=
  SSet.Edge.CompStruct.mk (SSet.opObjEquiv t.simplex)
    (by simp only [SSet.δ_opObjEquiv, show (2 : Fin 3).rev = 0 from rfl,
      t.d₀, opEdge_edge, Equiv.apply_symm_apply])
    (by simp only [SSet.δ_opObjEquiv, show (0 : Fin 3).rev = 2 from rfl,
      t.d₂, opEdge_edge, Equiv.apply_symm_apply])
    (by simp only [SSet.δ_opObjEquiv, show (1 : Fin 3).rev = 1 from rfl,
      t.d₁, opEdge_edge, Equiv.apply_symm_apply])

/-- Source-side homotopy is target-side homotopy of the reversed edges.
The comparison holds in any simplicial set. -/
theorem sourceHomotopic_iff_targetHomotopic_op (f g : SSet.Edge x y) :
    SourceHomotopic f g ↔ TargetHomotopic (opEdge f) (opEdge g) := by
  constructor
  · rintro ⟨t⟩
    exact ⟨by simpa only [opEdge_id] using opTriangle t⟩
  · rintro ⟨t⟩
    exact ⟨unopTriangle (by simpa only [opEdge_id] using t)⟩

/-- The two endpoint conventions give the same homotopy relation on the
parallel edges of a quasicategory. -/
theorem targetHomotopic_iff_sourceHomotopic [SSet.Quasicategory X] (f g : SSet.Edge x y) :
    TargetHomotopic f g ↔ SourceHomotopic f g :=
  ⟨Nonempty.map SSet.Edge.HomotopyL.homotopyR, Nonempty.map SSet.Edge.HomotopyR.homotopyL⟩

/-- Opposition preserves and reflects the edge homotopy relation in a
quasicategory (HTT Remark 1.2.3.6). -/
theorem targetHomotopic_iff_op [SSet.Quasicategory X] (f g : SSet.Edge x y) :
    TargetHomotopic f g ↔ TargetHomotopic (opEdge f) (opEdge g) :=
  (targetHomotopic_iff_sourceHomotopic f g).trans (sourceHomotopic_iff_targetHomotopic_op f g)

end HigherToposTheory
