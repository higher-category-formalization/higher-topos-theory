module

public import Mathlib.AlgebraicTopology.Quasicategory.CompStruct

/-!
# Homotopy of edges with fixed endpoints

HTT Proposition 1.2.3.5 uses triangles whose edge between the two target
vertices is degenerate. These homotopies agree with the corresponding
homotopies in the truncation to dimension two.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A homotopy of parallel edges with the degenerate edge at their common target. -/
def TargetHomotopic {X : SSet.{u}} {x y : X _⦋0⦌} (f g : SSet.Edge x y) : Prop :=
  Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id y) g)

/-- HTT Proposition 1.2.3.5. Target-side homotopy of parallel edges in an
arbitrary quasicategory is an equivalence relation. -/
theorem targetHomotopic_equivalence {X : SSet.{u}} [SSet.Quasicategory X]
    (x y : X _⦋0⦌) : Equivalence (TargetHomotopic (x := x) (y := y)) where
  refl f := SSet.Truncated.HomotopicL.refl (f := f)
  symm h := SSet.Truncated.HomotopicL.symm h
  trans h₁ h₂ := SSet.Truncated.HomotopicL.trans h₁ h₂

/-- Target-side homotopy as a setoid on edges with fixed endpoints. -/
def targetHomotopySetoid {X : SSet.{u}} [SSet.Quasicategory X] (x y : X _⦋0⦌) :
    Setoid (SSet.Edge x y) :=
  ⟨TargetHomotopic, targetHomotopic_equivalence x y⟩

/-- The homotopy classes of edges from `x` to `y`. -/
abbrev TargetHomotopyClass {X : SSet.{u}} [SSet.Quasicategory X] (x y : X _⦋0⦌) :=
  Quotient (targetHomotopySetoid x y)

namespace TargetHomotopyClass

variable {X : SSet.{u}} [SSet.Quasicategory X] {x y z : X _⦋0⦌}

/-- The homotopy class of an edge with specified endpoints. -/
def ofEdge (f : SSet.Edge x y) : TargetHomotopyClass x y :=
  Quotient.mk _ f

/-- Compose two homotopy classes via any chosen composite of representatives. -/
noncomputable def comp : TargetHomotopyClass x y → TargetHomotopyClass y z →
    TargetHomotopyClass x z :=
  Quotient.map₂ SSet.Edge.comp (fun f f' hf g g' hg ↦
    ⟨(f.compStruct g).unique (f'.compStruct g') hf.some hg.some⟩)

/-- HTT Proposition 1.2.3.7. Any composition triangle computes the product
of the two edge classes, so the operation is independent of the filler. -/
theorem comp_of_triangle {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (t : SSet.Edge.CompStruct f g h) :
    (ofEdge f).comp (ofEdge g) = ofEdge h :=
  Quotient.sound (show TargetHomotopic (f.comp g) h from
    ⟨(f.compStruct g).unique t (.compId f) (.compId g)⟩)

end TargetHomotopyClass

/-- The category π(C) of HTT Proposition 1.2.3.8. Its vertices and edge
homotopies are already present in the truncation through dimension two. -/
abbrev EdgeHomotopyCategory (X : SSet.{u}) :=
  SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)

namespace EdgeHomotopyCategory

variable {X : SSet.{u}}

/-- Objects of the edge-homotopy category are the vertices of the quasicategory. -/
def vertexEquiv : EdgeHomotopyCategory X ≃ X _⦋0⦌ where
  toFun := fun x ↦ x.pt
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [SSet.Quasicategory X]

/-- Morphisms of the edge-homotopy category are the target-side homotopy classes. -/
def homEquiv (x y : EdgeHomotopyCategory X) :
    (x ⟶ y) ≃ TargetHomotopyClass (X := X) x.pt y.pt :=
  Equiv.refl _

/-- The identity morphism corresponds to the class of the degenerate edge. -/
theorem homEquiv_id (x : EdgeHomotopyCategory X) :
    homEquiv x x (𝟙 x) = TargetHomotopyClass.ofEdge (SSet.Edge.id (X := X) x.pt) :=
  rfl

/-- Categorical composition agrees with composition of edge-homotopy classes. -/
theorem homEquiv_comp {x y z : EdgeHomotopyCategory X} (f : x ⟶ y) (g : y ⟶ z) :
    homEquiv x z (f ≫ g) = (homEquiv x y f).comp (homEquiv y z g) := by
  obtain ⟨f, rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective f
  obtain ⟨g, rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective g
  let t := SSet.Truncated.Edge.compStruct f g
  rw [t.homotopyCategory₂_fac]
  exact (TargetHomotopyClass.comp_of_triangle (SSet.Edge.CompStruct.ofTruncated t)).symm

end EdgeHomotopyCategory

end HigherToposTheory
