module

public import HigherToposTheory.Chapter1.HomotopyGroupMultiplicativeTransport
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import all HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths

/-!
# Positive homotopy groups as a local system

The action of a path class is the Book's change of basepoint. A continuous map
induces a natural transformation into the pullback of the target local system.
-/

public section

open CategoryTheory
open scoped Topology Topology.Homotopy

universe u

namespace HigherToposTheory

variable {N : Type*} [Fintype N] {X : Type u} [TopologicalSpace X] {x y z : X}

/-- Homotopy relative to the endpoints preserves the actual change-of-basepoint map. -/
theorem homotopyGroupEquivOfPath_congr {γ δ : Path x y} (h : γ.Homotopic δ)
    (a : HomotopyGroup N X x) : homotopyGroupEquivOfPath γ a = homotopyGroupEquivOfPath δ a :=
  Quotient.inductionOn a fun f ↦ Quotient.sound (GenLoop.homotopic_transport_of_path_homotopic h f)

@[simp] theorem homotopyGroupEquivOfPath_refl_apply (a : HomotopyGroup N X x) :
    homotopyGroupEquivOfPath (Path.refl x) a = a :=
  Quotient.inductionOn a fun f ↦ Quotient.sound (GenLoop.homotopic_transport_refl f).symm

theorem homotopyGroupEquivOfPath_trans_apply (γ : Path x y) (δ : Path y z)
    (a : HomotopyGroup N X x) :
    homotopyGroupEquivOfPath (γ.trans δ) a =
      homotopyGroupEquivOfPath δ (homotopyGroupEquivOfPath γ a) :=
  Quotient.inductionOn a fun f ↦ Quotient.sound (GenLoop.homotopic_transport_trans γ δ f).symm

/-- The positive homotopy group at a point, functorial in its path class. -/
@[expose] noncomputable def homotopyGroupLocalSystem (X : Type u) [TopologicalSpace X] (j : ℕ) :
    FundamentalGroupoid X ⥤ GrpCat.{u} where
  obj x := GrpCat.of (π_ (j + 1) X x.as)
  map {x y} := Quotient.lift (fun γ : Path x.as y.as ↦
    GrpCat.ofHom (homotopyGroupMulEquivOfPath γ j).toMonoidHom)
    (fun _ _ h ↦ GrpCat.ext (homotopyGroupEquivOfPath_congr h))
  map_id _ := GrpCat.ext homotopyGroupEquivOfPath_refl_apply
  map_comp := by
    rintro _ _ _ ⟨γ⟩ ⟨δ⟩
    exact GrpCat.ext (homotopyGroupEquivOfPath_trans_apply γ δ)

@[simp] theorem homotopyGroupLocalSystem_obj (j : ℕ) (x : FundamentalGroupoid X) :
    (homotopyGroupLocalSystem X j).obj x = GrpCat.of (π_ (j + 1) X x.as) := rfl

/-- Evaluation of the local system on a specified representative path. -/
@[simp] theorem homotopyGroupLocalSystem_map_mk (γ : Path x y) (j : ℕ) :
    (homotopyGroupLocalSystem X j).map (FundamentalGroupoid.fromPath ⟦γ⟧) =
      GrpCat.ofHom (homotopyGroupMulEquivOfPath γ j).toMonoidHom := rfl

/-- Postcomposition by a continuous map commutes with transport in positive homotopy groups. -/
@[expose] noncomputable def homotopyGroupLocalSystemMap {Y : Type u} [TopologicalSpace Y]
    (F : C(X, Y)) (j : ℕ) :
    homotopyGroupLocalSystem X j ⟶ FundamentalGroupoid.map F ⋙ homotopyGroupLocalSystem Y j where
  app x := GrpCat.ofHom (homotopyGroupMap F x.as j)
  naturality := by
    rintro _ _ ⟨γ⟩
    exact GrpCat.ext (homotopyGroupMap_equivOfPath F γ j)

@[simp] theorem homotopyGroupLocalSystemMap_app {Y : Type u} [TopologicalSpace Y]
    (F : C(X, Y)) (j : ℕ) (x : FundamentalGroupoid X) :
    (homotopyGroupLocalSystemMap F j).app x = GrpCat.ofHom (homotopyGroupMap F x.as j) := rfl

end HigherToposTheory
