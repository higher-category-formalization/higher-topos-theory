module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Homotopy invariance for induced fundamental group maps

An unbased homotopy may move the image of the basepoint. The component of the induced
natural isomorphism at that basepoint gives the conjugation between the two target groups.
-/

public section

open CategoryTheory

namespace HigherToposTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Moving the source basepoint along a path and the target basepoint along its image
preserves bijectivity of the induced fundamental group map. -/
theorem fundamentalGroup_map_bijective_iff_of_path (f : C(X, Y)) {x x' : X} (p : Path x x') :
    Function.Bijective (FundamentalGroup.map f x) ↔
      Function.Bijective (FundamentalGroup.map f x') := by
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let e' := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map f.continuous)
  have h : FundamentalGroup.map f x' ∘ e = e' ∘ FundamentalGroup.map f x := by
    funext a
    apply End.ext
    exact (FundamentalGroupoid.map f).map_conj
      ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x')).symm
        (Path.Homotopic.Quotient.mk p)) a
  calc
    _ ↔ Function.Bijective (e' ∘ FundamentalGroup.map f x) :=
      (e'.bijective.of_comp_iff' _).symm
    _ ↔ Function.Bijective (FundamentalGroup.map f x' ∘ e) := by rw [h]
    _ ↔ _ := Function.Bijective.of_comp_iff _ e.bijective

/-- Homotopic maps induce simultaneously bijective fundamental group maps at the same
source basepoint, using each map's own image basepoint in the target. -/
theorem fundamentalGroup_map_bijective_iff_of_homotopic {f g : C(X, Y)}
    (h : f.Homotopic g) (x : X) :
    Function.Bijective (FundamentalGroup.map f x) ↔
      Function.Bijective (FundamentalGroup.map g x) := by
  obtain ⟨H⟩ := h
  let η := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  let e := (asIso η).app (FundamentalGroupoid.mk x)
  have hmap : (FundamentalGroup.map g x : FundamentalGroup X x → _) =
      e.conj ∘ FundamentalGroup.map f x := by
    funext p
    apply End.homEquiv.injective
    change (FundamentalGroupoid.map g).map p.asHom = (e.conj
      ((FundamentalGroupoid.map f).mapEnd _ p)).asHom
    rw [Iso.conj_apply_asHom]
    change _ = e.inv ≫ (FundamentalGroupoid.map f).map p.asHom ≫ e.hom
    have hnaturality :
        (FundamentalGroupoid.map f).map p.asHom ≫ e.hom =
          e.hom ≫ (FundamentalGroupoid.map g).map p.asHom :=
      η.naturality p.asHom
    rw [hnaturality, e.inv_hom_id_assoc]
  rw [hmap]
  exact (Function.Bijective.of_comp_iff' e.conj.bijective (FundamentalGroup.map f x)).symm

/-- A homotopy equivalence induces a bijection on fundamental groups at every basepoint. -/
theorem fundamentalGroup_map_bijective_of_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv X Y) (x : X) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let a := FundamentalGroupoid.mk x
  exact End.homEquiv.symm.bijective.comp
    ((E.fullyFaithfulFunctor.map_bijective a a).comp End.homEquiv.bijective)

variable {Z : Type*} [TopologicalSpace Z]

/-- Precomposing with a homotopy equivalence and then changing the composite by an unbased
homotopy preserves bijectivity on fundamental groups at the corresponding source points. -/
theorem fundamentalGroup_map_bijective_iff_of_homotopic_comp_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv X Y) {f : C(X, Z)} {g : C(Y, Z)}
    (h : f.Homotopic (g.comp e.toFun)) (x : X) :
    Function.Bijective (FundamentalGroup.map f x) ↔
      Function.Bijective (FundamentalGroup.map g (e x)) := by
  rw [fundamentalGroup_map_bijective_iff_of_homotopic h x]
  have hcomp : (FundamentalGroup.map (g.comp e.toFun) x : FundamentalGroup X x → _) =
      FundamentalGroup.map g (e x) ∘ FundamentalGroup.map e.toFun x := by
    funext p
    exact End.homEquiv.injective
      (Path.Homotopic.Quotient.map_comp (p := p.toPath) (f := e.toFun) (g := g))
  rw [hcomp]
  exact Function.Bijective.of_comp_iff _ (fundamentalGroup_map_bijective_of_homotopyEquiv e x)

end HigherToposTheory
