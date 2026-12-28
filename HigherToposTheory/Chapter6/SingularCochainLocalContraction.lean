module

public import HigherToposTheory.Chapter6.SingularCochainStalk
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Homotopy.TopCat.Basic

import all HigherToposTheory.Chapter6.SingularCochainSheaf
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Local contraction and singular cohomology germs

Shrinking a neighborhood makes its inclusion homotopic to the constant map
at the center. Applied to a homotopy-invariant contravariant functor, this
identifies the neighborhood colimit with the value on a point.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace Topology

universe u

namespace HigherToposTheory.SingularCochainSheaf

private abbrev point := TopCat.of (PUnit.{u + 1})

private abbrev toPoint (X : TopCat.{u}) : X ⟶ point.{u} := TopCat.const PUnit.unit

private abbrev fromPoint {X : TopCat.{u}} (x : X) : point.{u} ⟶ X := TopCat.const x

private theorem exists_open_contraction {X : TopCat.{u}} (hX : LocallyContractibleSpace X)
    {x : X} (U : Opens X) (hx : x ∈ U) :
    ∃ (V : Opens X) (_ : x ∈ V) (i : V ⟶ U),
      Nonempty (TopCat.Homotopy ((Opens.toTopCat X).map i) (TopCat.const (⟨x, hx⟩ : U))) := by
  obtain ⟨W, hWU, hxW, y, ⟨H⟩⟩ := hX x (U : Set X) (U.isOpen.mem_nhds hx)
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.mp hxW
  let V' : Opens X := ⟨V, hV⟩
  let r : C(V', W) := ⟨fun z ↦ ⟨z.val, hVW z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let z : W := ⟨x, hVW hxV⟩
  let i : V' ⟶ U := homOfLE (hVW.trans hWU)
  let H' := H.compContinuousMap r
  let Hx := H.compContinuousMap (ContinuousMap.const V' z)
  exact ⟨V', hxV, i, ⟨H'.trans Hx.symm⟩⟩

private def pointRestriction (F : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}) {X : TopCat.{u}} (x : X) :
    F.obj (op point.{u}) ⟶ TopCat.Presheaf.stalk (X := X) ((Opens.toTopCat X).op ⋙ F) x :=
  F.map (toPoint ((Opens.toTopCat X).obj ⊤)).op ≫
    TopCat.Presheaf.Γgerm ((Opens.toTopCat X).op ⋙ F) x

private theorem pointRestriction_eq_germ (F : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X : TopCat.{u}} (x : X) (U : Opens X) (hx : x ∈ U) :
    pointRestriction F x = F.map (toPoint ((Opens.toTopCat X).obj U)).op ≫
      TopCat.Presheaf.germ ((Opens.toTopCat X).op ⋙ F) U x hx := by
  let i : U ⟶ ⊤ := homOfLE le_top
  unfold pointRestriction
  have h : (Opens.toTopCat X).map i ≫ toPoint ((Opens.toTopCat X).obj ⊤) =
      toPoint ((Opens.toTopCat X).obj U) :=
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  rw [← TopCat.Presheaf.map_germ_eq_Γgerm (i := i) _ x hx, ← Category.assoc]
  change (F.map _ ≫ F.map ((Opens.toTopCat X).map i).op) ≫ _ = _
  rw [← Functor.map_comp, ← op_comp, h]

private def evaluateGermAtPoint (F : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X : TopCat.{u}} (x : X) :
    TopCat.Presheaf.stalk (X := X) ((Opens.toTopCat X).op ⋙ F) x ⟶ F.obj (op point.{u}) :=
  colimit.desc ((OpenNhds.inclusion x).op ⋙ (Opens.toTopCat X).op ⋙ F)
    { pt := F.obj (op point.{u})
      ι :=
        { app := fun U ↦ F.map (fromPoint (X := (Opens.toTopCat X).obj U.unop.1) ⟨x, U.unop.2⟩).op
          naturality := fun U V f ↦ by
            change F.map ((Opens.toTopCat X).map f.unop).op ≫
              F.map (fromPoint (X := (Opens.toTopCat X).obj V.unop.1) ⟨x, V.unop.2⟩).op =
              F.map (fromPoint (X := (Opens.toTopCat X).obj U.unop.1) ⟨x, U.unop.2⟩).op ≫ 𝟙 _
            rw [← Functor.map_comp, Category.comp_id, ← op_comp]
            rfl } }

private theorem germ_evaluateGermAtPoint (F : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    {X : TopCat.{u}} (x : X) (U : Opens X) (hx : x ∈ U) :
    TopCat.Presheaf.germ ((Opens.toTopCat X).op ⋙ F) U x hx ≫ evaluateGermAtPoint F x =
      F.map (fromPoint (X := (Opens.toTopCat X).obj U) ⟨x, hx⟩).op :=
  colimit.ι_desc (F := (OpenNhds.inclusion x).op ⋙ (Opens.toTopCat X).op ⋙ F)
    _ (op (⟨U, hx⟩ : OpenNhds x))

/-- Locally contractible neighborhoods make the stalk of a homotopy-invariant
presheaf of this form canonically isomorphic to its value on a point. -/
def stalkIsoPoint (F : TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    (hF : ∀ {A B : TopCat.{u}} {f g : A ⟶ B}, TopCat.Homotopy f g → F.map f.op = F.map g.op)
    {X : TopCat.{u}} (hX : LocallyContractibleSpace X) (x : X) :
    F.obj (op (TopCat.of (PUnit.{u + 1}))) ≅ TopCat.Presheaf.stalk (X := X) ((Opens.toTopCat X).op ⋙ F) x where
  hom := pointRestriction F x
  inv := evaluateGermAtPoint F x
  hom_inv_id := by
    have ht : x ∈ (⊤ : Opens X) := trivial
    rw [pointRestriction_eq_germ F x ⊤ ht, Category.assoc, germ_evaluateGermAtPoint F x ⊤ ht,
      ← Functor.map_comp, ← op_comp, ← F.map_id]
    congr 1
  inv_hom_id := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hx
    obtain ⟨V, hxV, i, ⟨H⟩⟩ := exists_open_contraction hX U hx
    rw [← Category.assoc, germ_evaluateGermAtPoint, pointRestriction_eq_germ F x V hxV,
      ← Category.assoc, ← Functor.map_comp, ← op_comp]
    change F.map (TopCat.const (⟨x, hx⟩ : U) :
      (Opens.toTopCat X).obj V ⟶ (Opens.toTopCat X).obj U).op ≫
        TopCat.Presheaf.germ ((Opens.toTopCat X).op ⋙ F) V x hxV = _
    rw [← hF H]
    exact (TopCat.Presheaf.germ_res ((Opens.toTopCat X).op ⋙ F) i x hxV).trans
      (Category.comp_id _).symm

/-- Homotopic maps induce the same pullback on integral singular cohomology. -/
theorem homologyMap_cochains_of_homotopy {A B : TopCat.{u}} {f g : A ⟶ B}
    (H : TopCat.Homotopy f g) (k : ℕ) :
    homologyMap (cochainFunctor.map f.op) k = homologyMap (cochainFunctor.map g.op) k :=
  ((preadditiveYoneda.obj integers.{u}).mapHomotopy
    (H.singularChainComplexFunctorObjMap integers.{u}).op).homologyMap_eq k

/-- Integral singular cohomology as a contravariant functor. -/
abbrev cohomology (k : ℕ) :=
  cochainFunctor.{u} ⋙ homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) k

/-- The homology presheaf has the ordinary singular cohomology of each open
as its value, with the ordinary restriction on cohomology. -/
def presheafHomologyIso (X : TopCat.{u}) (k : ℕ) :
    (Opens.toTopCat X).op ⋙ cohomology k ≅ (presheafComplex X).homology k := by
  let S := (presheafComplex X).sc k
  let E := evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}
  have (U : (Opens X)ᵒᵖ) : (E.obj U).PreservesZeroMorphisms := by dsimp [E]; infer_instance
  have (U : (Opens X)ᵒᵖ) : (E.obj U).PreservesHomology := by dsimp [E]; infer_instance
  refine NatIso.ofComponents (fun U ↦ S.mapHomologyIso (E.obj U)) ?_
  intro U V f
  have h := NatTrans.app_homology (E.map f) S
  change ShortComplex.homologyMap (S.mapNatTrans (E.map f)) ≫
      (S.mapHomologyIso (E.obj V)).hom =
    (S.mapHomologyIso (E.obj U)).hom ≫ (E.map f).app S.homology
  rw [h, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 600000 in
/-- For a locally contractible space the stalk cohomology of the sheafified
singular cochains is the singular cohomology of a point. -/
def stalkSheafComplexIsoPoint {X : TopCat.{u}} (hX : LocallyContractibleSpace X)
    (x : X) (k : ℕ) :
    (((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).obj (sheafComplex X)).homology k ≅
      (cochainFunctor.obj (op (TopCat.of (PUnit.{u + 1})))).homology k := by
  let e := stalkSheafComplexHomologyIso x k
  let i := (abelianStalk x).mapIso (presheafHomologyIso X k).symm
  have j := stalkIsoPoint (cohomology k)
    (fun {_ _ _ _} H ↦ homologyMap_cochains_of_homotopy H k) hX x
  exact e ≪≫ i ≪≫ j.symm

private theorem point_integralCohomology_zero (k : ℕ) (hk : k ≠ 0) :
    IsZero ((cochainFunctor.{u}.obj (op point.{u})).homology k) := by
  let A := ∐ fun _ : point.{u} ↦ integers.{u}
  let K := ((singularChainComplexFunctor AddCommGrpCat.{u}).obj integers.{u}).obj point.{u}
  let E := (HomotopyEquiv.ofIso (singularChainComplexFunctorIsoOfTotallyDisconnectedSpace
    AddCommGrpCat.{u} integers.{u} point.{u})).trans (ChainComplex.alternatingConstHomotopyEquiv A)
  let L := (ChainComplex.single₀ AddCommGrpCat.{u}).obj A
  let D := integralDual.{u}
  have hZ : IsZero ((D.obj (op L)).homology k) := by
    apply (exactAt_iff_isZero_homology _ _).mp
    apply ExactAt.of_isZero
    exact (preadditiveYoneda.obj integers.{u}).map_isZero
      ((isZero_single_obj_X (ComplexShape.down ℕ) 0 A k hk).op)
  have h := ((preadditiveYoneda.obj integers.{u}).mapHomotopy E.homotopyHomInvId.op).homologyMap_eq k
  change homologyMap (D.map (E.hom ≫ E.inv).op) k = homologyMap (D.map (𝟙 K).op) k at h
  rw [op_comp, Functor.map_comp, homologyMap_comp, op_id, D.map_id (op K), HomologicalComplex.homologyMap_id] at h
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 ((D.obj (op K)).homology k) = 0
  rw [← h, hZ.eq_of_tgt (homologyMap (D.map E.inv.op) k) 0, zero_comp]

/-- The stalk complex of the sheafified singular cochains. -/
abbrev sheafCochainStalkComplex {X : TopCat.{u}} (x : X) :=
  ((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).obj (sheafComplex X)

/-- In positive degrees the actual sheafified singular cochains are acyclic
on stalks at every point of a locally contractible space. -/
theorem isZero_stalkSheafComplex_homology {X : TopCat.{u}} (hX : LocallyContractibleSpace X)
    (x : X) (k : ℕ) (hk : k ≠ 0) :
    IsZero ((((sheafStalk x).mapHomologicalComplex (ComplexShape.up ℕ)).obj (sheafComplex X)).homology k) :=
  (point_integralCohomology_zero k hk).of_iso (stalkSheafComplexIsoPoint hX x k)

end HigherToposTheory.SingularCochainSheaf
