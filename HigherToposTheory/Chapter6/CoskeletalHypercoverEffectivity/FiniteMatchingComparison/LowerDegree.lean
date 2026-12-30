module

public import HigherToposTheory.Chapter5.LocalizationUniversalProperty
public import HigherToposTheory.Chapter3.CartesianExponentials
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import LeanFormalizations.Quasicategories.InnerFibrationEdgeRepresentative
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# The unit at a degree retained by restriction

For a right extension whose restriction is strictly the original truncated
diagram, the adjunction unit becomes an equivalence after restriction.
Evaluation gives the conclusion at every retained degree.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

private theorem isIso_map_unit_of_rightSection {A B : Type u} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) (h : R ⋙ L = 𝟭 B) (x : A) :
    IsIso (L.map (adj.unit.app x)) := by
  let e : R ⋙ L ≅ 𝟭 B := eqToIso h
  let ε : 𝟭 B ⟶ 𝟭 B := e.inv ≫ adj.counit
  let f := L.map (adj.unit.app x) ≫ e.hom.app (L.obj x)
  have hf : f ≫ ε.app (L.obj x) = 𝟙 _ := by
    change (L.map (adj.unit.app x) ≫ e.hom.app (L.obj x)) ≫
      e.inv.app (L.obj x) ≫ adj.counit.app (L.obj x) = 𝟙 _
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    exact adj.left_triangle_components x
  have hn := ε.naturality f
  change f ≫ ε.app (L.obj x) = ε.app (L.obj x) ≫ f at hn
  let : IsIso f := ⟨ε.app (L.obj x), hf, hn.symm.trans hf⟩
  exact IsIso.of_isIso_comp_right (L.map (adj.unit.app x)) (e.hom.app (L.obj x))

/-- The literal unit at a vertex is inverted by the specified restriction,
provided the right extension restricts strictly to the original diagram. -/
theorem isIso_restrictionUnitComponent {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (h : R ≫ L = 𝟙 B)
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit) (x : A _⦋0⦌) :
    IsIso (HomotopyCategory.homMk ((η.component x).map L)) := by
  have hOrd : mapHomotopyCategory R ⋙ mapHomotopyCategory L = 𝟭 B.HomotopyCategory := by
    rw [← mapHomotopyCategory_comp, h]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id B)
  have hu := isIso_map_unit_of_rightSection (ordinaryAdjunction η hη) hOrd (HomotopyCategory.mk x)
  rw [ordinaryAdjunction_unit_app] at hu
  exact hu

/-- Evaluating the restricted unit at any retained degree preserves the
equivalence on the specified original component. -/
theorem isIso_unitComponent_at_retainedDegree
    {I J X : SSet.{u}} [X.Quasicategory] (i : I ⟶ J)
    {R : (ihom I).obj X ⟶ (ihom J).obj X}
    (h : R ≫ (MonoidalClosed.pre i).app X = 𝟙 _)
    (η : AdjunctionUnitTransformation ((MonoidalClosed.pre i).app X) R) (hη : η.IsUnit)
    (U : ((ihom J).obj X) _⦋0⦌) (x : I _⦋0⦌) :
    IsIso (HomotopyCategory.homMk
      ((η.component U).map (evalAtVertex (i.app (op ⦋0⦌) x) X))) := by
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom I).obj X).Quasicategory := functorSimplicialSet_quasicategory I X
  let : IsIso (HomotopyCategory.homMk ((η.component U).map ((MonoidalClosed.pre i).app X))) :=
    isIso_restrictionUnitComponent h η hη U
  have hEval : IsIso (HomotopyCategory.homMk
      ((η.component U).map ((MonoidalClosed.pre i).app X ≫ evalAtVertex x X))) := by
    change IsIso ((mapHomotopyCategory (evalAtVertex x X)).map
      (HomotopyCategory.homMk ((η.component U).map ((MonoidalClosed.pre i).app X))))
    infer_instance
  rwa [ParametrizedFatOvercategory.pre_eval] at hEval

set_option backward.isDefEq.respectTransparency false in
/-- Rectify the specified unit component to an edge over the literal identity
of the retained diagram. The rectified edge has the original endpoints and
differs in the homotopy category by an automorphism of the original
right-extension object. -/
theorem exists_relativeUnitRepresentative {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} [InnerFibration L] (h : R ≫ L = 𝟙 B)
    (η : AdjunctionUnitTransformation L R) (hη : η.IsUnit) (x : A _⦋0⦌) :
    let y := (L ≫ R).app (op ⦋0⦌) x
    ∃ (hy : L.app (op ⦋0⦌) y = L.app (op ⦋0⦌) x) (t : A.Edge x y)
      (v : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y),
      IsIso v ∧
      t.map L = (SSet.Edge.id (L.app (op ⦋0⦌) x)).ofEq rfl hy.symm ∧
      HomotopyCategory.homMk t = HomotopyCategory.homMk (η.component x) ≫ v := by
  intro y
  let F := mapHomotopyCategory L
  let G := mapHomotopyCategory R
  let b := F.obj (HomotopyCategory.mk x)
  have hOrd : G ⋙ F = 𝟭 B.HomotopyCategory := by
    dsimp only [G, F]
    rw [← mapHomotopyCategory_comp, h]
    exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id B)
  let e := eqToIso hOrd
  let a := HomotopyCategory.homMk (η.component x)
  let : IsIso (F.map a) := isIso_restrictionUnitComponent h η hη x
  let u : b ⟶ b := F.map a ≫ e.hom.app b
  let : IsIso u := inferInstanceAs (IsIso (F.map a ≫ e.hom.app b))
  let v : HomotopyCategory.mk y ⟶ HomotopyCategory.mk y := G.map (inv u)
  let : IsIso v := inferInstanceAs (IsIso (G.map (inv u)))
  have hCorrection : F.map (a ≫ v) = e.inv.app b := by
    apply (cancel_mono (e.hom.app b)).1
    rw [Functor.map_comp, Category.assoc]
    change F.map a ≫ (G ⋙ F).map (inv u) ≫ e.hom.app b =
      e.inv.app b ≫ e.hom.app b
    rw [e.hom.naturality, Functor.id_map, Iso.inv_hom_id_app]
    exact (Category.assoc (F.map a) (e.hom.app b) (inv u)).symm.trans (IsIso.hom_inv_id u)
  have hy : L.app (op ⦋0⦌) y = L.app (op ⦋0⦌) x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (show (L ≫ R) ≫ L = L by rw [Category.assoc, h, Category.comp_id]) (op ⦋0⦌)) x
  let d := (SSet.Edge.id (L.app (op ⦋0⦌) x)).ofEq rfl hy.symm
  have hd : HomotopyCategory.homMk d = e.inv.app b := by
    have he : e.inv.app b = eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
      change (eqToIso hOrd.symm).hom.app b = _
      rw [functorEq_iso_app]
    rw [he, homMk_eq_of_edge_eq rfl hy d (SSet.Edge.id (L.app (op ⦋0⦌) x)) rfl]
    simp
  obtain ⟨z, hz⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom (a ≫ v)
  have hImage : HomotopyCategory.homMk (z.map L) = HomotopyCategory.homMk d := by
    change F.map (HomotopyCategory.homMk z) = _
    rw [hz, hCorrection, hd]
  obtain ⟨t, ht, hClass⟩ := LeanFormalizations.Quasicategories.exists_edge_representative_of_innerFibration
    L z d hImage
  exact ⟨hy, t, v, inferInstance, ht, hClass.trans hz⟩

/-- The rectification fixes the whole restricted simplicial diagram at once.
The two endpoints and the original comparison class are related in the
unrestricted diagram quasicategory. -/
theorem exists_unitRepresentative_fixed_on_truncation
    {I J X : SSet.{u}} [X.Quasicategory] (i : I ⟶ J) [Mono i]
    {R : (ihom I).obj X ⟶ (ihom J).obj X}
    (h : R ≫ (MonoidalClosed.pre i).app X = 𝟙 _)
    (η : AdjunctionUnitTransformation ((MonoidalClosed.pre i).app X) R) (hη : η.IsUnit)
    (U : ((ihom J).obj X) _⦋0⦌) :
    let L := (MonoidalClosed.pre i).app X
    let V := (L ≫ R).app (op ⦋0⦌) U
    ∃ (hUV : L.app (op ⦋0⦌) V = L.app (op ⦋0⦌) U)
      (t : ((ihom J).obj X).Edge U V) (v : HomotopyCategory.mk V ⟶ HomotopyCategory.mk V),
      IsIso v ∧
      t.map L = (SSet.Edge.id (L.app (op ⦋0⦌) U)).ofEq rfl hUV.symm ∧
      HomotopyCategory.homMk t = HomotopyCategory.homMk (η.component U) ≫ v := by
  intro L V
  let : ((ihom J).obj X).Quasicategory := functorSimplicialSet_quasicategory J X
  let : ((ihom I).obj X).Quasicategory := functorSimplicialSet_quasicategory I X
  let : InnerFibration L := ((quasicategoryIsofibrations_iff L).1
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono i X)).1
  exact exists_relativeUnitRepresentative h η hη U

end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
