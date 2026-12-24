module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.CartesianEquivalences
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import HigherToposTheory.Chapter3.MarkedMappingOverPoint
public import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
public import HigherToposTheory.Chapter3.MarkedRelativeNerve
public import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
public import HigherToposTheory.Chapter3.RelativeNerveCocartesian
public import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
public import HigherToposTheory.Chapter3.RelativeNerveJoinedEdge
public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import HigherToposTheory.Chapter6.UniversalCartesianTransport
public import Mathlib.CategoryTheory.Category.Cat.AsSmall
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import HigherToposTheory.Chapter3.CartesianEquivalenceClosure
import HigherToposTheory.Chapter3.MarkedCartesianBaseChange
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.MarkedMappingOverPoint
import all HigherToposTheory.Chapter3.MarkedModelTransport
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import all HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import all HigherToposTheory.Chapter3.SharpCoherentUnstraightening
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.FilteredUniverse
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms

/-!
# Classification of relative nerves of quasicategory diagrams

HTT Proposition 3.2.5.21 identifies the original relative nerve of a strict
quasicategory-valued diagram `F : C ⥤ SSet.{u}` with the coCartesian
fibration classified by its nerve `N(F) : N(C)↑ ⟶ Cat∞` in the Book's
`HigherToposTheory.catInfinity`.

For the opposite Cartesian fibration `(relativeNerveProjection F)↑.op`,
its fiber over `op c` is `(F c)↑.op`, whereas the universal Cartesian
fibration `ambientMarkedUniversalProjection` over `ambientOppositeCatInfinity`
has fiber `D↑` over `op D`. Matching HTT's proof of Proposition 3.2.5.21(3)
(`Un⁺_φ(Fᵒᵖ)`), the lifted opposite relative nerve is classified in the sense
of HTT §3.3.2 (`IsCartesianClassifiedBy`) by
`strictQuasicategoryDiagramOppositeNerve F hF`, the opposite of
`strictQuasicategoryDiagramNerve (F ⋙ SSet.opFunctor)` transported along
`catInfinity.oppositeIso`. Dually, applying this to `F ⋙ SSet.opFunctor`
shows that `op (strictQuasicategoryDiagramNerve F hF) ≫ catInfinity.oppositeIso.hom`
classifies `(relativeNerveProjection (F ⋙ SSet.opFunctor))↑.op`.

Clause (3) therefore follows the printed proof of Proposition 3.2.5.21 and the
corrected coCartesian clause of HTT Definition 3.3.2.2 (source erratum, Hub
#3655): `p` is classified by `N(f)` when `pᵒᵖ` is classified by the opposite of
the nerve of the objectwise opposite diagram `f ⋙ SSet.opFunctor`. Read
literally, Definition 3.3.2.2 asks `N(f)ᵒᵖ` itself to classify `pᵒᵖ`; that fails
whenever some `f(c)` and `f(c)ᵒᵖ` are inequivalent, and
`Examples/QuasicategoryRelativeNerveClassification.lean` checks this for a
constant diagram whose value has a greatest but no least vertex.

[April 9, 2017 source, PDF p. 222](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=222)
-/

universe u

section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

/-- **HTT Definition 3.3.2.2 (Cartesian case).** A map
`b : S ⟶ ambientOppositeCatInfinity.{u}` classifies a Cartesian fibration
`p : X ⟶ S` when the naturally marked total space `X♮` admits a Cartesian
equivalence over `S` to the pullback of `ambientMarkedUniversalProjection.{u}`
along `b`. -/
@[expose] public def IsCartesianClassifiedBy {X S : SSet.{u + 1}} (p : X ⟶ S)
    (b : S ⟶ ambientOppositeCatInfinity.{u}) : Prop :=
  ∃ hp : IsCartesianFibration p,
    ∃ e : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ⟶
        (Over.pullback (MarkedSSet.sharp.map b)).obj ambientMarkedUniversalProjection.{u},
      MarkedSSet.IsCartesianEquivalence e

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- Canonical isomorphism between the universe-lifted nerve of `C` and the
nerve of `AsSmall.{u + 1} C`. -/
@[expose] public def uliftNerveIso (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ≅ nerve (AsSmall.{u + 1} C) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun c ↦ c.down ⋙ AsSmall.up.{u, u, u + 1}
      invFun := fun c ↦ ULift.up (c ⋙ AsSmall.down.{u, u, u + 1})
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- Construct an enriched functor out of a discretely enriched small category
into any small simplicial category by specifying objects and points of the
enriched Hom simplicial sets, preserving identities and composition. -/
@[expose] public def enrichedFunctorFromDiscrete {A : Type (u + 1)} [SmallCategory A]
    {D : Type (u + 1)} [EnrichedCategory SSet.{u + 1} D]
    (Fobj : A → D)
    (Fhom : ∀ {x y : A}, (x ⟶ y) → (𝟙_ SSet.{u + 1} ⟶ (Fobj x ⟶[SSet.{u + 1}] Fobj y)))
    (Fid : ∀ x : A, Fhom (𝟙 x) = eId SSet.{u + 1} (Fobj x))
    (Fcomp : ∀ {x y z : A} (f : x ⟶ y) (g : y ⟶ z),
      Fhom (f ≫ g) = (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (Fhom f ⊗ₘ Fhom g) ≫
        eComp SSet.{u + 1} (Fobj x) (Fobj y) (Fobj z)) :
    discreteSimplicialCategory (Cat.of A) ⟶ EnrichedCat.of SSet.{u + 1} D where
  obj x := Fobj x
  map x y :=
    { app := fun d ↦ ↾fun f ↦ (Fhom (show (show A from x) ⟶ (show A from y) from f)).app d PUnit.unit
      naturality := fun d e a ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        have h := discreteSimplicialHom_restrict (C := Cat.of A) (x := x) (y := y) a f
        exact (congrArg (fun g : (show A from x) ⟶ (show A from y) ↦ (Fhom g).app e PUnit.unit) h).trans
          ((Fhom (show (show A from x) ⟶ (show A from y) from f)).naturality_apply a PUnit.unit) }
  map_id x := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro t
    exact congrArg (fun k : 𝟙_ SSet.{u + 1} ⟶ _ ↦ k.app d PUnit.unit) (Fid x)
  map_comp x y z := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    exact congrArg (fun k : 𝟙_ SSet.{u + 1} ⟶ _ ↦ k.app d PUnit.unit)
      (Fcomp (show (show A from x) ⟶ (show A from y) from f)
        (show (show A from y) ⟶ (show A from z) from g))

/-- The strict diagram `F : C ⥤ SSet.{u}` as an enriched functor from the
discretely enriched universe-lifted category `AsSmall.{u + 1} C` into
Book `main`'s `catInfinitySimplicial.{u}`. -/
@[expose] public def strictQuasicategoryDiagramEnriched (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).Quasicategory) :
    discreteSimplicialCategory (Cat.of (AsSmall.{u + 1} C)) ⟶ catInfinitySimplicial.{u} :=
  let Fobj : AsSmall.{u + 1} C → SmallQuasicategory.{u} :=
    fun x ↦ ⟨F.obj (AsSmall.down.{u, u, u + 1}.obj x), hF _⟩
  enrichedFunctorFromDiscrete
    (D := SmallQuasicategory.{u})
    Fobj
    (fun {x y} f ↦ catInfinity.homPointEquiv (Fobj x) (Fobj y) (F.map (AsSmall.down.{u, u, u + 1}.map f)))
    (fun x ↦
      (congrArg (catInfinity.homPointEquiv (Fobj x) (Fobj x))
        (by rw [CategoryTheory.Functor.map_id, F.map_id])).trans
        (catInfinity.homPointEquiv_id (Fobj x)))
    (fun {x y z} f g ↦
      (congrArg (catInfinity.homPointEquiv (Fobj x) (Fobj z))
        (by rw [CategoryTheory.Functor.map_comp, F.map_comp])).trans
        (catInfinity.homPointEquiv_comp (C := Fobj x) (D := Fobj y) (E := Fobj z)
          (F.map (AsSmall.down.{u, u, u + 1}.map f)) (F.map (AsSmall.down.{u, u, u + 1}.map g))))

/-- HTT's literal `N(f) : N(C) → Cat∞`, targeting Book `main`'s
`HigherToposTheory.catInfinity`. The universe lift places the small nerve
in the object universe of small quasicategories. -/
@[expose] public def strictQuasicategoryDiagramNerve (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).Quasicategory) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ catInfinity.{u} :=
  (uliftNerveIso C).hom ≫
    nerveToDiscreteSimplicialNerve (AsSmall.{u + 1} C) ≫
    simplicialNerveFunctor.map (strictQuasicategoryDiagramEnriched F hF)

/-- The classifying nerve sends every vertex `a : C` to the small
quasicategory `F.obj a` in `HigherToposTheory.catInfinity`. -/
public theorem strictQuasicategoryDiagramNerve_vertex
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory) (a : C) :
    catInfinity.vertexEquiv
      ((strictQuasicategoryDiagramNerve F hF).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a))) =
        ⟨F.obj a, hF a⟩ := by
  change coherentNerveVertexEquiv catInfinitySimplicial.{u} _ = _
  rw [coherentNerveVertexEquiv_eval]
  rfl

/-- The edge of `HigherToposTheory.catInfinity` determined by a morphism
`f : a ⟶ b` under `strictQuasicategoryDiagramNerve F hF`. -/
@[expose] public def strictQuasicategoryDiagramNerveEdge (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).Quasicategory) {a b : C} (f : a ⟶ b) :
    CoherentNerveEdge (show catInfinitySimplicial.{u} from ⟨F.obj a, hF a⟩) ⟨F.obj b, hF b⟩ :=
  ⟨SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ f)) ≫
      strictQuasicategoryDiagramNerve F hF,
    by
      rw [coherentNerveEdge_source, SSet.yonedaEquiv_comp]
      have hy : SSet.yonedaEquiv (X := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (n := ⦋1⦌)
          (SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ f))) =
          ULift.up (ComposableArrows.mk₁ f) :=
        Equiv.apply_symm_apply _ _
      exact (congrArg (fun z ↦
        ((strictQuasicategoryDiagramNerve F hF).app (op ⦋1⦌) z).obj coherentIntervalSource) hy).trans rfl,
    by
      rw [coherentNerveEdge_target, SSet.yonedaEquiv_comp]
      have hy : SSet.yonedaEquiv (X := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) (n := ⦋1⦌)
          (SSet.yonedaEquiv.symm (ULift.up (ComposableArrows.mk₁ f))) =
          ULift.up (ComposableArrows.mk₁ f) :=
        Equiv.apply_symm_apply _ _
      exact (congrArg (fun z ↦
        ((strictQuasicategoryDiagramNerve F hF).app (op ⦋1⦌) z).obj coherentIntervalTarget) hy).trans rfl⟩

/-- The classifying nerve sends an ordinary morphism `f : a ⟶ b` to the
simplicial map `F.map f` under `catInfinity.edgeEquiv`. -/
public theorem strictQuasicategoryDiagramNerve_edge
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory)
    {a b : C} (f : a ⟶ b) :
    catInfinity.edgeEquiv ⟨F.obj a, hF a⟩ ⟨F.obj b, hF b⟩
      (strictQuasicategoryDiagramNerveEdge F hF f) = F.map f := by
  let X : SmallQuasicategory.{u} := ⟨F.obj a, hF a⟩
  let Y : SmallQuasicategory.{u} := ⟨F.obj b, hF b⟩
  let e : CoherentNerveEdge (show catInfinitySimplicial.{u} from X) Y :=
    strictQuasicategoryDiagramNerveEdge F hF f
  have hmap :
      coherentIntervalPathIso.hom ≫
        LeanFormalizations.Quasicategories.RightMappingComparison.homMap
          (SSet.yonedaEquiv e.val)
          ((coherentNerveEdge_source e.val).symm.trans e.property.1)
          ((coherentNerveEdge_target e.val).symm.trans e.property.2) =
      catInfinity.homPointEquiv X Y (F.map f) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact congrArg (fun k : a ⟶ b ↦ (catInfinity.homPointEquiv X Y (F.map k)).app d PUnit.unit)
      (by
        change (ComposableArrows.mk₁ f).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = f
        simp)
  have hEdge : coherentNerveEdgeEquiv (show catInfinitySimplicial.{u} from X) Y e =
      SSet.unitHomEquiv _ (catInfinity.homPointEquiv X Y (F.map f)) :=
    (coherentNerveEdgeEquiv_apply e).trans (congrArg (SSet.unitHomEquiv _) hmap)
  change catInfinity.homVertexEquiv X Y (coherentNerveEdgeEquiv _ _ e) = F.map f
  rw [hEdge]
  change (catInfinity.homPointEquiv X Y).symm
    ((SSet.unitHomEquiv _).symm (SSet.unitHomEquiv _ (catInfinity.homPointEquiv X Y (F.map f)))) =
    F.map f
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The opposite classifying map `N(fᵒᵖ) : N(C)↑ᵒᵖ ⟶ ambientOppositeCatInfinity`
corresponding to the objectwise opposite diagram `F ⋙ SSet.opFunctor`,
composed with `catInfinity.oppositeIso`. -/
@[expose] public def strictQuasicategoryDiagramOppositeNerve (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).Quasicategory) :
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)).op ⟶ ambientOppositeCatInfinity.{u} :=
  SSet.opFunctor.map (strictQuasicategoryDiagramNerve (F ⋙ SSet.opFunctor)
    (fun a ↦ letI := hF a; quasicategory_op)) ≫ catInfinity.oppositeIso.{u}.hom

/-- On vertices, `strictQuasicategoryDiagramOppositeNerve F hF` sends `op a`
to `op (F.obj a).op` in `ambientOppositeQuasicategories`. -/
public theorem strictQuasicategoryDiagramOppositeNerve_vertex
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory) (a : C) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      ((strictQuasicategoryDiagramOppositeNerve F hF).app (op ⦋0⦌)
        (opObjEquiv.symm (ULift.up (nerveEquiv.symm a)))) =
      op ⟨(F.obj a).op, letI := hF a; quasicategory_op⟩ := by
  change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (catInfinity.oppositeIso.{u}.hom.app (op ⦋0⦌)
      (opObjEquiv.symm ((strictQuasicategoryDiagramNerve (F ⋙ SSet.opFunctor)
        (fun a ↦ letI := hF a; quasicategory_op)).app (op ⦋0⦌)
        (ULift.up (nerveEquiv.symm a))))) = _
  rw [catInfinity.oppositeIso_vertex, strictQuasicategoryDiagramNerve_vertex]
  rfl

end RelativeNerve

end

end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open CartesianMonoidalCategory (fst)


namespace HigherToposTheory.RelativeNerve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Q" => HigherToposTheory.rightMappingRealization
local notation "U" => rightMappingSingular HigherToposTheory.coherentRealizationObjectsIso
local notation "adj" => coherentRightMappingAdjunction
local notation "πQ" => coherentRightMappingProjection
local notation "W" => SSet.categoricalEquivalences
local notation "L" => SSet.categoricalEquivalences.Q

private theorem categoricalEquivalences_rightMappingRealization_map
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : W f) :
    W ((Q).map f) := by
  refine (W).of_postcomp _ ((πQ).app Y) (coherentRightMappingProjection_categoricalEquivalence Y) ?_
  rw [(πQ).naturality f]
  exact (W).comp_mem _ _ (coherentRightMappingProjection_categoricalEquivalence X) hf

/-- Q-singular preserves quasicategories by transporting the monomorphic
categorical equivalence tests along the actual Q-realization adjunction. -/
theorem quasicategory_rightMappingSingular_obj (X : SSet.{u}) [X.Quasicategory] :
    ((U).obj X).Quasicategory := by
  let : HigherToposTheory.rightMappingRealization.{u}.PreservesMonomorphisms :=
    preservesMonomorphisms_of_projection (adj) πQ
  have hX := (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  have hQ : categoricalFibrations ((U).map (terminal.from X)) := by
    intro A B i hi
    let : Mono i := hi.1
    exact ((adj).hasLiftingProperty_iff i (terminal.from X)).1
      (hX ((Q).map i) ⟨inferInstance, categoricalEquivalences_rightMappingRealization_map i hi.2⟩)
  let : (rightMappingSingular coherentRealizationObjectsIso.{u}).IsRightAdjoint := (adj).isRightAdjoint
  let e := (terminalIsTerminal.isTerminalObj (U)).uniqueUpToIso
    (terminalIsTerminal (C := SSet.{u}))
  have he : (U).map (terminal.from X) ≫ e.hom = terminal.from ((U).obj X) :=
    terminal.hom_ext _ _
  apply (quasicategory_iff_categoricalFibrations_terminal_from _).2
  rw [← he]
  exact (categoricalFibrations.cancel_right_of_respectsIso _ _).2 hQ

private theorem map_right_eq_of_map_eq {A X : SSet.{u}} [X.Quasicategory] {f g : A ⟶ X}
    (h : (L).map f = (L).map g) :
    (L).map ((U).map f) = (L).map ((U).map g) := by
  have hClass := (categoricalLocalization_map_eq_iff (L) f g).1 h
  change ((U) ⋙ (L)).map f = ((U) ⋙ (L)).map g
  apply map_eq_of_functionSpaceIsoClass_eq_of_isIso_cylinder _ ?_ hClass
  apply (W).Q_inverts
  apply categoricalEquivalence_of_rlp_monomorphisms
  let : HigherToposTheory.rightMappingRealization.{u}.PreservesMonomorphisms := preservesMonomorphisms_of_projection (adj) πQ
  intro B C i hi
  let : Mono i := hi
  exact ((adj).hasLiftingProperty_iff i (fst A coherentIso.{u})).1
    (coherentIso.rlp_cylinder_fst A ((Q).map i) inferInstance)

/-- The mate of the actual maximum projection is a categorical equivalence
for every quasicategory, without a Kan hypothesis. -/
theorem categoricalEquivalences_rightMappingProjectionMate (X : SSet.{u}) [X.Quasicategory] :
    W ((projectionMate (adj) πQ).app X) := by
  let s : X ⟶ (U).obj X := (projectionMate (adj) πQ).app X
  let ε : (Q).obj ((U).obj X) ⟶ X := (adj).counit.app X
  have hπ (T : SSet.{u}) : IsIso ((L).map ((πQ).app T)) :=
    (W).Q_inverts _ (coherentRightMappingProjection_categoricalEquivalence T)
  obtain ⟨r, hr⟩ := categoricalLocalization_map_surjective (L) ((U).obj X) X
    (inv ((L).map ((πQ).app ((U).obj X))) ≫ (L).map ε)
  have hpre : (L).map ((πQ).app ((U).obj X) ≫ r) = (L).map ε := by
    rw [Functor.map_comp, hr, IsIso.hom_inv_id_assoc]
  have heq : (L).map ((Q).map r ≫ (πQ).app X) = (L).map ε := by
    rw [(πQ).naturality r]
    exact hpre
  apply (isIso_map_iff_categoricalEquivalences (L) s).1
  refine ⟨⟨(L).map r, ?_, ?_⟩⟩
  · apply (cancel_epi ((L).map ((πQ).app X))).1
    calc
      _ = (L).map ((πQ).app X ≫ s ≫ r) := by rw [Functor.map_comp, Functor.map_comp]
      _ = (L).map ((Q).map s ≫ ((Q).map r ≫ (πQ).app X)) := by
        congr 1
        erw [← Category.assoc, ← (πQ).naturality s, Category.assoc, ← (πQ).naturality r]
      _ = (L).map ((Q).map s ≫ ε) := by
        erw [Functor.map_comp, heq, ← Functor.map_comp]
      _ = (L).map ((πQ).app X) := congrArg (L).map (projectionMate_counit (adj) πQ X)
      _ = _ := (Category.comp_id _).symm
  · have h := map_right_eq_of_map_eq (X := X) heq
    have hs : r ≫ s = ((adj).homEquiv ((U).obj X) X) ((Q).map r ≫ (πQ).app X) :=
      ((adj).homEquiv_naturality_left r ((πQ).app X)).symm
    rw [← Functor.map_comp, hs, (adj).homEquiv_apply, Functor.map_comp, h,
      ← Functor.map_comp, ← (adj).homEquiv_apply]
    dsimp only [ε]
    erw [← (adj).homEquiv_symm_id, Equiv.apply_symm_apply]
    exact (L).map_id ((U).obj X)

variable {C : Type u} [SmallCategory C]

/-- The original fiber map from the opposite diagram value to the strict
fiber of coherent unstraightening is a categorical equivalence. -/
public theorem categoricalEquivalences_relativeNerveCoherentFiberMap
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) (a : C) :
    W (relativeNerveCoherentFiberMap F a) := by
  let : (F.obj a).Quasicategory := hF a
  let : (F.obj a).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let e := ordinaryOppositeUnstraighteningFiberSingularIso F a
  apply (W).of_postcomp _ e.hom ((W).of_isIso _)
  rw [relativeNerveCoherentFiberMap_eq_projectionMate]
  exact categoricalEquivalences_rightMappingProjectionMate (F.obj a).op

end

end HigherToposTheory.RelativeNerve

end

section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

namespace HigherToposTheory.RelativeNerve
noncomputable section
variable {C : Type u} [SmallCategory C]

private theorem cast_marked_iff {B : SmallSimplicialCategory.{u}} (G : MarkedSimplicialPresheafDiagram B)
    {i j : B} (h : i = j) (e : (Δ[1] : SSet.{u}) ⟶ G.diagram.presheaf.value i) :
    e ∈ G.marked i ↔ e ≫ eqToHom (congrArg G.diagram.presheaf.value h) ∈ G.marked j := by
  subst j
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem on_relative_simplex (F : C ⥤ MarkedSSet.{u})
    (x : Simplex (F ⋙ MarkedSSet.forget) 1) :
    relativeOppositeEdge x ∈ (markedRelativeNerve F).op.marked ↔
    relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ∈
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F)).left.marked := by
  rw [MarkedSSet.mem_op_marked_iff, mem_markedRelativeNerve_iff, mem_coherentMarkedUnstraightening_iff]
  have hx : SSet.yonedaEquiv (MarkedSSet.unopEdge (relativeOppositeEdge x)) = x := by
    rw [MarkedSSet.yonedaEquiv_unopEdge, relativeOppositeEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold RelativeNerve.edgeTargetValue
  rw [hx]
  change x.value 1 ∈ (F.obj (x.base.obj 1)).marked ↔ _
  let M := ordinaryOppositeMarkedPresheaf F
  let φ := ordinaryOppositeAugmentation C
  let e := relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left
  have hl : straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj M.diagram).hom φ e =
      op (x.base.obj 1) := relativeNerveJoinedEdge_label x
  have he : coherentUnstraighteningJoinedEdge φ M.diagram e ≫
      eqToHom (congrArg M.diagram.presheaf.value hl) = opEdgeMap (x.value 1) := relativeNerveJoinedEdge_eq x
  change _ ↔ coherentUnstraighteningJoinedEdge φ M.diagram e ∈
    M.marked (straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj M.diagram).hom φ e)
  refine Iff.trans ?_ (cast_marked_iff M hl (coherentUnstraighteningJoinedEdge φ M.diagram e)).symm
  rw [he]
  change x.value 1 ∈ (F.obj (x.base.obj 1)).marked ↔
    MarkedSSet.unopEdge (opEdgeMap (x.value 1)) ∈ (F.obj (x.base.obj 1)).marked
  rw [MarkedSSet.unopEdge_opEdgeMap]

set_option backward.isDefEq.respectTransparency false in
/-- Mark preservation and reflection for the actual comparison with the marked relative nerve. -/
theorem markedRelativeNerve_comparison_mem_iff (F : C ⥤ MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeNerve (F ⋙ MarkedSSet.forget)).op) :
    e ∈ (markedRelativeNerve F).op.marked ↔
    e ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ∈
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F)).left.marked := by
  let G := F ⋙ MarkedSSet.forget
  let E := (SSet.yonedaEquiv (X := (relativeNerve G).op) (n := ⦋1⦌)).trans SSet.opObjEquiv
  let x : Simplex G 1 := E e
  have h : relativeOppositeEdge x = e := E.symm_apply_apply e
  rw [← h]
  exact on_relative_simplex F x

/-- The original relative-nerve comparison becomes a marked map whose image reflects marks. -/
def markedRelativeNerveToCoherentUnstraightening (F : C ⥤ MarkedSSet.{u}) :
    (markedRelativeNerve F).op ⟶
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F)).left where
  hom := (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left
  map_mem {e} he := (markedRelativeNerve_comparison_mem_iff F e).1 he

set_option backward.isDefEq.respectTransparency false in
/-- The marking-preserving comparison commutes with the original base projection. -/
public def markedRelativeNerveComparisonOver (F : C ⥤ MarkedSSet.{u}) :
    (MarkedSSet.oppositeOver (nerve C)).obj (markedRelativeNerveFunctor.obj F) ⟶
      coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F) :=
  Over.homMk (markedRelativeNerveToCoherentUnstraightening F) (by
    apply MarkedSSet.hom_ext
    change (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ≫
      (ordinaryOppositeUnstraightening (F ⋙ MarkedSSet.forget)).hom =
        SSet.opFunctor.map (markedRelativeNerveProjection F).hom ≫ 𝟙 _
    rw [Category.comp_id, markedRelativeNerveProjection_hom]
    exact Over.w (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)))

end
end HigherToposTheory.RelativeNerve

end

section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty SSet Opposite HomotopicalAlgebra
open scoped Simplicial


namespace HigherToposTheory.RelativeNerve

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C]

/-- The original diagram with only its categorical equivalences marked. -/
@[expose] public def relativeNerveEquivalenceMarkedDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) : C ⥤ MarkedSSet.{u} where
  obj c := letI := hF c; (naturalOverPoint (F.obj c)).left
  map {c d} a := ⟨F.map a, by
    let : (F.obj c).Quasicategory := hF c
    let : (F.obj d).Quasicategory := hF d
    intro e he
    exact comp_mem_naturalOverPoint (F.map a) he⟩
  map_id c := hom_ext (F.map_id c)
  map_comp a b := hom_ext (F.map_comp a b)

private theorem equivalenceMarkedDiagram_marks (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) (c : C) (e : (Δ[1] : SSet.{u}) ⟶ F.obj c) :
    e ∈ ((relativeNerveEquivalenceMarkedDiagram F hF).obj c).marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let : (F.obj c).Quasicategory := hF c
  exact mem_natural_iff_invStruct_terminal _
    (isCartesianFibration_toPoint _) stdSimplex.isTerminalObj₀ e

private theorem underlying_equivalenceMarkedDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    relativeNerveEquivalenceMarkedDiagram F hF ⋙ forget = F := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (by intros; rfl)

private theorem unstraightening_rlp_of_projectiveFibrantValues
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    (D : MarkedSimplicialPresheafDiagram B)
    (hD : ∀ d : B, (D.value d).obj.Quasicategory)
    (hm : ∀ d : B, ∀ e : (Δ[1] : SSet.{u}) ⟶ (D.value d).obj,
      e ∈ (D.value d).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    markedAnodyne.rlp (coherentMarkedUnstraightening φ D).hom := by
  let T := MarkedSimplicialPresheafDiagram.sharp.obj (SimplicialPresheafDiagram.terminalDiagram B)
  let p : D ⟶ T :=
    (MarkedSimplicialPresheafDiagram.sharpAdjunction.homEquiv D _)
      (SimplicialPresheafDiagram.toTerminalDiagram D.diagram)
  have hT : IsTerminal T := by
    let : MarkedSimplicialPresheafDiagram.sharp (B := B) |>.IsRightAdjoint :=
      MarkedSimplicialPresheafDiagram.sharpAdjunction.isRightAdjoint
    exact IsTerminal.isTerminalObj _ _ (SimplicialPresheafDiagram.terminalDiagramIsTerminal B)
  obtain ⟨M, _, _, hF, hA, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  have hp : MarkedSimplicialPresheafDiagram.projectiveFibrations B p := by
    intro d
    have hf : IsFibrant (D.value d) := (hA _).2 ⟨hD d, hm d⟩
    have ht : IsTerminal (T.value d) := by
      change IsTerminal (sharp.obj (MonoidalCategoryStruct.tensorUnit SSet.{u}))
      exact IsTerminal.ofUniqueHom
        (fun Z ↦ (sharpHomEquiv Z _).symm (CartesianMonoidalCategory.isTerminalTensorUnit.from Z.obj))
        (fun Z f ↦ hom_ext (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))
    let k := terminalIsTerminal.uniqueUpToIso ht
    have hcomp : MarkedSimplicialPresheafDiagram.component p d =
        terminal.from (D.value d) ≫ k.hom := ht.hom_ext _ _
    rw [hcomp, inf_comm]
    apply ((MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp.cancel_right_of_respectsIso
      _ _).2
    rwa [isFibrant_iff, fibration_iff, hF] at hf
  let N := coherentMarkedUnstraighteningFunctor φ
  let A := N.obj T
  let q := N.map p
  have ha : IsTerminal A := by
    let : N.IsRightAdjoint := (coherentMarkedStraighteningAdjunction φ).isRightAdjoint
    exact IsTerminal.isTerminalObj _ _ hT
  let e := ha.uniqueUpToIso (Over.mkIdTerminal (X := sharp.obj S))
  have hAeq : e.hom.left = A.hom := by
    have hw := Over.w e.hom
    change e.hom.left ≫ 𝟙 (sharp.obj S) = A.hom at hw
    exact (Category.comp_id _).symm.trans hw
  let : IsIso A.hom := hAeq ▸ (Over.forget _).map_isIso e.hom
  have hq : markedAnodyne.rlp q.left := by
    intro U V j hj
    apply lifts_left_of_sliceCells j q
    intro d
    exact ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff _ p).1
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ
        (sliceCell j d) hj p hp)
  change markedAnodyne.rlp (N.obj D).hom
  rw [← Over.w q]
  exact (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2 hq

/-- The marked target of the source comparison is the coherent unstraightening
of the objectwise opposite of the same equivalence-marked diagram. -/
public abbrev classifiedOrdinaryDiagramOver (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    MarkedSSetOver (nerve C).op :=
  coherentMarkedUnstraightening (ordinaryOppositeAugmentation C)
    (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F hF))

public theorem classifiedOrdinaryDiagramOver_rlp (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    markedAnodyne.rlp (classifiedOrdinaryDiagramOver F hF).hom := by
  apply unstraightening_rlp_of_projectiveFibrantValues
  · intro d
    change ((F.obj d.unop).op).Quasicategory
    let : (F.obj d.unop).Quasicategory := hF d.unop
    exact LeanFormalizations.Quasicategories.quasicategory_op
  · intro d e
    change unopEdge e ∈ ((relativeNerveEquivalenceMarkedDiagram F hF).obj d.unop).marked ↔ _
    rw [equivalenceMarkedDiagram_marks, yonedaEquiv_unopEdge]
    exact invStruct_unop_iff _

private theorem original_comparison_fiber_equivalence (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory)
    (s : (Δ[0] : SSet.{u}) ⟶ (nerve C).op) :
    SSet.categoricalEquivalences (LeanFormalizations.Quasicategories.vertexFiberMap
      (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeUnstraightening F).hom
      (relativeNerveToCoherentUnstraightening F).left (Over.w _) s) := by
  let a : C := nerveEquiv (opObjEquiv (SSet.yonedaEquiv s))
  have hs : s = ordinaryOppositeNervePoint a := by
    apply SSet.yonedaEquiv.injective
    exact (congrArg opObjEquiv.symm
      ((nerveEquiv (C := C)).symm_apply_apply (opObjEquiv (SSet.yonedaEquiv s)))).symm.trans
      (SSet.yonedaEquiv_const _).symm
  rw [hs]
  let e := ordinaryOppositeRelativeNerveFiberIso F a
  apply SSet.categoricalEquivalences.of_precomp e.hom _ (SSet.categoricalEquivalences.of_isIso _)
  rw [actualFiberMap_comp_sourceIso]
  exact categoricalEquivalences_relativeNerveCoherentFiberMap F hF a

/-- The original marked comparison is a Cartesian equivalence over the
opposite indexing nerve, with both endpoints Cartesian fibrant. -/
public theorem isCartesianEquivalence_markedRelativeNerveComparisonOver
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCartesianEquivalence (markedRelativeNerveComparisonOver
      (relativeNerveEquivalenceMarkedDiagram F hF)) := by
  let G := relativeNerveEquivalenceMarkedDiagram F hF
  have hX : markedAnodyne.rlp ((oppositeOver (nerve C)).obj
      (markedRelativeNerveFunctor.obj G)).hom :=
    (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2
      (rlp_op_markedRelativeNerveProjection G hF (equivalenceMarkedDiagram_marks F hF))
  refine (cartesianEquivalence_iff_underlying_vertexFibers hX
    (classifiedOrdinaryDiagramOver_rlp F hF) _).2 fun s ↦ ?_
  let J := G ⋙ forget
  have hj : ∀ c, (J.obj c).Quasicategory := hF
  exact original_comparison_fiber_equivalence J hj s

/-- The source of the marked comparison has precisely the original
opposite relative nerve as its underlying object. -/
public theorem forget_relativeNerveComparisonSource (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    (forgetOver (nerve C).op).obj ((oppositeOver (nerve C)).obj
      (markedRelativeNerveFunctor.obj (relativeNerveEquivalenceMarkedDiagram F hF))) =
    Over.mk (opFunctor.map (relativeNerveProjection F)) := by
  change Over.mk (opFunctor.map (relativeNerveProjection
    (relativeNerveEquivalenceMarkedDiagram F hF ⋙ forget)) ≫ 𝟙 _) = _
  rw [Category.comp_id, underlying_equivalenceMarkedDiagram]

/-- Forgetting the marking gives the original coherent unstraightening of
the objectwise opposite of the given ordinary diagram. -/
public theorem forget_classifiedOrdinaryDiagramOver (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    (forgetOver (nerve C).op).obj (classifiedOrdinaryDiagramOver F hF) =
      ordinaryOppositeUnstraightening F := by
  change (forgetOver (nerve C).op).obj (coherentMarkedUnstraightening _
    (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F hF))) = _
  rw [coherentMarkedUnstraightening_forget]
  change ordinaryOppositeUnstraightening (relativeNerveEquivalenceMarkedDiagram F hF ⋙ forget) = _
  rw [underlying_equivalenceMarkedDiagram]

/-- The original comparison with the classification of an ordinary diagram
is the literal coherent unstraightening map on underlying simplicial sets. -/
public theorem forget_markedRelativeNerveComparisonOver (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    HEq ((forgetOver (nerve C).op).map
        (markedRelativeNerveComparisonOver (relativeNerveEquivalenceMarkedDiagram F hF)))
      (relativeNerveToCoherentUnstraightening F) := by
  let G := relativeNerveEquivalenceMarkedDiagram F hF
  have h : HEq ((forgetOver (nerve C).op).map (markedRelativeNerveComparisonOver G))
      (relativeNerveToCoherentUnstraightening (G ⋙ forget)) := by
    have h₀ : (forgetOver (nerve C).op).obj ((oppositeOver (nerve C)).obj
        (markedRelativeNerveFunctor.obj G)) =
      Over.mk (opFunctor.map (relativeNerveProjection (G ⋙ forget))) := by
      change Over.mk (opFunctor.map (relativeNerveProjection (G ⋙ forget)) ≫ 𝟙 _) = _
      rw [Category.comp_id]
    let α := relativeNerveToCoherentUnstraightening (G ⋙ forget)
    have h₁ : (forgetOver (nerve C).op).map (markedRelativeNerveComparisonOver G) =
        eqToHom h₀ ≫ α := by
      apply Over.OverMorphism.ext
      have hleft : (eqToHom h₀ : _ ⟶ _).left = 𝟙 _ := by
        change (Over.forget _).map (eqToHom h₀) = 𝟙 _
        rw [eqToHom_map]
        rfl
      change α.left = (eqToHom h₀).left ≫ α.left
      rw [hleft, Category.id_comp]
    rw [h₁]
    cases h₀
    rw [eqToHom_refl, Category.id_comp]
  rw [underlying_equivalenceMarkedDiagram] at h
  exact h

/-! ### Link to the §3.3.2 universal Cartesian fibration `ambientMarkedUniversalProjection` -/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

/-- The universe-lifted strict diagram on `AsSmall.{u + 1} C` with values in `SSet.{u + 1}`. -/
private abbrev liftedDiagram (F : C ⥤ SSet.{u}) : AsSmall.{u + 1} C ⥤ SSet.{u + 1} :=
  AsSmall.down.{u, u, u + 1} ⋙ F ⋙ SSet.uliftFunctor.{u + 1, u}

private theorem liftedDiagram_quasicategory (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) (x : AsSmall.{u + 1} C) :
    ((liftedDiagram F).obj x).Quasicategory :=
  (LeanFormalizations.Quasicategories.quasicategory_ulift_iff
    (F.obj (AsSmall.down.{u, u, u + 1}.obj x))).2 (hF _)

private theorem uliftStdIso_hom_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    SSet.uliftFunctor.{u + 1, u}.map (stdSimplex.map f) ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋n⦌).hom =
      (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋m⦌).hom ≫
        stdSimplex.map f := rfl

private theorem uliftStdIso_inv_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋m⦌).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (stdSimplex.map f) =
      stdSimplex.map f ≫
        (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋n⦌).inv := rfl

/-- Canonical isomorphism between the universe-lifted relative nerve of `F`
and the relative nerve of `liftedDiagram F`. -/
private def uliftRelativeNerveIso (F : C ⥤ SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (relativeNerve F) ≅ relativeNerve (liftedDiagram F) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun s ↦
        let s' : Simplex F d.unop.len := s.down
        { base := s'.base ⋙ AsSmall.up.{u, u, u + 1}
          value := fun i ↦
            (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋i.val⦌).inv ≫
              SSet.uliftFunctor.{u + 1, u}.map (s'.value i)
          compatible := fun {i j} h ↦ by
            have hcomp :
                SSet.uliftFunctor.{u + 1, u}.map (stdSimplex.map (prefixInclusion (show i.val ≤ j.val from h))) ≫
                  SSet.uliftFunctor.{u + 1, u}.map (s'.value j) =
                SSet.uliftFunctor.{u + 1, u}.map (s'.value i) ≫
                  SSet.uliftFunctor.{u + 1, u}.map (F.map (s'.base.map (homOfLE h))) := by
              rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, s'.compatible h]
            rw [← Category.assoc, ← uliftStdIso_inv_naturality, Category.assoc]
            exact (congrArg
              ((LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋i.val⦌).inv ≫ ·)
              hcomp).trans (Category.assoc _ _ _).symm }
      invFun := fun t ↦ ULift.up
        { base := t.base ⋙ AsSmall.down.{u, u, u + 1}
          value := fun i ↦
            LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}.preimage
              ((LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋i.val⦌).hom ≫ t.value i)
          compatible := fun {i j} h ↦ by
            apply LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}.map_injective
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage]
            rw [← Category.assoc, uliftStdIso_hom_naturality, Category.assoc, t.compatible h]
            rfl }
      left_inv := fun s ↦ by
        apply ULift.ext
        refine Simplex.ext_value rfl (fun i ↦ heq_of_eq ?_)
        apply LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}.map_injective
        rw [Functor.FullyFaithful.map_preimage, Iso.hom_inv_id_assoc]
      right_inv := fun t ↦ by
        refine Simplex.ext_value rfl (fun i ↦ heq_of_eq ?_)
        change (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋i.val⦌).inv ≫
            SSet.uliftFunctor.{u + 1, u}.map
              (LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}.preimage
                ((LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} ⦋i.val⦌).hom ≫ t.value i)) =
          t.value i
        rw [Functor.FullyFaithful.map_preimage, Iso.inv_hom_id_assoc] }) (by
    intro d e f
    apply ConcreteCategory.hom_ext
    intro s
    refine Simplex.ext_value rfl (fun i ↦ heq_of_eq ?_)
    change (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} _).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (stdSimplex.map _ ≫ s.down.value _) =
      stdSimplex.map _ ≫ (LeanFormalizations.Quasicategories.uliftStdIso.{u, u + 1} _).inv ≫
        SSet.uliftFunctor.{u + 1, u}.map (s.down.value _)
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, uliftStdIso_inv_naturality,
      Category.assoc])

private theorem uliftRelativeNerveIso_hom_projection (F : C ⥤ SSet.{u}) :
    (uliftRelativeNerveIso F).hom ≫ relativeNerveProjection (liftedDiagram F) =
      SSet.uliftFunctor.{u + 1, u}.map (relativeNerveProjection F) ≫ (uliftNerveIso C).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

private theorem eComp_op_point {D : Type (u + 1)} [EnrichedCategory SSet.{u + 1} D]
    {X Y Z : D} (f : 𝟙_ SSet.{u + 1} ⟶ (Y ⟶[SSet.{u + 1}] X))
    (g : 𝟙_ SSet.{u + 1} ⟶ (Z ⟶[SSet.{u + 1}] Y)) :
    (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (g ⊗ₘ f) ≫ eComp SSet.{u + 1} Z Y X =
      (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (f ⊗ₘ g) ≫ eComp SSet.{u + 1} (op X) (op Y) (op Z) := by
  change _ = (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (f ⊗ₘ g) ≫
    (β_ (Y ⟶[SSet.{u + 1}] X) (Z ⟶[SSet.{u + 1}] Y)).hom ≫ eComp SSet.{u + 1} Z Y X
  rw [← Category.assoc (f ⊗ₘ g), BraidedCategory.braiding_naturality, Category.assoc]
  have h : (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (β_ (𝟙_ SSet.{u + 1}) (𝟙_ SSet.{u + 1})).hom =
      (λ_ (𝟙_ SSet.{u + 1})).inv := by
    apply CartesianMonoidalCategory.hom_ext <;>
      exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  calc
    (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (g ⊗ₘ f) ≫ eComp SSet.{u + 1} Z Y X =
        ((λ_ (𝟙_ SSet.{u + 1})).inv ≫ (β_ (𝟙_ SSet.{u + 1}) (𝟙_ SSet.{u + 1})).hom) ≫
          (g ⊗ₘ f) ≫ eComp SSet.{u + 1} Z Y X := by rw [h]
    _ = (λ_ (𝟙_ SSet.{u + 1})).inv ≫ (β_ (𝟙_ SSet.{u + 1}) (𝟙_ SSet.{u + 1})).hom ≫
          (g ⊗ₘ f) ≫ eComp SSet.{u + 1} Z Y X := Category.assoc _ _ _

private theorem ambientOpposite_homPointEquiv_comp {X Y Z : SmallQuasicategory.{u}}
    (g : Z.1 ⟶ Y.1) (f : Y.1 ⟶ X.1) :
    catInfinity.homPointEquiv Z X (g ≫ f) =
      (λ_ (𝟙_ SSet.{u + 1})).inv ≫
        (catInfinity.homPointEquiv Y X f ⊗ₘ catInfinity.homPointEquiv Z Y g) ≫
        eComp SSet.{u + 1} (op X) (op Y) (op Z) :=
  (catInfinity.homPointEquiv_comp g f).trans
    (eComp_op_point (catInfinity.homPointEquiv Y X f) (catInfinity.homPointEquiv Z Y g))

/-- The opposite enriched functor from `OrdinaryOppositeBase (AsSmall.{u + 1} C)`
into `ambientOppositeQuasicategories.{u}` induced by any quasicategory-valued
diagram `G : C ⥤ SSet.{u}`: sends `op x ↦ op (G.obj (down x))`. -/
private def oppositeAmbientFunctorOfDiagram (G : C ⥤ SSet.{u})
    (hG : ∀ c, (G.obj c).Quasicategory) :
    OrdinaryOppositeBase (AsSmall.{u + 1} C) ⟶ ambientOppositeQuasicategories.{u} :=
  let Gobj : (AsSmall.{u + 1} C)ᵒᵖ → SmallQuasicategory.{u} :=
    fun x ↦ ⟨G.obj (AsSmall.down.{u, u, u + 1}.obj x.unop), hG _⟩
  enrichedFunctorFromDiscrete
    (D := SmallQuasicategory.{u}ᵒᵖ)
    (fun x ↦ op (Gobj x))
    (fun {x y} f ↦ catInfinity.homPointEquiv (Gobj y) (Gobj x) (G.map (AsSmall.down.{u, u, u + 1}.map f.unop)))
    (fun x ↦
      (congrArg (catInfinity.homPointEquiv (Gobj x) (Gobj x))
        (by rw [unop_id, CategoryTheory.Functor.map_id, G.map_id])).trans
        (catInfinity.homPointEquiv_id (Gobj x)))
    (fun {x y z} f g ↦
      (congrArg (catInfinity.homPointEquiv (Gobj z) (Gobj x))
        (by rw [unop_comp, CategoryTheory.Functor.map_comp, G.map_comp])).trans
        (ambientOpposite_homPointEquiv_comp (X := Gobj x) (Y := Gobj y) (Z := Gobj z)
          (G.map (AsSmall.down.{u, u, u + 1}.map g.unop))
          (G.map (AsSmall.down.{u, u, u + 1}.map f.unop))))

private theorem oppositeAmbientFunctorOfDiagram_square (G : C ⥤ SSet.{u})
    (hG : ∀ c, (G.obj c).Quasicategory) :
    coherentRealization.map
        (SSet.opFunctor.map (strictQuasicategoryDiagramNerve G hG) ≫
          catInfinity.oppositeIso.{u}.hom) ≫
      coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u} =
    (coherentRealization.map (SSet.opFunctor.map (uliftNerveIso C).hom) ≫
      ordinaryOppositeAugmentation (AsSmall.{u + 1} C)) ≫
      oppositeAmbientFunctorOfDiagram G hG := by
  let C' := AsSmall.{u + 1} C
  let i := oppositeAmbientFunctorOfDiagram G hG
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  have hL : (coherentRealizationAdjunction.homEquiv _ _)
      (coherentRealization.map
          (SSet.opFunctor.map (strictQuasicategoryDiagramNerve G hG) ≫
            catInfinity.oppositeIso.{u}.hom) ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}) =
      SSet.opFunctor.map (strictQuasicategoryDiagramNerve G hG) ≫
        catInfinity.oppositeIso.{u}.hom :=
    (congrArg (coherentRealizationAdjunction.homEquiv _ _)
      (coherentRealizationAdjunction.homEquiv_counit _ _ _).symm).trans
      (Equiv.apply_symm_apply _ _)
  rw [hL, Category.assoc, Adjunction.homEquiv_naturality_left,
    ordinaryOppositeAugmentation, Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  rw [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply]
  apply SSet.hom_ext
  intro d
  rcases d with ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  let x : ComposableArrows C n := (opObjEquiv z).down
  let x' : ComposableArrows C' n := x ⋙ AsSmall.up.{u, u, u + 1}
  have hinv := nerveOpIso_inv_app C' x'
  change (catInfinity.oppositeIso.{u}.hom.app (op ⦋n⦌))
      (opObjEquiv.symm ((discreteNerveChain x').comp SSet.{u + 1}
        (strictQuasicategoryDiagramEnriched G hG))) =
    (discreteNerveChain ((nerveOpIso C').inv.app (op ⦋n⦌) (opObjEquiv.symm x'))).comp SSet.{u + 1} i
  rw [hinv]
  refine EnrichedFunctor.ext SSet.{u + 1} (fun k ↦ rfl) fun a b ↦ ?_
  let A : SmallQuasicategory.{u} := ⟨G.obj (x.obj a.as.down.rev), hG _⟩
  let B : SmallQuasicategory.{u} := ⟨G.obj (x.obj b.as.down.rev), hG _⟩
  change (((NativeCoherentOpposite.revForward ⦋n⦌).map a b ≫
      ((discreteNerveChain x').map _ _ ≫
        (strictQuasicategoryDiagramEnriched G hG).map _ _)) ≫ 𝟙 _) =
    ((discreteNerveChain (reverseNerveChain C' x')).map a b ≫ i.map _ _) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  apply SSet.hom_ext
  intro e
  apply ConcreteCategory.hom_ext
  intro p
  let p : ComposableArrows (SimplicialThickening.Path a.as b.as) e.unop.len := p
  change (catInfinity.homPointEquiv B A
      (G.map (AsSmall.down.{u, u, u + 1}.map
        (((discreteNerveChain x').map _ _).app e
          (((NativeCoherentOpposite.revForward ⦋n⦌).map a b).app e p))))).app e PUnit.unit =
    (catInfinity.homPointEquiv B A
      (G.map (AsSmall.down.{u, u, u + 1}.map
        (((discreteNerveChain (reverseNerveChain C' x')).map a b).app e p).unop))).app e PUnit.unit
  exact congrArg (fun k : x.obj b.as.down.rev ⟶ x.obj a.as.down.rev ↦
    (catInfinity.homPointEquiv B A (G.map k)).app e PUnit.unit)
    (congrArg x.map (Subsingleton.elim _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Given an objectwise isomorphism `e : F ⋙ SSet.opFunctor ≅ G`, restricting
`ambientMarkedEvaluation` along `oppositeAmbientFunctorOfDiagram G hG` recovers
the ordinary opposite marked presheaf of `liftedDiagram F`. -/
private def restrictAmbientToOrdinaryOppositeIsoOfIso {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).Quasicategory) (hG : ∀ c, (G.obj c).Quasicategory)
    (eIso : F ⋙ SSet.opFunctor ≅ G) :
    ordinaryOppositeMarkedPresheaf
        (relativeNerveEquivalenceMarkedDiagram (liftedDiagram F) (liftedDiagram_quasicategory F hF)) ≅
      (MarkedSimplicialPresheafDiagram.restrict (oppositeAmbientFunctorOfDiagram G hG)).obj
        ambientMarkedEvaluation.{u} := by
  let C' := AsSmall.{u + 1} C
  let F' := liftedDiagram F
  let hF' := liftedDiagram_quasicategory F hF
  let i := oppositeAmbientFunctorOfDiagram G hG
  let P := ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F' hF')
  let R := (MarkedSimplicialPresheafDiagram.restrict i).obj ambientMarkedEvaluation.{u}
  let cmp (x : OrdinaryOppositeBase C') :
      P.diagram.presheaf.value x ≅ R.diagram.presheaf.value x :=
    SSet.uliftFunctor.{u + 1, u}.mapIso (eIso.app (AsSmall.down.{u, u, u + 1}.obj x.unop))
  have hR_action (x y : OrdinaryOppositeBase C') (d : SimplexCategoryᵒᵖ)
      (g : (x ⟶[SSet.{u + 1}] y).obj d) (v : (R.diagram.presheaf.value y).obj d) :
      (R.diagram.presheaf.action x y).app d ⟨g, v⟩ =
        (SSet.uliftFunctor.{u + 1, u}.map
          (G.map (AsSmall.down.{u, u, u + 1}.map
            (show (show C'ᵒᵖ from x) ⟶ (show C'ᵒᵖ from y) from g).unop))).app d v := by
    let a : C' := x.unop
    let b : C' := y.unop
    let f : b ⟶ a := (show (op a : C'ᵒᵖ) ⟶ op b from g).unop
    have hres := SimplicialPresheafDiagram.restrictValueIso_action i
      ambientMarkedEvaluation.{u}.diagram x y
    change (R.diagram.presheaf.action x y ≫ 𝟙 _) =
      (i.map x y ⊗ₘ 𝟙 _) ≫ ambientMarkedEvaluation.{u}.diagram.presheaf.action (i.obj x) (i.obj y) at hres
    rw [Category.comp_id] at hres
    have ha : ambientMarkedEvaluation.{u}.diagram.presheaf.action (i.obj x) (i.obj y) =
        eval (i.obj x) (i.obj y) :=
      SimplicialPresheaf.ofAction_action _ eval eval_id eval_comp (i.obj x) (i.obj y)
    rw [ha, eval_eq] at hres
    have hpt := ConcreteCategory.congr_hom (NatTrans.congr_app hres d) ⟨g, v⟩
    refine hpt.trans ?_
    change ((β_ _ _).hom ≫ uncurry (J (i.obj x) (i.obj y))).app d
        ⟨(i.map x y).app d g, v⟩ = _
    rw [app_eval]
    have hmap : (J (i.obj x) (i.obj y)).app d ((i.map x y).app d g) =
        (curry' (SSet.uliftFunctor.{u + 1, u}.map
          (G.map (AsSmall.down.{u, u, u + 1}.map f)))).app d PUnit.unit := by
      have hc := catInfinity.homPointEquiv_homInclusion
        (C := ⟨G.obj (AsSmall.down.{u, u, u + 1}.obj b), hG _⟩)
        (D := ⟨G.obj (AsSmall.down.{u, u, u + 1}.obj a), hG _⟩)
        (G.map (AsSmall.down.{u, u, u + 1}.map f))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hc d) PUnit.unit
    rw [hmap]
    have hu : uncurry (curry' (SSet.uliftFunctor.{u + 1, u}.map
        (G.map (AsSmall.down.{u, u, u + 1}.map f)))) =
        (ρ_ _).hom ≫ SSet.uliftFunctor.{u + 1, u}.map
          (G.map (AsSmall.down.{u, u, u + 1}.map f)) :=
      uncurry_curry _
    rw [uncurry_eq] at hu
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hu d) ⟨v, PUnit.unit⟩
  have hcomm (x y : OrdinaryOppositeBase C') :
      P.diagram.presheaf.action x y ≫ (cmp x).hom =
        (x ⟶[SSet.{u + 1}] y) ◁ (cmp y).hom ≫ R.diagram.presheaf.action x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, v⟩
    let a : C' := x.unop
    let b : C' := y.unop
    let f : b ⟶ a := (show (op a : C'ᵒᵖ) ⟶ op b from g).unop
    change ((cmp x).hom).app d (((ordinaryOppositePresheaf F').action (op a) (op b)).app d ⟨f.op, v⟩) =
      (R.diagram.presheaf.action x y).app d ⟨g, ((cmp y).hom).app d v⟩
    rw [ordinaryOppositePresheaf_action_app F' a b f v, hR_action]
    have hnat : (SSet.opFunctor.map (F.map (AsSmall.down.{u, u, u + 1}.map f)) ≫
        eIso.hom.app (AsSmall.down.{u, u, u + 1}.obj a)) =
      (eIso.hom.app (AsSmall.down.{u, u, u + 1}.obj b) ≫ G.map (AsSmall.down.{u, u, u + 1}.map f)) :=
      eIso.hom.naturality (AsSmall.down.{u, u, u + 1}.map f)
    have hnatU := congrArg (SSet.uliftFunctor.{u + 1, u}.map) hnat
    rw [Functor.map_comp, Functor.map_comp] at hnatU
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hnatU d) v
  have hcommInv (x y : OrdinaryOppositeBase C') :
      R.diagram.presheaf.action x y ≫ (cmp x).inv =
        (x ⟶[SSet.{u + 1}] y) ◁ (cmp y).inv ≫ P.diagram.presheaf.action x y := by
    rw [← cancel_mono (cmp x).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, hcomm, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
  have hmark (x : OrdinaryOppositeBase C')
      (e : (Δ[1] : SSet.{u + 1}) ⟶ P.diagram.presheaf.value x) :
      e ∈ P.marked x ↔ e ≫ (cmp x).hom ∈ R.marked x := by
    let : (F'.obj x.unop).Quasicategory := hF' x.unop
    let : ((F'.obj x.unop).op).Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    let : (P.diagram.presheaf.value x).Quasicategory :=
      (inferInstance : ((F'.obj x.unop).op).Quasicategory)
    let : (R.diagram.presheaf.value x).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 (hG _)
    have hL : e ∈ P.marked x ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
      change unopEdge e ∈ ((relativeNerveEquivalenceMarkedDiagram F' hF').obj x.unop).marked ↔ _
      rw [equivalenceMarkedDiagram_marks F' hF' x.unop (unopEdge e), yonedaEquiv_unopEdge]
      exact invStruct_unop_iff _
    have hR' : e ≫ (cmp x).hom ∈ R.marked x ↔
        Nonempty (Edge.mk' (SSet.yonedaEquiv (e ≫ (cmp x).hom))).InvStruct :=
      mem_natural_iff_invStruct_terminal _ (isCartesianFibration_toPoint _)
        stdSimplex.isTerminalObj₀ (e ≫ (cmp x).hom)
    rw [hL, hR']
    constructor
    · intro h
      have := comp_mem_naturalOverPoint (cmp x).hom
        ((mem_natural_iff_invStruct_terminal _ (isCartesianFibration_toPoint _)
          stdSimplex.isTerminalObj₀ e).2 h)
      exact (mem_natural_iff_invStruct_terminal _ (isCartesianFibration_toPoint _)
        stdSimplex.isTerminalObj₀ _).1 this
    · intro h
      have := comp_mem_naturalOverPoint (cmp x).inv
        ((mem_natural_iff_invStruct_terminal _ (isCartesianFibration_toPoint _)
          stdSimplex.isTerminalObj₀ (e ≫ (cmp x).hom)).2 h)
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
      exact (mem_natural_iff_invStruct_terminal _ (isCartesianFibration_toPoint _)
        stdSimplex.isTerminalObj₀ e).1 this
  let toHom : P.diagram ⟶ R.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun x ↦ (cmp x).hom) hcomm
  let invHom : R.diagram ⟶ P.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun x ↦ (cmp x).inv) hcommInv
  refine ⟨⟨toHom, fun x e he ↦ ?_⟩, ⟨invHom, fun x e he ↦ ?_⟩, ?_, ?_⟩
  · change e ≫ SimplicialPresheaf.Transformation.mapValue toHom x ∈ R.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact (hmark x e).1 he
  · change e ≫ SimplicialPresheaf.Transformation.mapValue invHom x ∈ P.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    apply (hmark x (e ≫ (cmp x).inv)).2
    rwa [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component (toHom ≫ invHom) x =
      SimplicialPresheafDiagram.component (𝟙 P.diagram) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue toHom x ≫
      SimplicialPresheaf.Transformation.mapValue invHom x = 𝟙 _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.hom_inv_id]
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component (invHom ≫ toHom) x =
      SimplicialPresheafDiagram.component (𝟙 R.diagram) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue invHom x ≫
      SimplicialPresheaf.Transformation.mapValue toHom x = 𝟙 _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
private def restrictIdIso {B : SmallSimplicialCategory.{u + 1}}
    (D : MarkedSimplicialPresheafDiagram B) :
    (MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj D ≅ D := by
  let P := (MarkedSimplicialPresheafDiagram.restrict (𝟙 B)).obj D
  have hact (x y : B) : P.diagram.presheaf.action x y = D.diagram.presheaf.action x y := by
    have h := SimplicialPresheafDiagram.restrictValueIso_action (𝟙 B) D.diagram x y
    change P.diagram.presheaf.action x y ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ D.diagram.presheaf.action x y at h
    simpa only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] using h
  let toHom : P.diagram ⟶ D.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp, hact])
  let invHom : D.diagram ⟶ P.diagram :=
    SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp, hact])
  refine ⟨⟨toHom, fun x e he ↦ ?_⟩, ⟨invHom, fun x e he ↦ ?_⟩, ?_, ?_⟩
  · change e ≫ SimplicialPresheaf.Transformation.mapValue toHom x ∈ D.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he
  · change e ≫ SimplicialPresheaf.Transformation.mapValue invHom x ∈ P.marked x
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
    exact he
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component (toHom ≫ invHom) x =
      SimplicialPresheafDiagram.component (𝟙 P.diagram) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue toHom x ≫
      SimplicialPresheaf.Transformation.mapValue invHom x = 𝟙 _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    change SimplicialPresheafDiagram.component (invHom ≫ toHom) x =
      SimplicialPresheafDiagram.component (𝟙 D.diagram) x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id]
    change SimplicialPresheaf.Transformation.mapValue invHom x ≫
      SimplicialPresheaf.Transformation.mapValue toHom x = 𝟙 _
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction,
      SimplicialPresheaf.Transformation.mapValue_ofAction, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private def oppositeMarkedRelativeNerveIsoNatural (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    MarkedSSetOver.mk
      (MarkedSSet.natural (opFunctor.map (relativeNerveProjection F))
        (show IsCartesianFibration (opFunctor.map (relativeNerveProjection F)) from
          isCocartesianFibration_relativeNerveProjection hF))
      (opFunctor.map (relativeNerveProjection F)) ≅
    (MarkedSSet.oppositeOver (nerve C)).obj
      (markedRelativeNerveFunctor.obj (relativeNerveEquivalenceMarkedDiagram F hF)) := by
  let G := relativeNerveEquivalenceMarkedDiagram F hF
  have hp : IsCartesianFibration (opFunctor.map (relativeNerveProjection F)) :=
    isCocartesianFibration_relativeNerveProjection hF
  have hmem (e : (Δ[1] : SSet.{u}) ⟶ (relativeNerve F).op) :
      e ∈ (MarkedSSet.natural (opFunctor.map (relativeNerveProjection F)) hp).marked ↔
      e ∈ (markedRelativeNerve G).op.marked := by
    rw [mem_natural_marked_iff hp e, mem_op_marked_iff, mem_markedRelativeNerve_iff]
    have hOp : LeanFormalizations.Quasicategories.opEdgeMap (unopEdge e) = e := by
      apply SSet.yonedaEquiv.injective
      apply SSet.opObjEquiv.injective
      rw [← yonedaEquiv_unopEdge, ← yonedaEquiv_unopEdge, unopEdge_opEdgeMap]
    change IsCartesianEdge (opFunctor.map (relativeNerveProjection F)) e ↔
      edgeTargetValue (unopEdge e) ∈ (G.obj _).marked
    rw [equivalenceMarkedDiagram_marks F hF]
    change IsCartesianEdge (opFunctor.map (relativeNerveProjection F)) e ↔
      IsEquivalenceInTarget (unopEdge e)
    rw [← isCocartesianEdge_iff_isEquivalenceInTarget hF (unopEdge e)]
    change IsCartesianEdge (opFunctor.map (relativeNerveProjection F)) e ↔
      IsCartesianEdge (opFunctor.map (relativeNerveProjection F))
        (LeanFormalizations.Quasicategories.opEdgeMap (unopEdge e))
    rw [hOp]
  let toM : MarkedSSet.natural (opFunctor.map (relativeNerveProjection F)) hp ⟶
      (markedRelativeNerve G).op :=
    { hom := 𝟙 (relativeNerve F).op
      map_mem := fun {e} he ↦ by
        have hc : e ≫ 𝟙 (relativeNerve F).op = e := Category.comp_id e
        exact hc.symm ▸ (hmem e).1 he }
  let invM : (markedRelativeNerve G).op ⟶
      MarkedSSet.natural (opFunctor.map (relativeNerveProjection F)) hp :=
    { hom := 𝟙 (relativeNerve F).op
      map_mem := fun {e} he ↦ by
        have hc : e ≫ 𝟙 (relativeNerve F).op = e := Category.comp_id e
        exact hc.symm ▸ (hmem e).2 he }
  let eM : MarkedSSet.natural (opFunctor.map (relativeNerveProjection F)) hp ≅
      (markedRelativeNerve G).op :=
    { hom := toM
      inv := invM
      hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
      inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _) }
  refine Over.isoMk eM ?_
  apply MarkedSSet.hom_ext
  change 𝟙 _ ≫ opFunctor.map (markedRelativeNerveProjection G).hom ≫ 𝟙 _ =
    opFunctor.map (relativeNerveProjection F)
  rw [Category.id_comp, Category.comp_id, markedRelativeNerveProjection_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEquivalence_pullback_of_isIso {T S : SSet.{u}} (e : T ≅ S)
    {X Y : MarkedSSetOver S} (hX : markedAnodyne.rlp X.hom) (hY : markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : IsCartesianEquivalence f) :
    IsCartesianEquivalence ((Over.pullback (sharp.map e.hom)).map f) := by
  have hPX : markedAnodyne.rlp ((Over.pullback (sharp.map e.hom)).obj X).hom :=
    markedAnodyne.rlp.of_isPullback (IsPullback.of_hasPullback X.hom (sharp.map e.hom)) hX
  have hPY : markedAnodyne.rlp ((Over.pullback (sharp.map e.hom)).obj Y).hom :=
    markedAnodyne.rlp.of_isPullback (IsPullback.of_hasPullback Y.hom (sharp.map e.hom)) hY
  refine (cartesianEquivalence_iff_underlying_vertexFibers hPX hPY _).2 fun s ↦ ?_
  have hfib := (cartesianEquivalence_iff_underlying_vertexFibers hX hY f).1 hf (s ≫ e.hom)
  let pX := (IsPullback.of_hasPullback X.hom (sharp.map e.hom)).map forget
  let pY := (IsPullback.of_hasPullback Y.hom (sharp.map e.hom)).map forget
  let pX' := (IsPullback.of_hasPullback ((Over.pullback (sharp.map e.hom)).obj X).hom.hom s).paste_horiz pX
  let pY' := (IsPullback.of_hasPullback ((Over.pullback (sharp.map e.hom)).obj Y).hom.hom s).paste_horiz pY
  let isoX := pX'.isoPullback
  let isoY := pY'.isoPullback
  have hcomm :
      baseChangeMap
          (r := ((Over.pullback (sharp.map e.hom)).map f).left.hom)
          (congrArg Hom.hom (Over.w ((Over.pullback (sharp.map e.hom)).map f))) s ≫ isoY.hom =
        isoX.hom ≫ baseChangeMap
          (r := f.left.hom) (congrArg Hom.hom (Over.w f)) (s ≫ e.hom) := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, Category.assoc]
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ (pullback.fst Y.hom (sharp.map e.hom)).hom =
        isoX.hom ≫ pullback.lift _ _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
      have h1 : ((Over.pullback (sharp.map e.hom)).map f).left.hom ≫
          (pullback.fst Y.hom (sharp.map e.hom)).hom =
          (pullback.fst X.hom (sharp.map e.hom)).hom ≫ f.left.hom :=
        congrArg Hom.hom
          (show ((Over.pullback (sharp.map e.hom)).map f).left ≫
              pullback.fst Y.hom (sharp.map e.hom) =
            pullback.fst X.hom (sharp.map e.hom) ≫ f.left from
              pullback.lift_fst _ _ _)
      rw [h1, ← Category.assoc]
      exact (congrArg (· ≫ f.left.hom) (IsPullback.isoPullback_hom_fst pX')).symm
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc]
      change pullback.lift _ _ _ ≫ pullback.snd _ _ =
        isoX.hom ≫ pullback.lift _ _ _ ≫ pullback.snd _ _
      rw [pullback.lift_snd, pullback.lift_snd]
      exact (IsPullback.isoPullback_hom_snd pX').symm
  apply SSet.categoricalEquivalences.of_postcomp _ isoY.hom (SSet.categoricalEquivalences.of_isIso _)
  rw [hcomm]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hfib

/-- The lifted opposite relative nerve projection is a Cartesian fibration. -/
public theorem isCartesianFibration_opposite_ulift_relativeNerveProjection
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCartesianFibration
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F))) := by
  have hsq : IsPullback (SSet.opFunctor.map (uliftRelativeNerveIso F).hom)
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F)))
      (SSet.opFunctor.map (relativeNerveProjection (liftedDiagram F)))
      (SSet.opFunctor.map (uliftNerveIso C).hom) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [← Functor.map_comp, ← Functor.map_comp, uliftRelativeNerveIso_hom_projection]⟩
  exact isCartesianFibration_of_isPullback hsq
    (isCocartesianFibration_relativeNerveProjection (liftedDiagram_quasicategory F hF))

set_option backward.isDefEq.respectTransparency false in
/-- General universal-pullback comparison given an objectwise isomorphism
`eIso : F ⋙ SSet.opFunctor ≅ G`: yields a marked map from the naturally marked
lifted opposite relative nerve of `F` to the pullback of
`ambientMarkedUniversalProjection` along `op (strictQuasicategoryDiagramNerve G hG) ≫ oppositeIso.hom`. -/
private def markedRelativeNerveUniversalComparisonOfIso {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).Quasicategory) (hG : ∀ c, (G.obj c).Quasicategory)
    (eIso : F ⋙ SSet.opFunctor ≅ G) :
    MarkedSSetOver.mk
        (MarkedSSet.natural
          (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F)))
          (isCartesianFibration_opposite_ulift_relativeNerveProjection F hF))
        (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F))) ⟶
      (Over.pullback (MarkedSSet.sharp.map
        (SSet.opFunctor.map (strictQuasicategoryDiagramNerve G hG) ≫
          catInfinity.oppositeIso.{u}.hom))).obj
        ambientMarkedUniversalProjection.{u} := by
  let C' := AsSmall.{u + 1} C
  let F' := liftedDiagram F
  let hF' := liftedDiagram_quasicategory F hF
  let eT := SSet.opFunctor.mapIso (uliftNerveIso C)
  let p := SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F))
  let p' := SSet.opFunctor.map (relativeNerveProjection F')
  have hp : IsCartesianFibration p :=
    isCartesianFibration_opposite_ulift_relativeNerveProjection F hF
  have hp' : IsCartesianFibration p' := isCocartesianFibration_relativeNerveProjection hF'
  have hsq : IsPullback (SSet.opFunctor.map (uliftRelativeNerveIso F).hom) p p' eT.hom :=
    IsPullback.of_horiz_isIso ⟨by
      rw [← CategoryTheory.Functor.map_comp, uliftRelativeNerveIso_hom_projection,
        CategoryTheory.Functor.map_comp]
      rfl⟩
  have hpb := isPullback_naturalHom_of_isPullback hsq hp'
  let eSrc₁ : MarkedSSetOver.mk (MarkedSSet.natural p hp) p ≅
      (Over.pullback (sharp.map eT.hom)).obj (MarkedSSetOver.mk (MarkedSSet.natural p' hp') p') :=
    Over.isoMk hpb.isoPullback hpb.isoPullback_hom_snd
  let eSrc₂ := (Over.pullback (sharp.map eT.hom)).mapIso (oppositeMarkedRelativeNerveIsoNatural F' hF')
  let m := (Over.pullback (sharp.map eT.hom)).map
    (markedRelativeNerveComparisonOver (relativeNerveEquivalenceMarkedDiagram F' hF'))
  let φT := coherentRealization.map eT.hom ≫ ordinaryOppositeAugmentation C'
  let eTgt₁ := (coherentMarkedUnstraighteningPullbackIso eT.hom (𝟙 (OrdinaryOppositeBase C'))
      φT (ordinaryOppositeAugmentation C') (Category.comp_id φT).symm).app
    (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F' hF'))
  let eTgt₁' := (coherentMarkedUnstraighteningFunctor φT).mapIso
    (restrictIdIso (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F' hF')))
  let eTgt₂ := (coherentMarkedUnstraighteningFunctor φT).mapIso
    (restrictAmbientToOrdinaryOppositeIsoOfIso hF hG eIso)
  let eTgt₃ := ((coherentMarkedUnstraighteningPullbackIso
      (SSet.opFunctor.map (strictQuasicategoryDiagramNerve G hG) ≫
        catInfinity.oppositeIso.{u}.hom)
      (oppositeAmbientFunctorOfDiagram G hG)
      φT (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u})
      (oppositeAmbientFunctorOfDiagram_square G hG)).app ambientMarkedEvaluation.{u}).symm
  exact eSrc₁.hom ≫ eSrc₂.hom ≫ m ≫ eTgt₁.hom ≫ eTgt₁'.hom ≫ eTgt₂.hom ≫ eTgt₃.hom

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEquivalence_markedRelativeNerveUniversalComparisonOfIso
    {F G : C ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).Quasicategory) (hG : ∀ c, (G.obj c).Quasicategory)
    (eIso : F ⋙ SSet.opFunctor ≅ G) :
    IsCartesianEquivalence (markedRelativeNerveUniversalComparisonOfIso hF hG eIso) := by
  let C' := AsSmall.{u + 1} C
  let F' := liftedDiagram F
  let hF' := liftedDiagram_quasicategory F hF
  let eT := SSet.opFunctor.mapIso (uliftNerveIso C)
  let W := cartesianEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)).op
  have hX : markedAnodyne.rlp ((oppositeOver (nerve C')).obj
      (markedRelativeNerveFunctor.obj (relativeNerveEquivalenceMarkedDiagram F' hF'))).hom :=
    (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2
      (rlp_op_markedRelativeNerveProjection _ hF' (equivalenceMarkedDiagram_marks F' hF'))
  have hm : IsCartesianEquivalence ((Over.pullback (sharp.map eT.hom)).map
      (markedRelativeNerveComparisonOver (relativeNerveEquivalenceMarkedDiagram F' hF'))) :=
    isCartesianEquivalence_pullback_of_isIso eT hX (classifiedOrdinaryDiagramOver_rlp F' hF') _
      (isCartesianEquivalence_markedRelativeNerveComparisonOver F' hF')
  let φT := coherentRealization.map eT.hom ≫ ordinaryOppositeAugmentation C'
  let eTgt₁ := (coherentMarkedUnstraighteningPullbackIso eT.hom (𝟙 (OrdinaryOppositeBase C'))
      φT (ordinaryOppositeAugmentation C') (Category.comp_id φT).symm).app
    (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F' hF'))
  have hTgt₁ : IsIso eTgt₁.hom := inferInstance
  unfold markedRelativeNerveUniversalComparisonOfIso
  exact W.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
    (W.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
      (W.comp_mem _ _ hm
        (W.comp_mem _ _ (isCartesianEquivalence_of_isIso eTgt₁.hom)
          (W.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
            (W.comp_mem _ _ (isCartesianEquivalence_of_isIso _)
              (isCartesianEquivalence_of_isIso _))))))

/-- Explicit marked comparison from the naturally marked lifted opposite
relative nerve to the pullback of `ambientMarkedUniversalProjection` along
`strictQuasicategoryDiagramOppositeNerve F hF`, assembled via
`coherentMarkedUnstraighteningPullbackIso` and
`markedRelativeNerveComparisonOver`. -/
public def markedRelativeNerveUniversalComparison (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    MarkedSSetOver.mk
        (MarkedSSet.natural
          (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F)))
          (isCartesianFibration_opposite_ulift_relativeNerveProjection F hF))
        (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F))) ⟶
      (Over.pullback (MarkedSSet.sharp.map (strictQuasicategoryDiagramOppositeNerve F hF))).obj
        ambientMarkedUniversalProjection.{u} :=
  markedRelativeNerveUniversalComparisonOfIso hF (fun c ↦ letI := hF c; quasicategory_op)
    (Iso.refl (F ⋙ SSet.opFunctor))

/-- The universal-pullback comparison `markedRelativeNerveUniversalComparison`
is a Cartesian equivalence over `((nerve C)↑)ᵒᵖ`. -/
public theorem isCartesianEquivalence_markedRelativeNerveUniversalComparison
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCartesianEquivalence (markedRelativeNerveUniversalComparison F hF) :=
  isCartesianEquivalence_markedRelativeNerveUniversalComparisonOfIso hF
    (fun c ↦ letI := hF c; quasicategory_op) (Iso.refl (F ⋙ SSet.opFunctor))

/-- HTT Proposition 3.2.5.21(3): the lifted opposite relative nerve is
classified in the sense of HTT §3.3.2 by `strictQuasicategoryDiagramOppositeNerve F hF`,
the opposite of the nerve of the objectwise opposite diagram `F ⋙ SSet.opFunctor`.
This follows the printed proof (`Un⁺_φ(fᵒᵖ)`) and the corrected coCartesian clause
of HTT Definition 3.3.2.2 (source erratum, Hub #3655). With that clause read
literally, `op (strictQuasicategoryDiagramNerve F hF) ≫ catInfinity.oppositeIso.hom`
does not classify this fibration when some `F c` and `(F c)ᵒᵖ` are inequivalent. -/
public theorem isCartesianClassifiedBy_opposite_relativeNerve (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F)))
      (strictQuasicategoryDiagramOppositeNerve F hF) :=
  ⟨isCartesianFibration_opposite_ulift_relativeNerveProjection F hF,
    markedRelativeNerveUniversalComparison F hF,
    isCartesianEquivalence_markedRelativeNerveUniversalComparison F hF⟩

/-- Applying the universal comparison to `F ⋙ SSet.opFunctor` via the double-opposite
isomorphism `opFunctorCompOpFunctorIso` shows directly that
`op (strictQuasicategoryDiagramNerve F hF) ≫ catInfinity.oppositeIso.hom` classifies
`(relativeNerveProjection (F ⋙ SSet.opFunctor))↑ᵒᵖ`. -/
public theorem isCartesianClassifiedBy_opposite_relativeNerve_opDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map
        (relativeNerveProjection (F ⋙ SSet.opFunctor))))
      (SSet.opFunctor.map (strictQuasicategoryDiagramNerve F hF) ≫
        catInfinity.oppositeIso.{u}.hom) :=
  ⟨isCartesianFibration_opposite_ulift_relativeNerveProjection (F ⋙ SSet.opFunctor)
      (fun c ↦ letI := hF c; quasicategory_op),
    markedRelativeNerveUniversalComparisonOfIso
      (fun c ↦ letI := hF c; quasicategory_op) hF
      (Functor.associator F SSet.opFunctor SSet.opFunctor ≪≫
        Functor.isoWhiskerLeft F SSet.opFunctorCompOpFunctorIso ≪≫ F.rightUnitor),
    isCartesianEquivalence_markedRelativeNerveUniversalComparisonOfIso
      (fun c ↦ letI := hF c; quasicategory_op) hF
      (Functor.associator F SSet.opFunctor SSet.opFunctor ≪≫
        Functor.isoWhiskerLeft F SSet.opFunctorCompOpFunctorIso ≪≫ F.rightUnitor)⟩

/-- **HTT Proposition 3.2.5.21.** For a strict diagram `F : C ⥤ SSet.{u}` of
quasicategories:
1. `relativeNerveProjection F` is a coCartesian fibration;
2. an edge of `relativeNerve F` is coCartesian iff its target-value edge is an
   equivalence;
3. the lifted opposite Cartesian fibration is classified in the sense of HTT
   §3.3.2 (`IsCartesianClassifiedBy`) by `strictQuasicategoryDiagramOppositeNerve F hF`,
   targeting Book `main`'s `ambientOppositeCatInfinity` via `HigherToposTheory.catInfinity`
   and `catInfinity.oppositeIso`.

Clause (3) follows the printed proof: `pᵒᵖ` is classified by the opposite of the
nerve of the objectwise opposite diagram `F ⋙ SSet.opFunctor`, which is the
corrected coCartesian clause of HTT Definition 3.3.2.2 (source erratum, Hub #3655).
With the coCartesian clause of 3.3.2.2 read literally, `N(F)ᵒᵖ` does not classify
`pᵒᵖ` when some `F c` and `(F c)ᵒᵖ` are inequivalent. -/
public theorem relativeNerve_quasicategoryDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCocartesianFibration (relativeNerveProjection F) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F,
      IsCocartesianEdge (relativeNerveProjection F) e ↔ IsEquivalenceInTarget e) ∧
    IsCartesianClassifiedBy
      (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (relativeNerveProjection F)))
      (strictQuasicategoryDiagramOppositeNerve F hF) :=
  ⟨isCocartesianFibration_relativeNerveProjection hF,
    isCocartesianEdge_iff_isEquivalenceInTarget hF,
    isCartesianClassifiedBy_opposite_relativeNerve F hF⟩

end

end HigherToposTheory.RelativeNerve

end
