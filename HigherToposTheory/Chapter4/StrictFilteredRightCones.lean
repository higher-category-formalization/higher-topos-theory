module

public import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
public import HigherToposTheory.Chapter4.RelativeNerveComparison
public import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences

/-!
# The relative nerve of a strict cocone over the right cone

For a cocone of simplicial sets on a small ordinary category, extend the
diagram across its join with a terminal point. The relative nerve of this
extension has the original relative nerve as its restriction and the cocone
vertex as its apex fiber. Terminal evaluation after the restriction inclusion
is the cocone map from the original relative nerve.

For Kan values, the right-cone criterion then detects the geometric weak
equivalence of this map by left anodyneness. For an ordinary filtered diagram,
it detects precisely the geometric weak equivalence of the map from the
ordinary colimit to the cocone vertex. This supplies the strict diagram
calculation in the setting of
[HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- The ordinary right cone of a small category, formed by adjoining one
object with a unique arrow into it from each original object. -/
abbrev OrdinaryRightCone (C : Type u) [SmallCategory C] : Type u := Join C (ULift.{u} (Fin 1))

namespace OrdinaryRightCone

variable (C : Type u) [SmallCategory C]

/-- The added terminal object of the categorical right cone. -/
abbrev apex : OrdinaryRightCone C := Join.right (ULift.up 0)

/-- The inclusion of the original category into its ordinary right cone. -/
abbrev incl : C ⥤ OrdinaryRightCone C := Join.inclLeft _ _

/-- The apex is terminal in the ordinary right cone. -/
def apexIsTerminal : IsTerminal (apex C) := by
  refine IsTerminal.ofUniqueHom (fun X ↦ ?_) (fun X f ↦ ?_)
  · cases X with
    | left a => exact Join.edge a (ULift.up 0)
    | right a => exact ULift.up (homOfLE (le_of_eq (Subsingleton.elim a (ULift.up 0))))
  · cases X with
    | left a => exact Subsingleton.elim _ _
    | right a =>
        apply ULift.ext
        exact Subsingleton.elim _ _

/-- The nerve of the ordinary right cone is the simplicial right cone of the
ordinary nerve. -/
def nerveIso : nerve (OrdinaryRightCone C) ≅ simplicialRightCone (nerve C) :=
  nerveJoinIso C (ULift.{u} (Fin 1)) ≪≫
    simplicialJoinBifunctor.mapIso ((Iso.refl (nerve C)).prod (stdSimplex.isoNerve 0).symm)

@[reassoc]
theorem nerveIso_inv_base :
    simplicialRightConeDiagram.app (nerve C) ≫ (nerveIso C).inv = nerveMap (incl C) := by
  change simplicialJoinInl (nerve C) Δ[0] ≫
    (simplicialJoinBifunctor.map (𝟙 (nerve C) ×ₘ (stdSimplex.isoNerve 0).hom) ≫ _) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact nerveJoinIso_inl C (ULift.{u} (Fin 1))

@[reassoc]
theorem nerveIso_hom_base :
    nerveMap (incl C) ≫ (nerveIso C).hom = simplicialRightConeDiagram.app (nerve C) := by
  rw [← nerveIso_inv_base, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem nerveIso_inv_apex :
    simplicialRightConePoint.app (nerve C) ≫ (nerveIso C).inv =
      (SSet.const (nerveEquiv.symm (apex C)) : Δ[0] ⟶ nerve (OrdinaryRightCone C)) := by
  change simplicialJoinInr (nerve C) Δ[0] ≫
    (simplicialJoinBifunctor.map (𝟙 (nerve C) ×ₘ (stdSimplex.isoNerve 0).hom) ≫ _) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have h := congrArg ((stdSimplex.isoNerve.{u} 0).hom ≫ ·) (nerveJoinIso_inr C (ULift.{u} (Fin 1)))
  refine h.trans ?_
  apply (SSet.yonedaEquiv (n := ⦋0⦌)).injective
  erw [yonedaEquiv_comp, yonedaEquiv_const]
  apply ComposableArrows.ext₀
  exact congrArg Join.right (Subsingleton.elim _ (ULift.up (0 : Fin 1)))

@[reassoc]
theorem nerveIso_hom_apex :
    (SSet.const (nerveEquiv.symm (apex C)) : Δ[0] ⟶ nerve (OrdinaryRightCone C)) ≫
      (nerveIso C).hom = simplicialRightConePoint.app (nerve C) := by
  rw [← nerveIso_inv_apex, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end OrdinaryRightCone

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

/-- Extend a cocone to the ordinary right cone. The new object is sent to the
cocone vertex and the arrows into it are sent to the cocone legs. -/
@[expose]
def coconeExtendToRightCone (c : Cocone F) : OrdinaryRightCone C ⥤ SSet.{u} :=
  Join.mkFunctor F ((Functor.const _).obj c.pt)
    { app := fun p ↦ c.ι.app p.1
      naturality := by
        rintro ⟨x, a⟩ ⟨y, b⟩ ⟨f, g⟩
        exact c.ι.naturality f }

@[simp]
theorem coconeExtendToRightCone_apex (c : Cocone F) :
    (coconeExtendToRightCone c).obj (OrdinaryRightCone.apex C) = c.pt := rfl

@[simp]
theorem coconeExtendToRightCone_restrict (c : Cocone F) :
    OrdinaryRightCone.incl C ⋙ (coconeExtendToRightCone c) = F := rfl

theorem coconeExtendToRightCone_kanComplex (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    ∀ a, ((coconeExtendToRightCone c).obj a).KanComplex := by
  intro a
  cases a with
  | left a => exact hF a
  | right a => exact hc

/-- The relative nerve of a strict cocone, projected to the simplicial right
cone on the nerve of its ordinary indexing category. -/
def relativeNerveRightConeProjection (c : Cocone F) :
    relativeNerve (coconeExtendToRightCone c) ⟶ simplicialRightCone (nerve C) :=
  relativeNerveProjection (coconeExtendToRightCone c) ≫ (OrdinaryRightCone.nerveIso C).hom

/-- Inclusion of the relative nerve of the original diagram into the relative
nerve of its extension across the right cone. -/
def relativeNerveRightConeInclusion (c : Cocone F) :
    relativeNerve F ⟶ relativeNerve (coconeExtendToRightCone c) :=
  relativeNerveReindex (OrdinaryRightCone.incl C) (coconeExtendToRightCone c)

private theorem isPullback_nerveIso (c : Cocone F) :
    IsPullback (𝟙 (relativeNerve (coconeExtendToRightCone c))) (relativeNerveProjection (coconeExtendToRightCone c))
      (relativeNerveRightConeProjection c) (OrdinaryRightCone.nerveIso C).hom :=
  IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans rfl⟩

/-- The relative nerve of the original diagram is the pullback along the
actual inclusion of the base of the simplicial right cone. -/
theorem isPullback_relativeNerveRightConeBase (c : Cocone F) :
    IsPullback (relativeNerveRightConeInclusion c) (relativeNerveProjection F)
      (relativeNerveRightConeProjection c) (simplicialRightConeDiagram.app (nerve C)) := by
  have h := isPullback_relativeNerveReindex (OrdinaryRightCone.incl C) (coconeExtendToRightCone c)
  have s := h.paste_horiz (isPullback_nerveIso c)
  erw [Category.comp_id, OrdinaryRightCone.nerveIso_hom_base] at s
  exact s

/-- The cocone vertex is the strict fiber over the actual apex of the
simplicial right cone. -/
theorem isPullback_relativeNerveRightConeApex (c : Cocone F) :
    IsPullback (relativeNerveFiberInclusion (coconeExtendToRightCone c) (OrdinaryRightCone.apex C))
      (stdSimplex.isTerminalObj₀.from c.pt) (relativeNerveRightConeProjection c)
      (simplicialRightConePoint.app (nerve C)) := by
  have h := isPullback_relativeNerveFiber (coconeExtendToRightCone c) (OrdinaryRightCone.apex C)
  have s := h.paste_horiz (isPullback_nerveIso c)
  erw [Category.comp_id, OrdinaryRightCone.nerveIso_hom_apex] at s
  exact s

/-- With Kan diagram values and cocone vertex, the cone projection is a left
fibration. -/
theorem leftFibrations_relativeNerveRightConeProjection (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    leftFibrations (relativeNerveRightConeProjection c) :=
  leftFibrations.comp_mem _ _
    (leftFibrations_relativeNerveProjection _ (coconeExtendToRightCone_kanComplex c hF hc))
    (leftFibrations.of_isIso _)

/-- Evaluating at the apex after including the original relative nerve gives
the map induced by the cocone. -/
@[reassoc]
theorem relativeNerveRightConeInclusion_terminalEvaluation (c : Cocone F) :
    relativeNerveRightConeInclusion c ≫
      RelativeNerve.terminalEvaluation (coconeExtendToRightCone c) (OrdinaryRightCone.apexIsTerminal C) =
        relativeNerveCoconeMap c.ι := by
  ext d x
  rcases d with ⟨⟨n⟩⟩
  change _ = (relativeNerveCoconeMap c.ι).app (op ⦋n⦌) x
  erw [relativeNerveCoconeMap_app]
  let x : RelativeNerve.Simplex F n := x
  let a := x.base.right
  have h : (OrdinaryRightCone.apexIsTerminal C).from (Join.left a) =
      Join.edge a (ULift.up (0 : Fin 1)) := Subsingleton.elim _ _
  change yonedaEquiv (x.value (Fin.last n) ≫
      (coconeExtendToRightCone c).map ((OrdinaryRightCone.apexIsTerminal C).from (Join.left a))) =
    yonedaEquiv (x.value (Fin.last n) ≫ c.ι.app a)
  exact congrArg (fun f ↦ SSet.yonedaEquiv (x.value (Fin.last n) ≫ (coconeExtendToRightCone c).map f)) h

/-- Comparison of the relative nerve with the actual base pullback. -/
def relativeNerveRightConeBaseIso (c : Cocone F) :
    relativeNerve F ≅ pullback (relativeNerveRightConeProjection c)
      (simplicialRightConeDiagram.app (nerve C)) :=
  (isPullback_relativeNerveRightConeBase c).isoPullback

/-- Comparison of the cocone vertex with the actual apex fiber. -/
def relativeNerveRightConeApexIso (c : Cocone F) :
    c.pt ≅ pullback (relativeNerveRightConeProjection c) (simplicialRightConePoint.app (nerve C)) :=
  (isPullback_relativeNerveRightConeApex c).isoPullback

@[reassoc]
theorem relativeNerveRightConeBaseIso_hom_fst (c : Cocone F) :
    (relativeNerveRightConeBaseIso c).hom ≫ pullback.fst (relativeNerveRightConeProjection c)
        (simplicialRightConeDiagram.app (nerve C)) = relativeNerveRightConeInclusion c :=
  (isPullback_relativeNerveRightConeBase c).isoPullback_hom_fst

@[reassoc]
theorem relativeNerveRightConeApexIso_hom_fst (c : Cocone F) :
    (relativeNerveRightConeApexIso c).hom ≫ pullback.fst (relativeNerveRightConeProjection c)
        (simplicialRightConePoint.app (nerve C)) =
      relativeNerveFiberInclusion (coconeExtendToRightCone c) (OrdinaryRightCone.apex C) :=
  (isPullback_relativeNerveRightConeApex c).isoPullback_hom_fst

/-- The actual base inclusion is a geometric weak equivalence exactly when
the cocone map is, since terminal evaluation and the base comparison both
become invertible in the Kan homotopy category. -/
theorem simplicialGeometricWeakEquivalences_relativeNerveRightConeBase_iff (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialGeometricWeakEquivalences (pullback.fst (relativeNerveRightConeProjection c)
        (simplicialRightConeDiagram.app (nerve C))) ↔
      simplicialGeometricWeakEquivalences (relativeNerveCoconeMap c.ι) := by
  let e := (relativeNerveRightConeBaseIso c).hom
  let i := pullback.fst (relativeNerveRightConeProjection c) (simplicialRightConeDiagram.app (nerve C))
  let v : relativeNerve (coconeExtendToRightCone c) ⟶ c.pt :=
    RelativeNerve.terminalEvaluation (coconeExtendToRightCone c) (OrdinaryRightCone.apexIsTerminal C)
  let L := toKanHomotopyCategory.{u}
  have h : (e ≫ i) ≫ v = relativeNerveCoconeMap c.ι :=
    (congrArg (· ≫ v) (relativeNerveRightConeBaseIso_hom_fst c)).trans
      (relativeNerveRightConeInclusion_terminalEvaluation c)
  have : IsIso (L.map v) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_relativeNerve_terminalEvaluation _
        (coconeExtendToRightCone_kanComplex c hF hc) (OrdinaryRightCone.apexIsTerminal C))
  change simplicialGeometricWeakEquivalences i ↔ simplicialGeometricWeakEquivalences (relativeNerveCoconeMap c.ι)
  rw [← h, simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, L.map_comp, L.map_comp,
    isIso_comp_right_iff, isIso_comp_left_iff]

/-- For a strict Kan cocone, left anodyneness of the actual base inclusion
detects the geometric weak equivalence of the map to the cocone vertex. -/
theorem leftAnodyneExtensions_relativeNerveRightConeBase_iff (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection c)
        (simplicialRightConeDiagram.app (nerve C))) ↔
      simplicialGeometricWeakEquivalences (relativeNerveCoconeMap c.ι) :=
  (leftAnodyneExtensions_rightConeBaseInclusion_iff _
    (leftFibrations_relativeNerveRightConeProjection c hF hc)).trans
      (simplicialGeometricWeakEquivalences_relativeNerveRightConeBase_iff c hF hc)

/-- The cocone map factors through the cocone map for the ordinary colimit. -/
@[reassoc]
theorem relativeNerveCoconeMap_colimit_desc (c : Cocone F) :
    relativeNerveCoconeMap (colimit.cocone F).ι ≫ colimit.desc F c = relativeNerveCoconeMap c.ι := by
  ext d x
  rcases d with ⟨⟨n⟩⟩
  change (colimit.desc F c).app (op ⦋n⦌) ((relativeNerveCoconeMap (colimit.cocone F).ι).app
    (op ⦋n⦌) x) = (relativeNerveCoconeMap c.ι).app (op ⦋n⦌) x
  erw [relativeNerveCoconeMap_app, relativeNerveCoconeMap_app, ← yonedaEquiv_comp, Category.assoc,
    colimit.ι_desc]

/-- For a strict Kan cocone over an ordinary filtered category, the actual
base inclusion is left anodyne exactly when its vertex receives a geometric
weak equivalence from the ordinary colimit via the cocone comparison. -/
theorem leftAnodyneExtensions_relativeNerveRightConeBase_iff_colimit_desc [CategoryTheory.IsFiltered C]
    (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection c)
        (simplicialRightConeDiagram.app (nerve C))) ↔
      simplicialGeometricWeakEquivalences (colimit.desc F c) := by
  rw [leftAnodyneExtensions_relativeNerveRightConeBase_iff c hF hc, ← relativeNerveCoconeMap_colimit_desc,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map, Functor.map_comp]
  have : IsIso (toKanHomotopyCategory.map (relativeNerveCoconeMap (colimit.cocone F).ι)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit (colimit.isColimit F))
  exact isIso_comp_left_iff _ _

/-- The actual base inclusion for the canonical filtered colimit cocone of a
Kan-valued diagram is left anodyne. -/
theorem leftAnodyneExtensions_relativeNerveRightConeBase_colimit [CategoryTheory.IsFiltered C]
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    leftAnodyneExtensions (pullback.fst (relativeNerveRightConeProjection (colimit.cocone F))
      (simplicialRightConeDiagram.app (nerve C))) :=
  (leftAnodyneExtensions_relativeNerveRightConeBase_iff (colimit.cocone F) hF
    (kanComplex_colimit_of_filtered F hF)).2
      (simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit (colimit.isColimit F))

/-- The canonical filtered colimit cocone satisfies the Book's covariant
equivalence comparison over the actual right cone. -/
theorem covariantHEquivalences_relativeNerveRightConeBase_colimit [CategoryTheory.IsFiltered C]
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    covariantHEquivalences (simplicialRightCone (nerve C))
      ((Over.mapPullbackAdj (simplicialRightConeDiagram.app (nerve C))).counit.app
        (Over.mk (relativeNerveRightConeProjection (colimit.cocone F)))) :=
  covariantHEquivalences_of_isLeftAnodyne _ ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
    (leftAnodyneExtensions_relativeNerveRightConeBase_colimit F hF))

/-- The comparison from the actual base pullback to the actual apex fiber
uses terminal evaluation of the extended relative nerve. -/
def relativeNerveRightConeBaseToApex (c : Cocone F) :
    pullback (relativeNerveRightConeProjection c) (simplicialRightConeDiagram.app (nerve C)) ⟶
      pullback (relativeNerveRightConeProjection c) (simplicialRightConePoint.app (nerve C)) :=
  pullback.fst _ _ ≫ RelativeNerve.terminalEvaluation (coconeExtendToRightCone c)
    (OrdinaryRightCone.apexIsTerminal C) ≫ (relativeNerveRightConeApexIso c).hom

/-- Under the comparison isomorphisms, the map from the base pullback to the
apex fiber is the original cocone map. -/
@[reassoc]
theorem relativeNerveRightConeBaseIso_hom_baseToApex (c : Cocone F) :
    (relativeNerveRightConeBaseIso c).hom ≫ relativeNerveRightConeBaseToApex c =
      relativeNerveCoconeMap c.ι ≫ (relativeNerveRightConeApexIso c).hom := by
  rw [relativeNerveRightConeBaseToApex, relativeNerveRightConeBaseIso_hom_fst_assoc]
  exact relativeNerveRightConeInclusion_terminalEvaluation_assoc c (relativeNerveRightConeApexIso c).hom

/-- For the canonical filtered colimit, the map from the actual base
pullback to the actual apex fiber is a geometric weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_relativeNerveRightConeBaseToApex_colimit
    [CategoryTheory.IsFiltered C] (F : C ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences (relativeNerveRightConeBaseToApex (colimit.cocone F)) := by
  let c := colimit.cocone F
  let L := toKanHomotopyCategory.{u}
  let e := (relativeNerveRightConeBaseIso c).hom
  have : IsIso (L.map (relativeNerveCoconeMap c.ι)) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit (colimit.isColimit F))
  have : IsIso (L.map e ≫ L.map (relativeNerveRightConeBaseToApex c)) := by
    rw [← L.map_comp, relativeNerveRightConeBaseIso_hom_baseToApex, L.map_comp]
    infer_instance
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (IsIso.of_isIso_comp_left (L.map e) (L.map (relativeNerveRightConeBaseToApex c)))

end

end HigherToposTheory
