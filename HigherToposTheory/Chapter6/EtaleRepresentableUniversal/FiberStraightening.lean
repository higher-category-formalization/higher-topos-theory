module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport
public import HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter2.HFinalInvariance
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedStraighteningFormalProperties
import all HigherToposTheory.Chapter3.MarkedStraighteningProductPointCases
import all HigherToposTheory.Chapter3.UniversalRightFibrationAmbient
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoSimplexTransport

/-!
# Fiber straightening equivalence for the ambient universal projection

For any vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` classifying a small quasicategory `C`
(`b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)` and
`M := ambientMarkedValue b`), this module proves that straightening vertices and edges in the strict
fiber `F_x := pullback ambientUniversalProjection.{u}.hom x` yields a functor
`straightenedFiberFunctor x : F_x.HomotopyCategory ⥤ M.obj.HomotopyCategory` satisfying:

- `straightenedEdge_ambientUniversalFiberComparison`: on any edge `e` of `M.obj`,
  `straightenedEdge (e ≫ ambientUniversalFiberComparison x ≫ pullback.fst) = e` (up to `eqToHom`).
- `straightenedVertex_ambientUniversalFiberComparison`: on any vertex `v` of `M.obj`,
  `straightenedVertex (v ≫ ambientUniversalFiberComparison x ≫ pullback.fst) = v` (up to `eqToHom`).
- `mapHomotopyCategory_fiberComparison_comp_straightenedFiberFunctor`:
  `SSet.mapHomotopyCategory (ambientUniversalFiberComparison x) ⋙ straightenedFiberFunctor x = 𝟭 _`.
- `isEquivalence_straightenedFiberFunctor`: `straightenedFiberFunctor x` is an equivalence of
  categories, and hence preserves and reflects final objects (`isFinal_straightenedFiberObj_iff`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl' inr' tensorHomOf)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Helper: `SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from Δ[n] ≫ x)` maps every vertex `i`
to `coherentNerveVertexEquiv _ (SSet.yonedaEquiv x)`. -/
theorem yonedaEquiv_const_vertex_obj {n : ℕ}
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) (i : Fin (n + 1)) :
    (SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u + 1}) ≫ x)).obj ⟨⟨i⟩⟩ =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x) := by
  have h1 : stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u + 1}) =
      stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h1, yonedaEquiv_precomp_obj (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) x i]
  exact (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm

/-- Helper: for any edge `e : Δ[1] ⟶ ambientUniversalProjection.{u}.left`, `straightenedEdge e`
equals `straighteningJoinedEdge` composed with `ambientStraighteningTranspose`. -/
private theorem straightenedEdge_eq_joinedEdge
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    let σ₁ := e ≫ ambientUniversalProjection.{u}.hom
    let b₀ := (SSet.yonedaEquiv σ₁).obj ⟨⟨0⟩⟩
    let lbl := straighteningEdgeLabel σ₁ ambCounit.{u} (𝟙 (Δ[1] : SSet.{u + 1}))
    ∃ hLbl : lbl = b₀,
      straightenedEdge e =
        straighteningJoinedEdge σ₁ ambCounit.{u} (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          SimplicialPresheafDiagram.component
            (ambientStraighteningTranspose (Over.homMk e rfl)) lbl ≫
          eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hLbl) := by
  intro σ₁ b₀ lbl
  have hLbl : lbl = b₀ := by
    have h1 := straighteningLabel_ambient_eq (stdSimplex.δ (1 : Fin 2) ≫ e)
    have h2 : (stdSimplex.δ (1 : Fin 2) ≫ e) ≫ ambientUniversalProjection.{u}.hom =
        stdSimplex.δ (1 : Fin 2) ≫ σ₁ := Category.assoc _ _ _
    have h3 : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ σ₁)) = b₀ := by
      rw [coherentNerveVertexEquiv_eval]
      exact yonedaEquiv_precomp_obj (SimplexCategory.δ (1 : Fin 2)) σ₁ 0
    refine Eq.trans ?_ (h1.trans (by rw [h2]; exact h3))
    dsimp only [lbl, straighteningEdgeLabel]
    rw [straighteningLabel_eq, straighteningLabel_eq, Category.comp_id, h2]
    congr 2
  refine ⟨hLbl, ?_⟩
  have hS : (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1])).obj ⟨⟨0⟩⟩ =
      (coherentRelativeConeBase σ₁ ambCounit.{u}).obj lbl :=
    (joinedOrdinal_obj_castSucc σ₁ 0).trans
      (congrArg (coherentRelativeConeBase σ₁ ambCounit.{u}).obj hLbl.symm)
  have hEqEdge :
      thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
        homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
          hS (joinedOrdinal_obj_last σ₁) =
      straighteningJoinedEdge σ₁ ambCounit.{u} (𝟙 (Δ[1] : SSet.{u + 1})) := by
    dsimp only [straighteningJoinedEdge, coherentTriangleHomEdge]
    have h1 := RightMappingComparison.homMap_comp
      (rfl : straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) = _)
      (a := ⟨⟨0⟩⟩) (b := ⟨⟨2⟩⟩) (c := coherentTriangleVertex 0) (d := coherentTriangleVertex 2)
      rfl rfl (straighteningJoinedEdge_obj_source σ₁ ambCounit.{u} (𝟙 Δ[1]))
      (straighteningJoinedEdge_obj_target σ₁ ambCounit.{u} (𝟙 Δ[1]))
      hS (joinedOrdinal_obj_last σ₁)
    rw [Category.assoc]
    exact congrArg (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
        (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫ ·)
      (by simpa only [homMap, eqToHom_refl, Category.comp_id] using h1.symm)
  have hTrans : ∀ (b' : ambB.{u}) (hb' : b' = b₀)
      (hSb : (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1])).obj ⟨⟨0⟩⟩ =
        (coherentRelativeConeBase σ₁ ambCounit.{u}).obj b'),
      straightenedEdge e =
        (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
            hSb (joinedOrdinal_obj_last σ₁)) ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk e rfl)) b' ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hb') := by
    rintro _ rfl hSb
    simp only [straightenedEdge, eqToHom_refl, Category.comp_id, Category.assoc]
    rfl
  rw [hTrans lbl hLbl hS, hEqEdge]

/-- General adjunction identity: transposing along `Adjunction.rightAdjointUniq`'s inverse
for a left-isomorphic adjunction recovers the transpose under the second adjunction. -/
private theorem homEquiv_symm_comp_rightAdjointUniq_inv
    {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : L₁ ≅ L₂) {A : C} {B : D} (q : A ⟶ R₂.obj B) :
    e.inv.app A ≫ (adj₁.homEquiv A B).symm
        (q ≫ (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).inv.app B) =
      (adj₂.homEquiv A B).symm q := by
  have hL : e.inv.app A ≫ (adj₁.homEquiv A B).symm
        (q ≫ (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).inv.app B) =
      ((adj₁.ofNatIsoLeft e).homEquiv A B).symm
        (q ≫ (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).inv.app B) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    change e.inv.app A ≫ L₁.map _ ≫ adj₁.counit.app B =
      L₂.map _ ≫ e.inv.app _ ≫ adj₁.counit.app B
    rw [← Category.assoc, ← e.inv.naturality, Category.assoc]
  rw [hL]
  apply ((adj₁.ofNatIsoLeft e).homEquiv A B).injective
  rw [Equiv.apply_symm_apply]
  have hInv : (Adjunction.rightAdjointUniq (adj₁.ofNatIsoLeft e) adj₂).inv.app B =
      (adj₁.ofNatIsoLeft e).homEquiv (R₂.obj B) B (adj₂.counit.app B) := by
    simp [Adjunction.rightAdjointUniq, Adjunction.homEquiv_unit]
  rw [hInv, ← (adj₁.ofNatIsoLeft e).homEquiv_naturality_left, ← adj₂.homEquiv_counit]

private theorem ofNatIsoLeft_homEquiv
    {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D} {R : D ⥤ C}
    (adj : L₁ ⊣ R) (e : L₁ ≅ L₂) {X : C} {Y : D} (f : L₂.obj X ⟶ Y) :
    (adj.ofNatIsoLeft e).homEquiv X Y f = adj.homEquiv X Y (e.hom.app X ≫ f) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp [Adjunction.ofNatIsoLeft]

/-- Pointwise evaluation of `markedPointUnitComparison M` transposed under
`coherentMarkedStraighteningAdjunction straighteningPointIdentity`. -/
private theorem markedPointUnitComparison_transpose (M : MarkedSSet.{u}) :
    ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv
        (MarkedSSet.overPointFunctor.obj M) (markedPointConstantDiagram M)).symm
      (Over.homMk (markedPointUnitComparison M) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)) =
    pointEvaluationAssemble (markedPointStraighteningComparison M) := by
  apply ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv
    (MarkedSSet.overPointFunctor.obj M) (markedPointConstantDiagram M)).injective
  rw [Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change markedPointUnitComparison M = _
  unfold markedPointUnitComparison
  rw [markedPointStraighteningComparisonNat_app]
  simp only [eqToHom_refl, Category.id_comp]
  let adj₀ := markedOverPointAdjunction.{u}.comp
    ((coherentMarkedStraighteningAdjunction straighteningPointIdentity).comp
      pointEvaluationAdjunction)
  change ((adj₀.ofNatIsoLeft pointStraighteningIso).homEquiv M M)
      (markedPointStraighteningComparison M) = _
  refine (ofNatIsoLeft_homEquiv adj₀ pointStraighteningIso _).trans ?_
  have hId : pointStraighteningIso.hom.app M ≫ markedPointStraighteningComparison M =
      markedPointStraighteningComparison M := Category.id_comp _
  rw [hId]
  simp only [adj₀, Adjunction.comp_homEquiv]
  rfl

/-- Helper: component of `(SimplicialPresheafDiagram.restrict i).map (α ≫ β)` at `x`. -/
private theorem restrict_map_comp_component {B₀ B : SmallSimplicialCategory.{u}} (i : B₀ ⟶ B)
    {G₁ G₂ G₃ : SimplicialPresheafDiagram B} (α : G₁ ⟶ G₂) (β : G₂ ⟶ G₃) (x : B₀) :
    SimplicialPresheafDiagram.component ((SimplicialPresheafDiagram.restrict i).map (α ≫ β)) x =
      SimplicialPresheafDiagram.component α (i.obj x) ≫
        SimplicialPresheafDiagram.component β (i.obj x) := by
  rw [Functor.map_comp, SimplicialPresheafDiagram.component_comp]
  rfl

/-- Helper: `eqToIso (congrArg coherentStraighteningFunctor hf)` acts trivially on `straighteningJoinedEdge`. -/
private theorem joinedEdge_comp_eqToIso_inv {T X : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (r : X ⟶ T) {f₁ f₂ : coherentRealization.obj T ⟶ B} (hf : f₁ = f₂)
    (e : (Δ[1] : SSet.{u}) ⟶ X) (d : B) (hd₂ : straighteningEdgeLabel r f₂ e = d) :
    straighteningJoinedEdge r f₂ e ≫
      eqToHom (congrArg (coherentStraighteningPresheaf r f₂).value hd₂) ≫
      SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor hf)).inv.app (Over.mk r)) d =
    straighteningJoinedEdge r f₁ e ≫
      eqToHom (congrArg (coherentStraighteningPresheaf r f₁).value (by subst hf; exact hd₂)) := by
  subst hf
  have hId : SimplicialPresheafDiagram.component
      ((eqToIso (congrArg coherentStraighteningFunctor (rfl : f₁ = f₁))).inv.app (Over.mk r)) d =
      𝟙 ((coherentStraighteningPresheaf r f₁).value d) :=
    SimplicialPresheafDiagram.component_id _ d
  rw [hId, Category.comp_id]

/-- The composite left-adjoint natural isomorphism for pulling back marked straightening along `x`. -/
private abbrev fiberComparisonLeftIso
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (ψ : coherentRealization.obj S ⟶ B)
    (x : (Δ[0] : SSet.{u}) ⟶ S) :
    Over.map (MarkedSSet.sharp.map x) ⋙ coherentMarkedStraighteningFunctor ψ ≅
      coherentMarkedStraighteningFunctor straighteningPointIdentity ⋙
        MarkedSimplicialPresheafDiagram.extend (coherentRealization.map x ≫ ψ) :=
  coherentMarkedStraighteningSourceChange x ψ ≪≫
    eqToIso (congrArg coherentMarkedStraighteningFunctor
      (Category.id_comp (coherentRealization.map x ≫ ψ)).symm) ≪≫
    coherentMarkedStraighteningTargetChange straighteningPointIdentity (coherentRealization.map x ≫ ψ)

/-- Generic transport of `straighteningJoinedEdge` along the inverse of the composite source/target
base-change isomorphism used in `coherentMarkedUnstraighteningPullbackIso`. -/
private theorem joinedEdge_comp_pullbackIso_left_inv_gen
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (M : MarkedSSet.{u})
    (x : (Δ[0] : SSet.{u}) ⟶ S) (ψ : coherentRealization.obj S ⟶ B)
    (e : (Δ[1] : SSet.{u}) ⟶ M.obj) :
    let label := coherentRealization.map x ≫ ψ
    let P : MarkedSSetOver (straighteningBasePoint : SSet.{u}) :=
      MarkedSSet.overPointFunctor.obj M
    straighteningJoinedEdge (straighteningToPoint M.obj) straighteningPointIdentity e ≫
      SimplicialPresheafDiagram.component
        ((SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
          ((fiberComparisonLeftIso ψ x).inv.app P).hom)
        (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e) =
    straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
        (by
          rw [← sourceChangeLabel x ψ (straighteningToPoint M.obj) e]
          have hEq := congrArg (fun f ↦ straighteningEdgeLabel (straighteningToPoint M.obj) f e)
            (Category.id_comp label).symm
          exact hEq.trans (targetChangeLabel straighteningPointIdentity label
            (straighteningToPoint M.obj) e))) := by
  intro label P
  have hELinv : (SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
      ((fiberComparisonLeftIso ψ x).inv.app P).hom =
      targetUnit straighteningPointIdentity label (Over.mk (straighteningToPoint M.obj)) ≫
        (SimplicialPresheafDiagram.restrict label).map
          ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label).symm)).inv.app _ ≫
            (coherentStraighteningSourceChange x ψ).inv.app (Over.mk (straighteningToPoint M.obj))) := by
    have hHom : ((fiberComparisonLeftIso ψ x).inv.app P).hom =
        ((coherentStraighteningTargetChange straighteningPointIdentity label).inv.app
          (Over.mk (straighteningToPoint M.obj))) ≫
        ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label).symm)).inv.app
          (Over.mk (straighteningToPoint M.obj)) ≫
          (coherentStraighteningSourceChange x ψ).inv.app (Over.mk (straighteningToPoint M.obj))) := by
      simp only [fiberComparisonLeftIso, Iso.trans_inv, NatTrans.comp_app]
      exact Category.assoc _ _ _
    rw [hHom, (SimplicialPresheafDiagram.extendAdjunction label).homEquiv_naturality_right]
    congr 1
    exact ((SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _).apply_symm_apply _
  rw [hELinv, SimplicialPresheafDiagram.component_comp, ← Category.assoc,
    targetUnit_joinedEdge straighteningPointIdentity label (straighteningToPoint M.obj) e,
    Category.assoc]
  rw [restrict_map_comp_component, ← Category.assoc, ← Category.assoc,
    Category.assoc (straighteningJoinedEdge _ _ _)]
  rw [joinedEdge_comp_eqToIso_inv (straighteningToPoint M.obj) (Category.id_comp label).symm e
    (label.obj (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e))
    (targetChangeLabel straighteningPointIdentity label (straighteningToPoint M.obj) e)]
  rw [Category.assoc]
  have hSrcInv := inverseComponent_of_image
    ((coherentStraighteningSourceChange x ψ).app (Over.mk (straighteningToPoint M.obj)))
    (sourceChangeLabel x ψ (straighteningToPoint M.obj) e)
    (sourceChangeJoinedEdge x ψ (straighteningToPoint M.obj) e)
  have hNatComp : ∀ {G₁ G₂ : SimplicialPresheafDiagram B} (α : G₁ ⟶ G₂)
      {d₁ d₂ : B} (hd : d₁ = d₂),
      eqToHom (congrArg G₁.presheaf.value hd) ≫ SimplicialPresheafDiagram.component α d₂ =
      SimplicialPresheafDiagram.component α d₁ ≫ eqToHom (congrArg G₂.presheaf.value hd) := by
    intro G₁ G₂ α d₁ d₂ hd; subst hd; simp
  have hLblEq : straighteningEdgeLabel (straighteningToPoint M.obj) label e =
      label.obj (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e) :=
    (congrArg (fun f ↦ straighteningEdgeLabel (straighteningToPoint M.obj) f e)
      (Category.id_comp label).symm).trans
      (targetChangeLabel straighteningPointIdentity label (straighteningToPoint M.obj) e)
  rw [hNatComp _ hLblEq, ← Category.assoc]
  exact (congrArg (· ≫ _) hSrcInv).trans (by rw [Category.assoc, eqToHom_trans])

/-- The canonical marked map from `M` (over `x`) into the marked unstraightening of `E`,
matching `ambientUniversalFiberComparison x ≫ pullback.fst` after forgetting markings. -/
private def fiberComparisonMarkedMap
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (ψ : coherentRealization.obj S ⟶ B)
    (E : MarkedSimplicialPresheafDiagram B)
    (x : (Δ[0] : SSet.{u}) ⟶ S)
    (b : B) (hb : (coherentRealization.map x ≫ ψ).obj straighteningPointObject = b) :
    (Over.map (MarkedSSet.sharp.map x)).obj (MarkedSSet.overPointFunctor.obj (E.value b)) ⟶
      (coherentMarkedUnstraighteningFunctor ψ).obj E :=
  let label := coherentRealization.map x ≫ ψ
  let F := (MarkedSimplicialPresheafDiagram.restrict label).obj E
  let M := E.value b
  have hVal : F.value straighteningPointObject = M := congrArg E.value hb
  let eR := coherentMarkedUnstraighteningPullbackIso x label straighteningPointIdentity ψ
    (Category.id_comp label).symm
  let A : MarkedSSetOver (straighteningBasePoint : SSet.{u}) :=
    MarkedSSet.overPointFunctor.obj M
  let q₀ : A ⟶ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
      (markedPointConstantDiagram M) :=
    Over.homMk (markedPointUnitComparison M) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let q₁ : A ⟶ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F :=
    q₀ ≫ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
      (markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv)
  let q₂ : A ⟶ (Over.pullback (MarkedSSet.sharp.map x)).obj
      ((coherentMarkedUnstraighteningFunctor ψ).obj E) :=
    q₁ ≫ (eR.inv.app E)
  ((Over.mapPullbackAdj (MarkedSSet.sharp.map x)).homEquiv A _).symm q₂

/-- Step A of the generic fiber-comparison straightening identity: the adjunction transpose of
`fiberComparisonMarkedMap` along `coherentMarkedUnstraighteningPullbackIso` matches
`pointEvaluationAssemble`. -/
private theorem fiberComparison_adj_step
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (ψ : coherentRealization.obj S ⟶ B)
    (E : MarkedSimplicialPresheafDiagram B)
    (x : (Δ[0] : SSet.{u}) ⟶ S)
    (b : B) (hb : (coherentRealization.map x ≫ ψ).obj straighteningPointObject = b) :
    let label := coherentRealization.map x ≫ ψ
    let F := (MarkedSimplicialPresheafDiagram.restrict label).obj E
    let M := E.value b
    have hVal : F.value straighteningPointObject = M := congrArg E.value hb
    let A : MarkedSSetOver (straighteningBasePoint : SSet.{u}) :=
      MarkedSSet.overPointFunctor.obj M
    (MarkedSimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
        ((fiberComparisonLeftIso ψ x).inv.app A ≫
          ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ E).symm
            (fiberComparisonMarkedMap ψ E x b hb)) =
      pointEvaluationAssemble (markedPointStraighteningComparison M) ≫
        markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv := by
  intro label F M hVal A
  let q₀ : A ⟶ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
      (markedPointConstantDiagram M) :=
    Over.homMk (markedPointUnitComparison M) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
  let q₁ : A ⟶ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F :=
    q₀ ≫ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
      (markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv)
  let adj₁ := (Over.mapPullbackAdj (MarkedSSet.sharp.map x)).comp
    (coherentMarkedStraighteningAdjunction ψ)
  let adj₂ := (coherentMarkedStraighteningAdjunction straighteningPointIdentity).comp
    (MarkedSimplicialPresheafDiagram.extendAdjunction label)
  have hAdjUniq : (fiberComparisonLeftIso ψ x).inv.app A ≫
      ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ E).symm
        (fiberComparisonMarkedMap ψ E x b hb) =
      (adj₂.homEquiv A E).symm q₁ := by
    have hComp1 : ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ E).symm
        (fiberComparisonMarkedMap ψ E x b hb) =
        (adj₁.homEquiv A E).symm
          (q₁ ≫ (coherentMarkedUnstraighteningPullbackIso x label straighteningPointIdentity ψ
            (Category.id_comp label).symm).inv.app E) := by
      simp only [fiberComparisonMarkedMap, adj₁, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
      rfl
    rw [hComp1]
    exact homEquiv_symm_comp_rightAdjointUniq_inv adj₁ adj₂ (fiberComparisonLeftIso ψ x) q₁
  rw [hAdjUniq]
  have hComp : (adj₂.homEquiv A E).symm q₁ =
      ((MarkedSimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _).symm
        (((coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv A F).symm q₁) := by
    simp only [adj₂, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    rfl
  rw [hComp, Equiv.apply_symm_apply]
  have hNatR := (coherentMarkedStraighteningAdjunction straighteningPointIdentity).homEquiv_naturality_right_symm
    (X := A) (Y := markedPointConstantDiagram M) (Y' := F)
    q₀ (markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv)
  exact hNatR.trans (congrArg (· ≫ _) (markedPointUnitComparison_transpose M))

/-- Generic fiber-comparison straightening identity for an arbitrary marked diagram `E` on a
simplicial category `B` over `S` with label `ψ : C[S] ⟶ B`. -/
private theorem fiberComparison_joinedEdge_gen
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (ψ : coherentRealization.obj S ⟶ B)
    (E : MarkedSimplicialPresheafDiagram B)
    (x : (Δ[0] : SSet.{u}) ⟶ S)
    (b : B) (hb : (coherentRealization.map x ≫ ψ).obj straighteningPointObject = b)
    (e : (Δ[1] : SSet.{u}) ⟶ (E.value b).obj) :
    straighteningJoinedEdge (straighteningToPoint (E.value b).obj ≫ x) ψ e ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint (E.value b).obj ≫ x) ψ).value
        (by
          rw [← sourceChangeLabel x ψ (straighteningToPoint (E.value b).obj) e]
          have hEq := congrArg (fun f ↦ straighteningEdgeLabel (straighteningToPoint (E.value b).obj) f e)
            (Category.id_comp (coherentRealization.map x ≫ ψ)).symm
          exact hEq.trans ((targetChangeLabel straighteningPointIdentity (coherentRealization.map x ≫ ψ)
            (straighteningToPoint (E.value b).obj) e).trans
            (by rw [pointObject_unique (straighteningEdgeLabel _ _ e)]; exact hb)))) ≫
      SimplicialPresheafDiagram.component
        (((coherentStraighteningAdjunction ψ).homEquiv
          (Over.mk (straighteningToPoint (E.value b).obj ≫ x)) E.diagram).symm
          ((MarkedSSet.forgetOver S).map (fiberComparisonMarkedMap ψ E x b hb))) b = e := by
  let label := coherentRealization.map x ≫ ψ
  let F := (MarkedSimplicialPresheafDiagram.restrict label).obj E
  let M := E.value b
  have hVal : F.value straighteningPointObject = M := congrArg E.value hb
  let A : MarkedSSetOver (straighteningBasePoint : SSet.{u}) :=
    MarkedSSet.overPointFunctor.obj M
  let mFibM := fiberComparisonMarkedMap ψ E x b hb
  let tr := (((coherentMarkedStraighteningAdjunction ψ).homEquiv
    ((Over.map (MarkedSSet.sharp.map x)).obj A) E).symm mFibM).hom
  have hTrEq : tr = ((coherentStraighteningAdjunction ψ).homEquiv
      (Over.mk (straighteningToPoint M.obj ≫ x)) E.diagram).symm
      ((MarkedSSet.forgetOver S).map mFibM) :=
    coherentMarkedStraighteningAdjunction_homEquiv_symm_hom ψ _ _ mFibM
  have hAdj := fiberComparison_adj_step ψ E x b hb
  have hLblM : straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e =
      straighteningPointObject := pointObject_unique _
  have hExtNat :
      ((MarkedSimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
        ((fiberComparisonLeftIso ψ x).inv.app A ≫
          ((coherentMarkedStraighteningAdjunction ψ).homEquiv _ E).symm mFibM)).hom =
      ((SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
        ((fiberComparisonLeftIso ψ x).inv.app A).hom) ≫
        (SimplicialPresheafDiagram.restrict label).map tr := by
    change ((SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
        (((fiberComparisonLeftIso ψ x).inv.app A).hom ≫ tr)) = _
    exact (SimplicialPresheafDiagram.extendAdjunction label).homEquiv_naturality_right _ _
  have hJoinComp : straighteningJoinedEdge (straighteningToPoint M.obj) straighteningPointIdentity e ≫
      SimplicialPresheafDiagram.component
        ((pointEvaluationAssemble (markedPointStraighteningComparison M) ≫
          markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv).hom)
        (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e) =
      straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
          (by
            rw [← sourceChangeLabel x ψ (straighteningToPoint M.obj) e]
            have hEq := congrArg (fun f ↦ straighteningEdgeLabel (straighteningToPoint M.obj) f e)
              (Category.id_comp label).symm
            exact hEq.trans (targetChangeLabel straighteningPointIdentity label
              (straighteningToPoint M.obj) e))) ≫
        SimplicialPresheafDiagram.component tr
          (label.obj (straighteningEdgeLabel (straighteningToPoint M.obj)
            straighteningPointIdentity e)) := by
    have hCompAdj : ((pointEvaluationAssemble (markedPointStraighteningComparison M) ≫
        markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv).hom) =
        ((SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
          ((fiberComparisonLeftIso ψ x).inv.app A).hom) ≫
        (SimplicialPresheafDiagram.restrict label).map tr :=
      (congrArg MarkedSimplicialPresheafDiagram.Hom.hom hAdj.symm).trans hExtNat
    rw [hCompAdj, SimplicialPresheafDiagram.component_comp, ← Category.assoc]
    have hPull := joinedEdge_comp_pullbackIso_left_inv_gen M x ψ e
    change (straighteningJoinedEdge (straighteningToPoint M.obj) straighteningPointIdentity e ≫
      SimplicialPresheafDiagram.component
        ((SimplicialPresheafDiagram.extendAdjunction label).homEquiv _ _
          ((fiberComparisonLeftIso ψ x).inv.app A).hom) _) ≫ _ = _
    rw [hPull, Category.assoc]
    rfl
  have hRHSval : straighteningJoinedEdge (straighteningToPoint M.obj) straighteningPointIdentity e ≫
      SimplicialPresheafDiagram.component
        ((pointEvaluationAssemble (markedPointStraighteningComparison M) ≫
          markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv).hom)
        (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e) ≫
      eqToHom (congrArg (fun b' ↦ (E.value b').obj) (by rw [hLblM]; exact hb)) = e := by
    have hCompVal : ∀ (p₀ : coherentRealization.obj (straighteningBasePoint : SSet.{u}))
        (hp₀ : p₀ = straighteningPointObject),
        SimplicialPresheafDiagram.component
          ((pointEvaluationAssemble (markedPointStraighteningComparison M) ≫
            markedPointConstantDiagramMap (eqToIso hVal).inv ≫ (pointDiagramIsoConst F).inv).hom) p₀ ≫
          eqToHom (congrArg (fun b' ↦ (E.value b').obj) (by rw [hp₀]; exact hb)) =
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj)
          straighteningPointIdentity).value hp₀) ≫
        (markedPointStraighteningComparison M).hom := by
      intro p₀ hp₀
      subst hp₀
      rw [eqToHom_refl, Category.id_comp]
      change (SimplicialPresheafDiagram.component
          (pointEvaluationAssemble (markedPointStraighteningComparison M)).hom straighteningPointObject ≫
        SimplicialPresheafDiagram.component
          ((markedPointConstantDiagramMap (eqToIso hVal).inv).hom) straighteningPointObject ≫
        SimplicialPresheafDiagram.component ((pointDiagramIsoConst F).inv).hom straighteningPointObject) ≫
        eqToHom _ = _
      rw [pointEvaluationAssemble_component, pointConstantMap_component]
      have hP₀ : (pointEvaluationMap (markedPointStraighteningComparison M) straighteningPointObject).hom =
          (markedPointStraighteningComparison M).hom := by
        simp [pointEvaluationMap]
      have hInvC : SimplicialPresheafDiagram.component ((pointDiagramIsoConst F).inv).hom
          straighteningPointObject = 𝟙 (F.value straighteningPointObject).obj := by
        have hHomC : SimplicialPresheafDiagram.component ((pointDiagramIsoConst F).hom).hom
            straighteningPointObject = 𝟙 (F.value straighteningPointObject).obj := by
          change SimplicialPresheafDiagram.component
            (pointEvaluationAssemble (𝟙 (F.value straighteningPointObject))).hom
            straighteningPointObject = 𝟙 _
          rw [pointEvaluationAssemble_component]
          simp [pointEvaluationMap]
          rfl
        have hInvHom := congrArg
          (fun α ↦ SimplicialPresheafDiagram.component α.hom straighteningPointObject)
          (pointDiagramIsoConst F).inv_hom_id
        have hComp' : SimplicialPresheafDiagram.component ((pointDiagramIsoConst F).inv).hom
            straighteningPointObject ≫
            SimplicialPresheafDiagram.component ((pointDiagramIsoConst F).hom).hom
              straighteningPointObject =
            𝟙 ((markedPointConstantDiagram (F.value straighteningPointObject)).diagram.presheaf.value
              straighteningPointObject) := by
          simpa only [MarkedSimplicialPresheafDiagram.comp_hom,
            SimplicialPresheafDiagram.component_comp,
            MarkedSimplicialPresheafDiagram.id_hom,
            SimplicialPresheafDiagram.component_id] using hInvHom
        exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hHomC.symm).trans hComp')
      rw [hP₀, hInvC]
      change ((markedPointStraighteningComparison M).hom ≫
        (((eqToIso hVal).inv).hom ≫ 𝟙 (F.value straighteningPointObject).obj)) ≫
        eqToHom (congrArg (fun b' ↦ (E.value b').obj) hb) =
        (markedPointStraighteningComparison M).hom
      rw [Category.comp_id, Category.assoc]
      have hCancel : ((eqToIso hVal).inv).hom ≫
          eqToHom (congrArg (fun b' ↦ (E.value b').obj) hb) = 𝟙 M.obj := by
        have hEqM : ∀ {Y₁ Y₂ : MarkedSSet.{u}} (h : Y₁ = Y₂),
            ((eqToIso h).inv).hom ≫ eqToHom (congrArg MarkedSSet.obj h) = 𝟙 Y₂.obj := by
          rintro _ _ rfl; simp
        exact hEqM hVal
      rw [hCancel, Category.comp_id]
    rw [hCompVal _ hLblM, ← Category.assoc]
    exact liftJoinedEdge_comparison M e
  have hAlign : ∀ (d : B) (hd : d = b)
      (hEd : straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e = d),
      straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
          (hEd.trans hd)) ≫
        SimplicialPresheafDiagram.component tr b =
      (straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value hEd) ≫
        SimplicialPresheafDiagram.component tr d) ≫
        eqToHom (congrArg (fun b' ↦ (E.value b').obj) hd) := by
    rintro _ rfl hEd
    simp only [eqToHom_refl, Category.comp_id]
  rw [← hTrEq]
  have hEd0 : straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e =
      label.obj (straighteningEdgeLabel (straighteningToPoint M.obj) straighteningPointIdentity e) := by
    rw [← sourceChangeLabel x ψ (straighteningToPoint M.obj) e]
    have hEq := congrArg (fun f ↦ straighteningEdgeLabel (straighteningToPoint M.obj) f e)
      (Category.id_comp label).symm
    exact hEq.trans (targetChangeLabel straighteningPointIdentity label (straighteningToPoint M.obj) e)
  refine (hAlign (label.obj (straighteningEdgeLabel (straighteningToPoint M.obj)
    straighteningPointIdentity e)) (by rw [hLblM]; exact hb) hEd0).trans ?_
  rw [← hJoinComp, Category.assoc]
  exact hRHSval

/-- **Core fiber-comparison straightening identity for edges.**
For any vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` classifying `b` (`M := ambientMarkedValue b`),
every edge `e : Δ[1] ⟶ M.obj` sent into `ambientUniversalProjection.{u}.left` via
`ambientUniversalFiberComparison x ≫ pullback.fst` straightens back to `e` on the nose. -/
theorem straightenedEdge_ambientUniversalFiberComparison
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (e : (Δ[1] : SSet.{u + 1}) ⟶
      (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv x))).obj) :
    let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
    let e_tot : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left :=
      e ≫ ambientUniversalFiberComparison x ≫ pullback.fst ambientUniversalProjection.{u}.hom x
    straightenedEdge e_tot ≫
      eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
        (show (SSet.yonedaEquiv (e_tot ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b from by
          have hσ : e_tot ≫ ambientUniversalProjection.{u}.hom =
              stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ x := by
            dsimp only [e_tot]
            rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
            congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hσ]
          exact yonedaEquiv_const_vertex_obj x 0)) = e := by
  intro b e_tot
  let M : MarkedSSet.{u + 1} := ambientMarkedValue b
  let ψ := ambCounit.{u}
  let label := coherentRealization.map x ≫ ψ
  let F := (MarkedSimplicialPresheafDiagram.restrict label).obj ambientMarkedEvaluation.{u}
  have hVal : F.value straighteningPointObject = M := congrArg ambientMarkedValue (label_point_obj x)
  let hP : (ambientUniversalFiberComparison x ≫ pullback.fst ambientUniversalProjection.{u}.hom x) ≫
      ambientUniversalProjection.{u}.hom = straighteningToPoint M.obj ≫ x := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨hLbl1, hSE⟩ := straightenedEdge_eq_joinedEdge e_tot
  have hσe : e ≫ (straighteningToPoint M.obj ≫ x) = e_tot ≫ ambientUniversalProjection.{u}.hom := by
    rw [← hP, ← Category.assoc]
  let mOver : Over.mk (e_tot ≫ ambientUniversalProjection.{u}.hom) ⟶
      Over.mk (straighteningToPoint M.obj ≫ x) := Over.homMk e hσe
  let mFib : Over.mk (straighteningToPoint M.obj ≫ x) ⟶ ambientUniversalProjection.{u} :=
    Over.homMk (ambientUniversalFiberComparison x ≫ pullback.fst ambientUniversalProjection.{u}.hom x) hP
  have hTrNat : (coherentStraighteningFunctor ψ).map mOver ≫ ambientStraighteningTranspose mFib =
      ambientStraighteningTranspose (Over.homMk e_tot rfl) := by
    unfold ambientStraighteningTranspose
    rw [← (coherentStraighteningAdjunction ψ).homEquiv_naturality_left_symm mOver mFib]
    congr 1
  have h1 : straighteningJoinedEdge (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) ≫
      SimplicialPresheafDiagram.component (ambientStraighteningTranspose (Over.homMk e_tot rfl))
        (straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1])) =
      straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
          (show straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e =
              straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) from by
            dsimp only [straighteningEdgeLabel]
            rw [straighteningLabel_eq, straighteningLabel_eq, ← hσe]
            congr 2)) ≫
        SimplicialPresheafDiagram.component (ambientStraighteningTranspose mFib)
          (straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1])) := by
    rw [← hTrNat, SimplicialPresheafDiagram.component_comp, ← Category.assoc]
    have hNat := straighteningJoinedEdge_naturality ψ mOver (𝟙 (Δ[1] : SSet.{u + 1}))
    have hmL : e = (𝟙 (Δ[1] : SSet.{u + 1})) ≫ mOver.left := (Category.id_comp e).symm
    have hNatAux : ∀ (e' : (Δ[1] : SSet.{u + 1}) ⟶ M.obj) (he' : e' = 𝟙 Δ[1] ≫ mOver.left)
        (hLbl : straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e' =
          straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1])),
        straighteningJoinedEdge (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) ≫
          SimplicialPresheafDiagram.component ((coherentStraighteningFunctor ψ).map mOver)
            (straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1])) =
        straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e' ≫
          eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
            hLbl) := by
      rintro _ rfl _; exact hNat
    have hLbl0 : straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e =
        straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) := by
      dsimp only [straighteningEdgeLabel]
      rw [straighteningLabel_eq, straighteningLabel_eq, ← hσe]
      congr 2
    exact (congrArg (· ≫ _) (hNatAux e hmL hLbl0)).trans (Category.assoc _ _ _)
  have hmFib_forget : (MarkedSSet.forgetOver ambientOppositeCatInfinity.{u}).map
      (fiberComparisonMarkedMap ψ ambientMarkedEvaluation.{u} x b (label_point_obj x)) = mFib := by
    apply Over.OverMorphism.ext
    dsimp only [fiberComparisonMarkedMap]
    have hPb : (MarkedSSet.forget.map (pullback.fst
          ambientMarkedUniversalProjection.{u}.hom (MarkedSSet.sharp.map x))) =
        (forgetMarkedPullbackIso x ambientMarkedUniversalProjection.{u}).hom.left ≫
          pullback.fst ambientUniversalProjection.{u}.hom x := by
      dsimp only [forgetMarkedPullbackIso]
      exact (IsPullback.isoPullback_hom_fst _).symm
    refine (Functor.map_comp MarkedSSet.forget _ _).trans ?_
    refine (congrArg (_ ≫ ·) hPb).trans ?_
    rw [← Category.assoc]
    congr 1
    dsimp only [ambientUniversalFiberComparison, ambientUniversalFiberIso,
      ambientMarkedUniversalFiberIso]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Over.forget_map,
      Category.assoc, Functor.map_comp]
    rfl
  have hGen : straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
      eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
        (by
          rw [← sourceChangeLabel x ψ (straighteningToPoint M.obj) e]
          have hEq := congrArg (fun f ↦ straighteningEdgeLabel (straighteningToPoint M.obj) f e)
            (Category.id_comp (coherentRealization.map x ≫ ψ)).symm
          exact hEq.trans ((targetChangeLabel straighteningPointIdentity (coherentRealization.map x ≫ ψ)
            (straighteningToPoint M.obj) e).trans
            (by rw [pointObject_unique (straighteningEdgeLabel _ _ e)]; exact label_point_obj x)))) ≫
      SimplicialPresheafDiagram.component (ambientStraighteningTranspose mFib) b = e := by
    unfold ambientStraighteningTranspose
    rw [← hmFib_forget]
    exact fiberComparison_joinedEdge_gen ψ ambientMarkedEvaluation.{u} x b (label_point_obj x) e
  have hAlign : ∀ (d : ambientOppositeQuasicategories.{u}) (hd : d = b)
      (hEd : straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e = d),
      straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value hEd) ≫
        SimplicialPresheafDiagram.component (ambientStraighteningTranspose mFib) d ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hd) =
      straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
          (hEd.trans hd)) ≫
        SimplicialPresheafDiagram.component (ambientStraighteningTranspose mFib) b := by
    rintro _ rfl hEd
    simp only [eqToHom_refl, Category.comp_id]
  have hFinal : (SSet.yonedaEquiv (e_tot ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b := by
    have hσ : e_tot ≫ ambientUniversalProjection.{u}.hom =
        stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ x := by
      dsimp only [e_tot]
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      congr 1; exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hσ]
    exact yonedaEquiv_const_vertex_obj x 0
  have hStep1 : straightenedEdge e_tot ≫
      eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hFinal) =
      (straighteningJoinedEdge (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) ≫
        SimplicialPresheafDiagram.component (ambientStraighteningTranspose (Over.homMk e_tot rfl))
          (straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]))) ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (hLbl1.trans hFinal)) := by
    refine (congrArg (· ≫ _) hSE).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_trans _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm
  have hLblEq : straighteningEdgeLabel (straighteningToPoint M.obj ≫ x) ψ e =
      straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) := by
    dsimp only [straighteningEdgeLabel]
    rw [straighteningLabel_eq, straighteningLabel_eq, ← hσe]
    congr 2
  have hStep2 : (straighteningJoinedEdge (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]) ≫
        SimplicialPresheafDiagram.component (ambientStraighteningTranspose (Over.homMk e_tot rfl))
          (straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1]))) ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (hLbl1.trans hFinal)) =
      straighteningJoinedEdge (straighteningToPoint M.obj ≫ x) ψ e ≫
        eqToHom (congrArg (coherentStraighteningPresheaf (straighteningToPoint M.obj ≫ x) ψ).value
          hLblEq) ≫
        SimplicialPresheafDiagram.component (ambientStraighteningTranspose mFib)
          (straighteningEdgeLabel (e_tot ≫ ambientUniversalProjection.{u}.hom) ψ (𝟙 Δ[1])) ≫
        eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) (hLbl1.trans hFinal)) := by
    refine (congrArg (· ≫ _) h1).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  exact hStep1.trans (hStep2.trans ((hAlign _ (hLbl1.trans hFinal) hLblEq).trans hGen))

/-- Straightening a degenerate edge `stdSimplex.isTerminalObj₀.from Δ[1] ≫ v` produces the
degenerate edge on `straightenedVertex v`. -/
theorem straightenedEdge_const_vertex
    (v : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left) :
    let e := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ v
    straightenedEdge e ≫
      eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj)
        (show (SSet.yonedaEquiv (e ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ =
            (SSet.yonedaEquiv (v ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ from by
          have hu : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
              stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          dsimp only [e]
          rw [Category.assoc, hu]
          exact yonedaEquiv_precomp_obj (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) _ 0)) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ straightenedVertex v := by
  intro e
  let u : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  have hu : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) = stdSimplex.map u :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let σ₀ := v ≫ ambientUniversalProjection.{u}.hom
  let σ₁ := stdSimplex.map u ≫ σ₀
  have hσe : e ≫ ambientUniversalProjection.{u}.hom = σ₁ := by
    dsimp only [e, σ₁, σ₀]; rw [Category.assoc, hu]
  let b₀ := (SSet.yonedaEquiv σ₀).obj ⟨⟨0⟩⟩
  let b₁ := (SSet.yonedaEquiv σ₁).obj ⟨⟨0⟩⟩
  have hb₁ : b₁ = b₀ := yonedaEquiv_precomp_obj u σ₀ 0
  let a₀ := ambientStraighteningTranspose (Over.homMk v rfl : Over.mk σ₀ ⟶ ambientUniversalProjection.{u})
  let J₀ := straighteningJoinedOrdinalSimplex σ₀ ambCounit.{u} (𝟙 Δ[0])
  have hNat := congrArg (fun t ↦ SimplicialPresheafDiagram.component t b₁)
    (ambientStraighteningTranspose_precomp u v)
  rw [SimplicialPresheafDiagram.component_comp, coherentStraighteningFunctor_map_component] at hNat
  have hJoinNat := straighteningJoinedSimplex_naturality (p := σ₁) (q := σ₀)
    ambCounit.{u} (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.map u) rfl
  rw [Category.id_comp] at hJoinNat
  have hOrdNat : straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) ≫
      coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u} =
      cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫ J₀ := by
    unfold straighteningJoinedOrdinalSimplex
    rw [Category.assoc, hJoinNat]
    dsimp only [J₀, straighteningJoinedOrdinalSimplex]
    have hNatIso : cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫
        coherentRealizationStdSimplexIso.inv.app ⦋0 + 1⦌ =
        coherentRealizationStdSimplexIso.inv.app ⦋1 + 1⦌ ≫
          coherentRealization.map (stdSimplex.map (tensorHomOf u (𝟙 ⦋0⦌))) :=
      coherentRealizationStdSimplexIso.inv.naturality (tensorHomOf u (𝟙 ⦋0⦌))
    rw [← Category.assoc (cosimplicialThickening.map _), hNatIso, Category.assoc,
      straighteningJoinedSimplex_restrict, Category.comp_id]
  have hEdgeNat := thickeningTriangleEdge_naturality
    (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌)) (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩)
    (tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap
    (show (⟨0⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨1⟩ by decide)
    (show (⟨1⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨2⟩ by decide)
  have hDegEdge : thickeningTriangleEdge
      (x := (⟨(tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap (⟨0⟩ : ULift.{u + 1} (Fin 3))⟩ :
        cosimplicialThickening.{u + 1}.obj ⦋1⦌))
      (y := ⟨(tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap (⟨1⟩ : ULift.{u + 1} (Fin 3))⟩)
      (z := ⟨(tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap (⟨2⟩ : ULift.{u + 1} (Fin 3))⟩)
      ((tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap.monotone
        (show (⟨0⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨1⟩ by decide))
      ((tensorHomOf u (𝟙 ⦋0⦌)).toOrderHom.uliftMap.monotone
        (show (⟨1⟩ : ULift.{u + 1} (Fin 3)) ≤ ⟨2⟩ by decide)) =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
        thickeningVertexOfPath (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide) :
          (⟨⟨0⟩⟩ : cosimplicialThickening.{u + 1}.obj ⦋1⦌) ⟶ ⟨⟨1⟩⟩) :=
    (thickeningTriangleEdge_degenerate _ _ (Or.inl rfl)).trans
      (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hCompEq : ∀ (c : ambientOppositeQuasicategories.{u}) (hc : b₁ = c),
      SimplicialPresheafDiagram.component
        (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ v) (Category.assoc _ _ _)))
        b₁ ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hc) =
      eqToHom (congrArg (coherentStraighteningPresheaf σ₁ ambCounit.{u}).value hc) ≫
        homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
          (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶ coherentRelativeCone σ₀ ambCounit.{u} ↦
              k.obj c)
            (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
          (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) ≫
        SimplicialPresheafDiagram.component a₀ c := by
    rintro _ rfl
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact hNat.symm
  have hSE : straightenedEdge e ≫
      eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) (congrArg (fun s ↦
        (SSet.yonedaEquiv s : cosimplicialThickening.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩)
        hσe)) =
      thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
        homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
          (joinedOrdinal_obj_castSucc σ₁ 0) (joinedOrdinal_obj_last σ₁) ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ v) (Category.assoc _ _ _))) b₁ := by
    have hTrans : ∀ {s₁ s₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}}
        (hs : s₁ = s₂) (m : Over.mk s₁ ⟶ ambientUniversalProjection.{u})
        (m' : Over.mk s₂ ⟶ ambientUniversalProjection.{u}), m.left = m'.left →
        (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex s₁ ambCounit.{u} (𝟙 Δ[1]))
            (joinedOrdinal_obj_castSucc s₁ 0) (joinedOrdinal_obj_last s₁) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m)
            ((SSet.yonedaEquiv s₁ : cosimplicialThickening.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u}).obj
              ⟨⟨0⟩⟩)) ≫
          eqToHom (congrArg (fun s : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u} ↦
            (ambientMarkedValue ((SSet.yonedaEquiv s : cosimplicialThickening.obj ⦋1⦌ ⟶
              ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩)).obj) hs) =
        thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
            (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
          homMap (straighteningJoinedOrdinalSimplex s₂ ambCounit.{u} (𝟙 Δ[1]))
            (joinedOrdinal_obj_castSucc s₂ 0) (joinedOrdinal_obj_last s₂) ≫
          SimplicialPresheafDiagram.component (ambientStraighteningTranspose m')
            ((SSet.yonedaEquiv s₂ : cosimplicialThickening.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u}).obj
              ⟨⟨0⟩⟩) := by
      rintro s _ rfl m m' hm
      have hmm : m = m' := Over.OverMorphism.ext hm
      subst hmm; exact Category.comp_id _
    exact hTrans hσe (Over.homMk e rfl) (Over.homMk (stdSimplex.map u ≫ v) (Category.assoc _ _ _))
      (congrArg (· ≫ v) hu)
  have hEqB0 : (SSet.yonedaEquiv (e ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b₀ :=
    (congrArg (fun s ↦ (SSet.yonedaEquiv s : cosimplicialThickening.obj ⦋1⦌ ⟶
      ambientOppositeQuasicategories.{u}).obj ⟨⟨0⟩⟩) hσe).trans hb₁
  have hEqJoin : straightenedEdge e ≫ eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hEqB0) =
      (thickeningTriangleEdge (x := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌))
          (y := ⟨⟨1⟩⟩) (z := ⟨⟨2⟩⟩) (by decide) (by decide) ≫
        homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
          (joinedOrdinal_obj_castSucc σ₁ 0) (joinedOrdinal_obj_last σ₁) ≫
        SimplicialPresheafDiagram.component
          (ambientStraighteningTranspose (Over.homMk (stdSimplex.map u ≫ v) (Category.assoc _ _ _))) b₁) ≫
        eqToHom (congrArg (fun b ↦ (ambientMarkedValue b).obj) hb₁) :=
    (congrArg (_ ≫ ·) (eqToHom_trans _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hSE))
  rw [hEqJoin, Category.assoc, Category.assoc, hCompEq b₀ hb₁]
  have hMapComp : homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
        (joinedOrdinal_obj_castSucc σ₁ 0) (joinedOrdinal_obj_last σ₁) ≫
      eqToHom (congrArg (coherentStraighteningPresheaf σ₁ ambCounit.{u}).value hb₁) ≫
      homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶ coherentRelativeCone σ₀ ambCounit.{u} ↦
            k.obj b₀)
          (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
        (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
      (cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌))).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ ≫
        homMap J₀ (joinedOrdinal_obj_castSucc σ₀ 0) (joinedOrdinal_obj_last σ₀) := by
    have h2 : homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) ≫
          coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
        (by
          show (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) ≫
            coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj ⟨⟨0⟩⟩ =
            (coherentRelativeConeBase σ₀ ambCounit.{u}).obj b₀
          rw [hOrdNat]; exact joinedOrdinal_obj_castSucc σ₀ 0)
        (by
          show (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) ≫
            coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj ⟨⟨2⟩⟩ =
            coherentRelativeConeApex σ₀ ambCounit.{u}
          rw [hOrdNat]; exact joinedOrdinal_obj_last σ₀) =
        (cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌))).map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ ≫
          homMap J₀ (joinedOrdinal_obj_castSucc σ₀ 0) (joinedOrdinal_obj_last σ₀) := by
      have hFun : ∀ {F G : cosimplicialThickening.obj ⦋2⦌ ⟶ coherentRelativeCone σ₀ ambCounit.{u}}
          (hFG : F = G)
          (hx : F.obj ⟨⟨0⟩⟩ = (coherentRelativeConeBase σ₀ ambCounit.{u}).obj b₀)
          (hy : F.obj ⟨⟨2⟩⟩ = coherentRelativeConeApex σ₀ ambCounit.{u}),
          homMap F hx hy = homMap G (hFG ▸ hx) (hFG ▸ hy) := by
        rintro F _ rfl _ _; rfl
      refine (hFun hOrdNat _ _).trans ?_
      refine (homMap_comp (rfl : cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫ J₀ =
          cosimplicialThickening.map (tensorHomOf u (𝟙 ⦋0⦌)) ≫ J₀)
        (a := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋2⦌)) (b := ⟨⟨2⟩⟩)
        (c := (⟨⟨0⟩⟩ : cosimplicialThickening.obj ⦋1⦌)) (d := ⟨⟨1⟩⟩)
        rfl rfl (joinedOrdinal_obj_castSucc σ₀ 0) (joinedOrdinal_obj_last σ₀) _ _).symm.trans ?_
      dsimp only [homMap]
      exact congrArg (· ≫ _) (Category.comp_id _)
    have hSub : ∀ (c : ambientOppositeQuasicategories.{u}) (hc : b₁ = c),
        homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]))
          (joinedOrdinal_obj_castSucc σ₁ 0) (joinedOrdinal_obj_last σ₁) ≫
          eqToHom (congrArg (coherentStraighteningPresheaf σ₁ ambCounit.{u}).value hc) ≫
          homMap (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
            (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶
              coherentRelativeCone σ₀ ambCounit.{u} ↦ k.obj c)
              (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u}))
            (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl) =
        homMap (straighteningJoinedOrdinalSimplex σ₁ ambCounit.{u} (𝟙 Δ[1]) ≫
            coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u})
          (by
            rw [← hc]
            exact (congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
              (joinedOrdinal_obj_castSucc σ₁ 0)).trans
              (congrArg (fun k : ambientOppositeQuasicategories.{u} ⟶
                coherentRelativeCone σ₀ ambCounit.{u} ↦ k.obj b₁)
                (coherentRelativeConeMap_base (stdSimplex.map u) rfl ambCounit.{u})))
          ((congrArg (coherentRelativeConeMap (stdSimplex.map u) rfl ambCounit.{u}).obj
              (joinedOrdinal_obj_last σ₁)).trans
            (coherentRelativeConeMap_apex ambCounit.{u} (stdSimplex.map u) rfl)) := by
      rintro _ rfl
      rw [eqToHom_refl, Category.id_comp]
      exact homMap_comp rfl _ _ _ _ _ _
    exact (hSub b₀ hb₁).trans h2
  rw [← Category.assoc (homMap _ _ _), ← Category.assoc (homMap _ _ _ ≫ eqToHom _),
    Category.assoc (homMap _ _ _), hMapComp]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (hEdgeNat.trans hDegEdge)))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **Core fiber-comparison straightening identity for vertices.**
For any vertex `x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}` classifying `b` (`M := ambientMarkedValue b`),
every vertex `v : Δ[0] ⟶ M.obj` sent into `ambientUniversalProjection.{u}.left` via
`ambientUniversalFiberComparison x ≫ pullback.fst` straightens back to `v` on the nose. -/
theorem straightenedVertex_ambientUniversalFiberComparison
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})
    (v : (Δ[0] : SSet.{u + 1}) ⟶
      (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
        (SSet.yonedaEquiv x))).obj) :
    let b := coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)
    let v_tot : (Δ[0] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left :=
      v ≫ ambientUniversalFiberComparison x ≫ pullback.fst ambientUniversalProjection.{u}.hom x
    straightenedVertex v_tot ≫
      eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj)
        (show (SSet.yonedaEquiv (v_tot ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b from by
          have hσ : v_tot ≫ ambientUniversalProjection.{u}.hom = x := by
            dsimp only [v_tot]
            rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
            have hT : (v ≫ ambientUniversalFiberComparison x) ≫
                pullback.snd ambientUniversalProjection.{u}.hom x = 𝟙 (Δ[0] : SSet.{u + 1}) :=
              stdSimplex.isTerminalObj₀.hom_ext _ _
            exact (congrArg (· ≫ x) hT).trans (Category.id_comp x)
          rw [hσ]
          exact (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm)) = v := by
  intro b v_tot
  let e := stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ v
  have hEdge := straightenedEdge_ambientUniversalFiberComparison x e
  have hConst := straightenedEdge_const_vertex v_tot
  have hAssoc : e ≫ ambientUniversalFiberComparison x ≫
      pullback.fst ambientUniversalProjection.{u}.hom x =
      stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ v_tot :=
    Category.assoc _ _ _
  have hEqB : (SSet.yonedaEquiv (v_tot ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b := by
    have hσ : v_tot ≫ ambientUniversalProjection.{u}.hom = x := by
      dsimp only [v_tot]
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]
      have hT : (v ≫ ambientUniversalFiberComparison x) ≫
          pullback.snd ambientUniversalProjection.{u}.hom x = 𝟙 (Δ[0] : SSet.{u + 1}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact (congrArg (· ≫ x) hT).trans (Category.id_comp x)
    rw [hσ]
    exact (coherentNerveVertexEquiv_eval (SSet.yonedaEquiv x)).symm
  have hComb : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫
      straightenedVertex v_tot ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hEqB) = e := by
    rw [← Category.assoc, ← hConst, Category.assoc, eqToHom_trans]
    have hTransE : ∀ {f₁ f₂ : (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left}
        (hf : f₁ = f₂)
        (hb₁ : (SSet.yonedaEquiv (f₁ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b)
        (hb₂ : (SSet.yonedaEquiv (f₂ ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b),
        straightenedEdge f₁ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hb₁) =
          straightenedEdge f₂ ≫ eqToHom (congrArg (fun b' ↦ (ambientMarkedValue b').obj) hb₂) := by
      rintro f _ rfl _ _; rfl
    have hb₁ : (SSet.yonedaEquiv ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ v_tot) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b := by
      have hu : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
          stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [Category.assoc, hu]
      exact (yonedaEquiv_precomp_obj (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) _ 0).trans hEqB
    have hb₂ : (SSet.yonedaEquiv ((e ≫ ambientUniversalFiberComparison x ≫
        pullback.fst ambientUniversalProjection.{u}.hom x) ≫
        ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩ = b :=
      (congrArg (fun f ↦ (SSet.yonedaEquiv (f ≫ ambientUniversalProjection.{u}.hom)).obj ⟨⟨0⟩⟩)
        hAssoc).trans hb₁
    exact (hTransE hAssoc.symm hb₁ hb₂).trans hEdge
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) =
      𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hApply := congrArg (stdSimplex.δ (1 : Fin 2) ≫ ·) hComb
  rw [← Category.assoc, hδ1, Category.id_comp] at hApply
  exact hApply.trans (by dsimp only [e]; rw [← Category.assoc, hδ1, Category.id_comp])

end

end HigherToposTheory.EtaleRepresentableUniversal
