module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafToposPlus

import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter6.RepresentableSubobjects
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter6.SheafPlusUniversalProperty
public import HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import HigherToposTheory.Chapter6.FunctorFamilies

/-!
# Pointwise ingredients for the factorization of the plus unit

This file collects pointwise facts used to attack `PlusUnitFactors J` (HTT Remark 6.2.2.15) along
the printed description of the plus construction `F† = ρ_! π_* e^* F` (HTT Construction 6.2.2.9).

- `CoveringSievePlus.sieveRepresentableCone_isLimit`: for a sieve `S` on `c` with characteristic
  subobject `U_S ⊆ j(c)`, and for **every** presheaf `F`, the cone
  `Map(U_S, F) ⟶ Map(j(d), F)` over the arrows `d ⟶ c` of `S` is a limit diagram. This is the
  sieve-limit formula `Map(U_S, F) ≃ lim_S F` used in HTT Remark 6.2.2.10. The cone is the image of
  one cocone of representables, independent of `F`, under `Map(-, F)`, so it is natural in `F`.
  For sheaves the analogous cone with apex `Map(j(c), F)` was already a limit
  (`sieveValueCone_isLimit`); here no sheaf condition is needed.
- `CoveringSievePlus.forgetAdjunctionUnit_naturality`: the unit `η : 𝟙 ⟶ ρ^* ρ_!` of the adjunction
  `ρ_! ⊣ ρ^*` on `P(Cov(C))` is natural in the homotopy category.
- `CoveringSievePlus.coverVertex` and `CoveringSievePlus.coverEdge`: for a covering sieve `T` on
  `c`, the vertex `(c, T)` of `Cov(C)` and the edge `ε : (c, T) ⟶ s(c)` to the maximal cover. It lies
  over the identity of `c` (`coverEdge_map_covForget`).
- `CoveringSievePlus.plusUnitFactors_of_coverPointLifts`: `PlusUnitFactors J` follows from
  `CoverPointLifts J`. This condition asks that every component of `H(j(c))(s(c))` over the
  identity of `c` restrict, along some `ε`, into the image of `H(i)` for the covering
  monomorphism `i`, where `H = π_* e^*`. It is a condition on components over the identity only,
  not on every Yoneda corepresentation.
- `CoveringSievePlus.plusUnitFactors_of_plusPointwiseFormula`: `CoverPointLifts J`, hence
  `PlusUnitFactors J`, follows from `PlusPointwiseFormula J`, the statement of HTT Remark 6.2.2.10 on
  components (`π₀ H(F)(c, T) ≃ [U_R, F]`, natural in `F`) together with its compatibility with the
  restriction along `ε` and the comparison `α`. The lift is the class of `id_{U_R}`. The pointwise
  formula itself is not proved here.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "ho" => SSet.HomotopyCategory.homMk

namespace CoveringSievePlus

variable {C : SSet.{u}}

/-! ### The sieve-limit formula for every presheaf -/

/-- The shape of the diagram of a sieve `S` on `c`: the arrows `d ⟶ c` of `S`, lifted to the
universe of the ambient presheaf category. -/
def sieveShape (c : C _⦋0⦌) (S : ObjectSieve c) : SSet.{u + 1} :=
  ((RepresentableSubobjects.liftSieve.{u, u + 1} S).subcomplex : SSet.{u + 1})

/-- The diagram `d ↦ j(d)` of representables indexed by the arrows `d ⟶ c` of a sieve `S`. -/
def sieveYonedaDiagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    sieveShape c S ⟶ PresheafAmbient.presheaves.{u, u + 1} C :=
  RepresentableSubobjects.sieveDiagram.{u, u + 1} c S ≫
    RepresentableSubobjects.representableSliceProjection.{u, u + 1} c

/-- The colimit cocone of the representables of a sieve `S` on `c`. Its apex is the characteristic
subobject `U_S` of `j(c)` (`sieveRepresentableCocone_point`). -/
def sieveRepresentableCocone (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightCone (sieveShape c S) ⟶ PresheafAmbient.presheaves.{u, u + 1} C :=
  characteristicSourceCone c S

/-- The base of `sieveRepresentableCocone` is the diagram of representables of the sieve. -/
theorem sieveRepresentableCocone_diagram (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConeDiagram.app (sieveShape c S) ≫ sieveRepresentableCocone c S =
      sieveYonedaDiagram c S := by
  change simplicialRightConeDiagram.app _ ≫ ((RepresentableSubobjects.characteristicCone.{u, u + 1}
    c S).val ≫ _) = _
  rw [← Category.assoc, (RepresentableSubobjects.characteristicCone.{u, u + 1} c S).property.1]
  rfl

/-- The apex of `sieveRepresentableCocone` is the source `U_S` of the characteristic arrow
`U_S ⟶ j(c)` of the sieve. -/
theorem sieveRepresentableCocone_point (c : C _⦋0⦌) (S : ObjectSieve c) :
    simplicialRightConePoint.app (sieveShape c S) ≫ sieveRepresentableCocone c S =
      SSet.const ((simplicialOvercategoryProjection (SSet.const (X := Δ[0])
        (RepresentableSubobjects.representable.{u, u + 1} c))).app (op ⦋0⦌)
          (RepresentableSubobjects.characteristicApex.{u, u + 1} c S)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact SSet.yonedaEquiv_comp (simplicialRightConePoint.app _ ≫
    (RepresentableSubobjects.characteristicCone.{u, u + 1} c S).val)
      (RepresentableSubobjects.representableSliceProjection.{u, u + 1} c)

/-- The cocone of representables of a sieve is a colimit diagram in presheaves. -/
theorem sieveRepresentableCocone_isColimit (c : C _⦋0⦌) (S : ObjectSieve c) :
    IsColimitDiagram (sieveRepresentableCocone c S) :=
  characteristicSourceCone_isColimit c S

set_option backward.isDefEq.respectTransparency false in
/-- **The sieve-limit formula** (used in HTT Remark 6.2.2.10). For a sieve `S` on `c` with
characteristic subobject `U_S ⊆ j(c)` and **every** presheaf `F`, the cone
`Map(U_S, F) ⟶ Map(j(d), F)` over the arrows `d ⟶ c` of `S` is a limit diagram of spaces. Hence
`Map(U_S, F) ≃ lim_S F`. The cone is the image of the cocone `sieveRepresentableCocone c S`, which
does not depend on `F`, under the represented functor `Map(-, F)`. -/
theorem sieveRepresentableCone_isLimit [C.Quasicategory] (F : (presheaves C) _⦋0⦌) (c : C _⦋0⦌)
    (S : ObjectSieve c) :
    IsLimitDiagram ((printedYonedaLiftedConeIso (sieveShape c S).op).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map (oppositeCoconeDiagram (sieveRepresentableCocone c S)) ≫
        LocalEquivalences.representedBy (ULift.up F)) := by
  apply LocalEquivalences.representedBy_limit
  apply (isColimitDiagram_iff_isLimitDiagram_opposite _).1
  exact sieveRepresentableCocone_isColimit c S

/-! ### Naturality of the unit of `ρ_! ⊣ ρ^*` -/

variable [C.Quasicategory] (J : InfinityGrothendieckTopology C)

/-- **Naturality of the unit** `η : 𝟙 ⟶ ρ^* ρ_!` of the adjunction `ρ_! ⊣ ρ^*` between `P(Cov(C))`
and `P(C)`, in the homotopy category of `P(Cov(C))`: for an edge `e : a ⟶ b`,
`η_b ∘ e ≃ ρ^* ρ_!(e) ∘ η_a`. -/
theorem forgetAdjunctionUnit_naturality {a b : (presheaves (covInfinityCat J)) _⦋0⦌}
    (e : Edge a b) :
    ho e ≫ ho ((forgetAdjunctionUnit J).val.component b) =
      ho ((forgetAdjunctionUnit J).val.component a) ≫
        ho (e.map (forgetLeftExtension J ≫ forgetRestriction J)) :=
  (HomotopyCategory.homMk_comp_homMk (e₀₁ := e.map (𝟙 _))
    (Edge.CompStruct.ofSimplicialObjectHomotopy
      (forgetAdjunctionUnit J).val.toSimplicialObjectHomotopy e)).trans
    (HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.ofSimplicialObjectHomotopy'
        (forgetAdjunctionUnit J).val.toSimplicialObjectHomotopy e)).symm


/-! ### The edge from a covering sieve to the maximal sieve -/

omit [C.Quasicategory] in
private theorem const_app_eq {X Y : SSet.{u}} (y : Y _⦋0⦌) {n : ℕ} (x : X _⦋n⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋n⦌) x = SSet.yonedaEquiv (SSet.const y : Δ[n] ⟶ Y) := by
  calc (SSet.const y : X ⟶ Y).app (op ⦋n⦌) x
      = (SSet.const y : X ⟶ Y).app (op ⦋n⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm x)) := by
        rw [Equiv.apply_symm_apply]
    _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ SSet.const y) := (SSet.yonedaEquiv_comp _ _).symm
    _ = _ := by rw [SSet.comp_const]

/-- The maximal sieve on `c`, as a vertex of the poset of covering sieves on `c` in `hC`. -/
def maximalFiber (c : C _⦋0⦌) :
    CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c) :=
  ⟨⊤, (infinityGrothendieckTopologyEquivHomotopy C J).top_mem _⟩

/-- The inclusion of the nerve of the poset of covering sieves on `c` into `Cov(C)`, as the strict
fiber of `ρ : Cov(C) ⟶ C` over `c` (`covInfinityCatFiberIso`). -/
def fiberToCov (c : C _⦋0⦌) :
    nerve (CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) ⟶
      covInfinityCat J :=
  (covInfinityCatFiberIso J c).inv ≫ pullback.fst _ _

/-- The fiber inclusion lies over the constant map at `c`. -/
theorem fiberToCov_covForget (c : C _⦋0⦌) :
    fiberToCov J c ≫ covForget J = SSet.const c := by
  change (covInfinityCatFiberIso J c).inv ≫ pullback.fst (covForget J) (SSet.const c) ≫
    covForget J = _
  rw [pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The vertex `y = (c, R)` of `Cov(C)` given by a covering sieve `R` on `c` in `hC`. -/
def coverVertex (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    (covInfinityCat J) _⦋0⦌ :=
  (fiberToCov J c).app (op ⦋0⦌) (nerveEquiv.symm R)

/-- The vertex `(c, R)` lies over `c`. -/
theorem covForget_coverVertex (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    (covForget J).app (op ⦋0⦌) (coverVertex J c R) = c := by
  change (fiberToCov J c ≫ covForget J).app (op ⦋0⦌) _ = c
  rw [fiberToCov_covForget]
  exact (const_app_eq c (X := nerve _) (n := 0) (nerveEquiv.symm R)).trans (SSet.yonedaEquiv_const c)

set_option backward.isDefEq.respectTransparency false in
private theorem covVertex_ext {a b : (covInfinityCat J) _⦋0⦌}
    (h₁ : (covForget J).app (op ⦋0⦌) a = (covForget J).app (op ⦋0⦌) b)
    (h₂ : (pullback.snd (nerveAdjunction.unit.app C)
      (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app (op ⦋0⦌) a =
      (pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J)))).app (op ⦋0⦌) b) :
    a = b := by
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₁
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h₂

set_option backward.isDefEq.respectTransparency false in
/-- The vertex of the maximal sieve on `c` is the maximal cover `s(c)`. -/
theorem coverVertex_maximalFiber (c : C _⦋0⦌) :
    coverVertex J c (maximalFiber J c) = (maximalCoverSection J).app (op ⦋0⦌) c := by
  apply covVertex_ext
  · rw [covForget_coverVertex]
    exact (congrArg (fun f ↦ f.app (op ⦋0⦌) c) (maximalCoverSection_covForget J)).symm
  · have h₁ : fiberToCov J c ≫ pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J))) =
        nerveMap (CovCat.fiberInclusion (infinityGrothendieckTopologyEquivHomotopy C J)
          (HomotopyCategory.mk c)) := by
      unfold fiberToCov covInfinityCatFiberIso
      rw [Category.assoc]
      exact IsPullback.isoIsPullback_inv_fst _ _ _ _
    have h₂ := maximalCoverSection_snd J
    change (fiberToCov J c ≫ _).app (op ⦋0⦌) _ = (maximalCoverSection J ≫ _).app (op ⦋0⦌) c
    rw [h₁, h₂]
    apply nerveEquiv.injective
    exact Eq.trans rfl (congrArg (maximalCoverFunctor J).obj (nerveAdjunction_unit_vertex c)).symm

/-- **The edge `ε : (c, R) ⟶ s(c)`** of `Cov(C)` from the vertex of a covering sieve `R` on `c` to
the maximal cover of `c`, given by the inclusion `R ⊆ C_{/c}` in the fiber of `ρ` over `c`. -/
def coverEdge (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    Edge (coverVertex J c R) ((maximalCoverSection J).app (op ⦋0⦌) c) :=
  ((nerve.edgeMk (homOfLE (show R ≤ maximalFiber J c from le_top (a := R.1)))).map
    (fiberToCov J c)).ofEq rfl (coverVertex_maximalFiber J c)

set_option backward.isDefEq.respectTransparency false in
/-- The edge `ε` lies over the identity of `c`: `ρ(ε)` is the degenerate edge at `c`. Hence every
presheaf of the form `ρ^* X` sends `ε` to a degenerate edge. -/
theorem coverEdge_map_covForget (c : C _⦋0⦌)
    (R : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c)) :
    ((coverEdge J c R).map (covForget J)).edge = C.σ (0 : Fin 1) c := by
  have hc : SSet.yonedaEquiv (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) = C.σ (0 : Fin 1) c := by
    have h : (SSet.const c : (Δ[1] : SSet.{u}) ⟶ C) =
        stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ SSet.yonedaEquiv.symm c := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    rfl
  have hε : ((coverEdge J c R).map (covForget J)).edge = (fiberToCov J c ≫ covForget J).app
      (op ⦋1⦌) (ComposableArrows.mk₁ (homOfLE (show R ≤ maximalFiber J c from le_top (a := R.1)))) :=
    rfl
  rw [hε, fiberToCov_covForget, const_app_eq, hc]

/-! ### The plus unit on components -/

open presheaves

section Values

variable {A B : SSet.{u}}

/-- Evaluation of presheaves on `A` at a vertex. -/
private abbrev ev (x : A _⦋0⦌) : presheaves A ⟶ spaces.{u} :=
  evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}

private theorem restrict_ev (f : A ⟶ B) (a : A _⦋0⦌) :
    restrict f ≫ ev a = ev (f.app (op ⦋0⦌) a) :=
  SliceClassification.pre_evaluation (Z := spaces.{u}) _ _

/-- The value of a restricted presheaf is the value at the image vertex. -/
private theorem value_restrict (f : A ⟶ B) (X : (presheaves B) _⦋0⦌) (a : A _⦋0⦌) :
    (vertexEquiv A ((restrict f).app (op ⦋0⦌) X)).app (op ⦋0⦌)
        (printedYonedaEvaluationVertex a) =
      (vertexEquiv B X).app (op ⦋0⦌) (printedYonedaEvaluationVertex (f.app (op ⦋0⦌) a)) := by
  rw [restrict_vertex]
  rfl

/-- The value of a restricted presheaf is the value at the image vertex. -/
theorem kanValue_restrict (f : A ⟶ B) (X : (presheaves B) _⦋0⦌) (a : A _⦋0⦌) :
    kanValue ((restrict f).app (op ⦋0⦌) X) a = kanValue X (f.app (op ⦋0⦌) a) :=
  congrArg spaces.vertexEquiv (value_restrict f X a)

/-- Transport of the map on components along an equality of edges of `spaces`. -/
private theorem mapπ₀_spacesHom_transport {v w v' w' : spaces.{u} _⦋0⦌} (e : Edge v w)
    (e' : Edge v' w') (hv : v = v') (hw : w = w') (h : e.edge = e'.edge)
    (x : π₀ (spaces.vertexEquiv v).obj) :
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hw) (mapπ₀ (spacesHom e).hom x) =
      mapπ₀ (spacesHom e').hom (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hv) x) := by
  subst hv hw
  obtain rfl : e = e' := Edge.ext h
  rfl

/-- A degenerate edge of `spaces` acts trivially on components. -/
private theorem mapπ₀_spacesHom_of_edge_eq_σ {v w : spaces.{u} _⦋0⦌} (e : Edge v w)
    (b : spaces.{u} _⦋0⦌) (hv : v = b) (hw : w = b) (h : e.edge = spaces.{u}.σ 0 b)
    (x : π₀ (spaces.vertexEquiv v).obj) :
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hw) (mapπ₀ (spacesHom e).hom x) =
      cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hv) x := by
  rw [mapπ₀_spacesHom_transport e (Edge.id b) hv hw h, spacesHom_id]
  exact SSet.mapπ₀_id_apply _

/-- The value at `a` of the restriction of a map of presheaves is its value at the image of `a`. -/
private theorem mapπ₀_kanValueMap_restrict (f : A ⟶ B) {X' X : (presheaves B) _⦋0⦌}
    (p : Edge X' X) (a : A _⦋0⦌) (x : π₀ (kanValue ((restrict f).app (op ⦋0⦌) X') a).obj) :
    cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict f X a))
        (mapπ₀ (kanValueMap (p.map (restrict f)) a).hom x) =
      mapπ₀ (kanValueMap p (f.app (op ⦋0⦌) a)).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict f X' a)) x) := by
  refine mapπ₀_spacesHom_transport _ _ (value_restrict f X' a) (value_restrict f X a) ?_ x
  change (ev a).app (op ⦋1⦌) ((restrict f).app (op ⦋1⦌) p.edge) =
    (ev (f.app (op ⦋0⦌) a)).app (op ⦋1⦌) p.edge
  rw [← restrict_ev f a]
  rfl

/-- Restricting a restricted presheaf along an edge with degenerate image acts trivially on
components. -/
private theorem mapπ₀_kanRestriction_restrict (f : A ⟶ B) (X : (presheaves B) _⦋0⦌)
    {d c : A _⦋0⦌} (g : A.Edge d c) {b : B _⦋0⦌} (hg : (g.map f).edge = B.σ 0 b)
    (hc : f.app (op ⦋0⦌) c = b) (hd : f.app (op ⦋0⦌) d = b)
    (x : π₀ (kanValue ((restrict f).app (op ⦋0⦌) X) c).obj) :
    cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        ((kanValue_restrict f X d).trans (congrArg (kanValue X) hd)))
        (mapπ₀ (kanRestriction ((restrict f).app (op ⦋0⦌) X) g).hom x) =
      cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        ((kanValue_restrict f X c).trans (congrArg (kanValue X) hc))) x := by
  refine mapπ₀_spacesHom_of_edge_eq_σ _ ((vertexEquiv B X).app (op ⦋0⦌)
    (printedYonedaEvaluationVertex b)) ((value_restrict f X c).trans (by rw [hc]))
    ((value_restrict f X d).trans (by rw [hd])) ?_ x
  have hσ : ((SSet.uliftFunctor.{u + 1, u}).obj B.op).σ 0 (printedYonedaEvaluationVertex b) =
      ULift.up (SSet.opObjEquiv.symm (B.σ 0 b)) := by
    change ULift.up ((B.op).σ 0 (SSet.opObjEquiv.symm b)) = _
    rw [SSet.op_σ]
    rfl
  change (vertexEquiv A ((restrict f).app (op ⦋0⦌) X)).app (op ⦋1⦌)
    (ULift.up (opEdge g).edge) = _
  rw [restrict_vertex]
  change (vertexEquiv B X).app (op ⦋1⦌) (ULift.up (SSet.opObjEquiv.symm ((g.map f).edge))) = _
  rw [hg, ← hσ, ← SSet.σ_naturality_apply]

/-- Values of a square in the homotopy category of presheaves. -/
private theorem mapπ₀_kanValueMap_square {F₀ F₁ F₂ F₃ : (presheaves A) _⦋0⦌} {p : Edge F₀ F₁}
    {p' : Edge F₁ F₃} {q : Edge F₀ F₂} {q' : Edge F₂ F₃} (h : ho p ≫ ho p' = ho q ≫ ho q')
    (x : A _⦋0⦌) (s : π₀ (kanValue F₀ x).obj) :
    mapπ₀ (kanValueMap p' x).hom (mapπ₀ (kanValueMap p x).hom s) =
      mapπ₀ (kanValueMap q' x).hom (mapπ₀ (kanValueMap q x).hom s) := by
  obtain ⟨s, rfl⟩ := (valueIso F₀ x).toEquiv.surjective s
  change _ = mapπ₀ (kanValueMap q' x).hom (mapπ₀ (kanValueMap q x).hom ((valueIso F₀ x).hom s))
  change mapπ₀ (kanValueMap p' x).hom (mapπ₀ (kanValueMap p x).hom ((valueIso F₀ x).hom s)) = _
  rw [← valueIso_naturality, ← valueIso_naturality, ← valueIso_naturality, ← valueIso_naturality]
  congr 1
  have := congrArg (valueFunctor x).map h
  rw [Functor.map_comp, Functor.map_comp] at this
  exact ConcreteCategory.congr_hom this s

/-- The value of an identity edge acts trivially on components. -/
private theorem mapπ₀_kanValueMap_id (F : (presheaves A) _⦋0⦌) (x : A _⦋0⦌)
    (s : π₀ (kanValue F x).obj) : mapπ₀ (kanValueMap (Edge.id F) x).hom s = s := by
  refine (mapπ₀_spacesHom_of_edge_eq_σ (valueEdge (Edge.id F) x)
    ((vertexEquiv A F).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)) rfl rfl ?_ _ : _)
  change (ev x).app (op ⦋1⦌) ((presheaves A).σ 0 F) = _
  rw [SSet.σ_naturality_apply]
  exact congrArg _ (eval_eq F x)

/-- The restriction transport, at a vertex equal to the image. -/
private theorem mapπ₀_kanValueMap_restrict' (f : A ⟶ B) {X' X : (presheaves B) _⦋0⦌}
    (p : Edge X' X) (a : A _⦋0⦌) {b : B _⦋0⦌} (hb : f.app (op ⦋0⦌) a = b)
    (x : π₀ (kanValue ((restrict f).app (op ⦋0⦌) X') a).obj) :
    cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
        ((kanValue_restrict f X a).trans (congrArg (kanValue X) hb)))
        (mapπ₀ (kanValueMap (p.map (restrict f)) a).hom x) =
      mapπ₀ (kanValueMap p b).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
          ((kanValue_restrict f X' a).trans (congrArg (kanValue X') hb))) x) := by
  subst hb
  exact mapπ₀_kanValueMap_restrict f p a x

/-- Values of a composite in the homotopy category of presheaves. -/
private theorem mapπ₀_kanValueMap_comp {F₀ F₁ F₂ : (presheaves A) _⦋0⦌} {p : Edge F₀ F₁}
    {p' : Edge F₁ F₂} {p'' : Edge F₀ F₂} (h : ho p ≫ ho p' = ho p'')
    (x : A _⦋0⦌) (s : π₀ (kanValue F₀ x).obj) :
    mapπ₀ (kanValueMap p' x).hom (mapπ₀ (kanValueMap p x).hom s) =
      mapπ₀ (kanValueMap p'' x).hom s := by
  have h' : ho p ≫ ho p' = ho p'' ≫ ho (Edge.id F₂) := by
    rw [h, HomotopyCategory.homMk_id, Category.comp_id]
  rw [mapπ₀_kanValueMap_square h' x s, mapπ₀_kanValueMap_id]

end Values

section Factorization

private theorem evalFunctionEdge_id {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    evalFunctionEdge x (Edge.id (functionSpaceVertexEquiv A B f)) = Edge.id _ := by
  apply Edge.ext
  change ((Edge.id _).map (PointwiseIsomorphisms.evaluation A B x)).edge = _
  rw [Edge.map_id, Edge.id_edge, Edge.id_edge]
  exact congrArg _ (eval_functionSpaceVertex f x)

/-- The defining triangle of the plus unit: `α_F` followed by `u_F` is the restricted unit. -/
private theorem plusUnitAt_triangle (F : (presheaves C) _⦋0⦌) :
    ho (evalFunctionEdge F (plusComparisonFunctionEdge J)) ≫ ho (plusUnitAt J F) =
      ho (plusComparisonComponent J F) := by
  let I := plusCounitInverse J (plusComparison_isIso J)
  have e₁ : ho (evalFunctionEdge F I.inv) ≫ ho (plusComparisonComponent J F) =
      ho (plusUnitAt J F) :=
    HomotopyCategory.homMk_comp_homMk (evalFunctionEdge_compStruct F (Edge.compStruct I.inv _))
  have e₂ : ho (evalFunctionEdge F (plusComparisonFunctionEdge J)) ≫
      ho (evalFunctionEdge F I.inv) = ho (evalFunctionEdge F (Edge.id _)) :=
    HomotopyCategory.homMk_comp_homMk (evalFunctionEdge_compStruct F I.homInvId)
  rw [← e₁, ← Category.assoc, e₂, evalFunctionEdge_id, HomotopyCategory.homMk_id,
    Category.id_comp]


/-- The comparison `α_F : s^*(π_* e^* F) ⟶ F` at a presheaf `F` (`maximalCoverComparison`), an
equivalence in the homotopy category (`maximalCoverComparison_isIso`). -/
def comparisonEdge (F : (presheaves C) _⦋0⦌) :
    Edge ((maximalCoverPresheaf J).app (op ⦋0⦌) F) F :=
  Edge.ofSimplicialObjectHomotopy (maximalCoverComparison J).toSimplicialObjectHomotopy F

private theorem comparisonEdge_eq (F : (presheaves C) _⦋0⦌) :
    comparisonEdge J F = evalFunctionEdge F (plusComparisonFunctionEdge J) :=
  (evalFunctionEdge_homotopy _ _).symm

private theorem isIso_comparisonEdge (F : (presheaves C) _⦋0⦌) :
    IsIso (ho (comparisonEdge J F)) := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [comparisonEdge_eq]
  exact evalFunctionEdge_isIso _ _ (plusComparison_isIso J)

private theorem comparisonEdge_plusUnitAt (F : (presheaves C) _⦋0⦌) :
    ho (comparisonEdge J F) ≫ ho (plusUnitAt J F) = ho (plusComparisonComponent J F) := by
  rw [comparisonEdge_eq]
  exact plusUnitAt_triangle J F

/-- **Local lifting of the canonical point along an edge `e : U ⟶ j(c)`.** Write `H = π_* e^*`
for the presheaf on `Cov(C)` in the plus construction `F† = ρ_! H F` (HTT Construction 6.2.2.9),
`s(c)` for the maximal cover of `c`, and `α : s^* H(j(c)) ⟶ j(c)` for the comparison
(`maximalCoverComparison`), so that `H(j(c))(s(c)) = (s^* H(j(c)))(c)`. The condition: every
component `a` of `H(j(c))(s(c))` lying over the identity of `c` (that is, `α(a)` is the component
of `id_c`) restricts, along the edge `ε : (c, T) ⟶ s(c)` of some covering sieve `T` on `c`, into
the image of `H(e) : H(U)(c, T) ⟶ H(j(c))(c, T)` on components.

Only the components over the identity are tested, not every Yoneda corepresentation. -/
def PointLiftsAlong (c : C _⦋0⦌) {U : (presheaves C) _⦋0⦌}
    (e : Edge U (printedYonedaVertex c)) : Prop :=
  ∀ a : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
      (printedYonedaVertex c)) ((maximalCoverSection J).app (op ⦋0⦌) c)).obj,
    mapπ₀ (kanValueMap (comparisonEdge J (printedYonedaVertex c)) c).hom
        (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (maximalCoverSection J)
          ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
            (printedYonedaVertex c)) c).symm) a) = yonedaPoint c →
    ∃ (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
      (q : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) U)
        (coverVertex J c T)).obj),
      mapπ₀ (kanValueMap (e.map (sourceRestriction J ≫ projectionRightExtension J))
        (coverVertex J c T)).hom q =
        mapπ₀ (kanRestriction ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
          (printedYonedaVertex c)) (coverEdge J c T)).hom a

/-- **The local lifting condition for all covering sieves**: `PointLiftsAlong` holds for the
covering monomorphism `U_R ⟶ j(c)` of every covering sieve `R` on every `c`. -/
def CoverPointLifts : Prop :=
  ∀ (c : C _⦋0⦌) (R : ObjectSieve c), R ∈ J.sieves c →
    PointLiftsAlong J c ((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R))

/-- The plus unit at `j(c)` on components: its Yoneda class is the image under the restricted unit
`s^*(η)` of a component of `s^* H(j(c))(c)` lying over the identity. -/
private theorem exists_yonedaClass_plusUnitAt (c : C _⦋0⦌) :
    ∃ x : π₀ (kanValue ((maximalCoverPresheaf J).app (op ⦋0⦌) (printedYonedaVertex c)) c).obj,
      mapπ₀ (kanValueMap (comparisonEdge J (printedYonedaVertex c)) c).hom x = yonedaPoint c ∧
      yonedaClass (ho (plusUnitAt J (printedYonedaVertex c))) =
        mapπ₀ (kanValueMap (plusComparisonComponent J (printedYonedaVertex c)) c).hom x := by
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hiso := isIso_comparisonEdge J (printedYonedaVertex c)
  obtain ⟨β, hβ⟩ : ∃ β : Edge (printedYonedaVertex c)
      ((maximalCoverPresheaf J).app (op ⦋0⦌) (printedYonedaVertex c)),
      ho β = inv (ho (comparisonEdge J (printedYonedaVertex c))) :=
    exists_edge_of_homotopyCategory_hom (inv (ho (comparisonEdge J (printedYonedaVertex c))))
  have hβα : ho β ≫ ho (comparisonEdge J (printedYonedaVertex c)) =
      ho (Edge.id (printedYonedaVertex c)) := by
    rw [hβ]
    exact (@IsIso.inv_hom_id _ _ _ _ _ hiso).trans (HomotopyCategory.homMk_id _).symm
  have hu : ho β ≫ ho (plusComparisonComponent J (printedYonedaVertex c)) =
      ho (plusUnitAt J (printedYonedaVertex c)) := by
    refine ((congrArg (ho β ≫ ·) (comparisonEdge_plusUnitAt J (printedYonedaVertex c))).symm.trans
      ((Category.assoc _ _ _).symm.trans ?_))
    refine (congrArg (· ≫ ho (plusUnitAt J (printedYonedaVertex c))) hβα).trans ?_
    exact (congrArg (· ≫ ho (plusUnitAt J (printedYonedaVertex c)))
      (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  refine ⟨yonedaClass (ho β), ?_, ?_⟩
  · exact (congrArg _ (yonedaClass_homMk β)).trans ((mapπ₀_kanValueMap_comp hβα c _).trans
      (mapπ₀_kanValueMap_id _ _ _))
  · exact (congrArg yonedaClass hu).symm.trans (yonedaClass_comp _ _)

omit [C.Quasicategory] in
private theorem valueEdge_edge {A : SSet.{u}} {F' F : (presheaves A) _⦋0⦌} (p : Edge F' F)
    (x : A _⦋0⦌) : (valueEdge p x).edge = (ev x).app (op ⦋1⦌) p.edge :=
  rfl

/-- The comparison component is the restricted unit `s^*(η)`, edgewise. -/
private theorem valueEdge_plusComparisonComponent (F : (presheaves C) _⦋0⦌) (c : C _⦋0⦌) :
    (valueEdge (plusComparisonComponent J F) c).edge =
      (valueEdge ((forgetAdjunctionUnit J).val.component ((sourceRestriction J ≫
        projectionRightExtension J).app (op ⦋0⦌) F)) ((maximalCoverSection J).app (op ⦋0⦌) c)).edge := by
  rw [valueEdge_edge, valueEdge_edge, plusComparisonComponent_edge, Edge.map_edge,
    ← restrict_ev (maximalCoverSection J) c]
  rfl

/-- The image under `ρ^* ρ_!` of `H(e)`, at `y`, is `e†` at `ρ(y)`, edgewise. -/
private theorem valueEdge_map_forget {U X : (presheaves C) _⦋0⦌} (e : Edge U X)
    (y : (covInfinityCat J) _⦋0⦌) :
    (valueEdge ((e.map (sourceRestriction J ≫ projectionRightExtension J)).map
      (forgetLeftExtension J ≫ forgetRestriction J)) y).edge =
      (valueEdge (e.map (plus J)) ((covForget J).app (op ⦋0⦌) y)).edge := by
  rw [valueEdge_edge, valueEdge_edge, Edge.map_edge, Edge.map_edge, Edge.map_edge,
    ← restrict_ev (covForget J) y]
  rfl

private theorem value_plus (c : C _⦋0⦌) (F : (presheaves C) _⦋0⦌) :
    (vertexEquiv C ((plus J).app (op ⦋0⦌) F)).app (op ⦋0⦌) (printedYonedaEvaluationVertex c) =
      (vertexEquiv (covInfinityCat J) ((forgetLeftExtension J ≫ forgetRestriction J).app (op ⦋0⦌)
        ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F))).app (op ⦋0⦌)
          (printedYonedaEvaluationVertex ((maximalCoverSection J).app (op ⦋0⦌) c)) := by
  have hRs := congrArg (fun φ ↦ φ.app (op ⦋0⦌) ((forgetLeftExtension J).app (op ⦋0⦌)
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)))
    (forgetRestriction_maximalCoverSection J)
  exact (congrArg (fun Y ↦ (vertexEquiv C Y).app (op ⦋0⦌) (printedYonedaEvaluationVertex c))
    hRs).symm.trans (value_restrict (maximalCoverSection J) _ c)

omit [C.Quasicategory] in
/-- Transport of values of maps of presheaves along an equality of edges. -/
private theorem mapπ₀_kanValueMap_transport {A B : SSet.{u}} {F' F : (presheaves A) _⦋0⦌}
    {G' G : (presheaves B) _⦋0⦌} (p : Edge F' F) (x : A _⦋0⦌) (p' : Edge G' G) (x' : B _⦋0⦌)
    (hv : (vertexEquiv A F').app (op ⦋0⦌) (printedYonedaEvaluationVertex x) =
      (vertexEquiv B G').app (op ⦋0⦌) (printedYonedaEvaluationVertex x'))
    (hw : (vertexEquiv A F).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) =
      (vertexEquiv B G).app (op ⦋0⦌) (printedYonedaEvaluationVertex x'))
    (h : (valueEdge p x).edge = (valueEdge p' x').edge) (s : π₀ (kanValue F' x).obj) :
    cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hw) (mapπ₀ (kanValueMap p x).hom s) =
      mapπ₀ (kanValueMap p' x').hom (cast (congrArg (fun z ↦ π₀ (spaces.vertexEquiv z).obj) hv) s) :=
  mapπ₀_spacesHom_transport _ _ hv hw h s

private theorem exists_comp_eq_plusUnitAt (c : C _⦋0⦌) {U : (presheaves C) _⦋0⦌}
    (e : Edge U (printedYonedaVertex c)) (h : PointLiftsAlong J c e) :
    ∃ k, k ≫ ho (e.map (plus J)) = ho (plusUnitAt J (printedYonedaVertex c)) := by
  refine (exists_comp_eq_iff_yonedaClass_mem_range _ _).2 ?_
  obtain ⟨x, hx, hux⟩ := exists_yonedaClass_plusUnitAt J c
  obtain ⟨a', ha'⟩ : ∃ a', a' = cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj)
      (kanValue_restrict (maximalCoverSection J) ((sourceRestriction J ≫
        projectionRightExtension J).app (op ⦋0⦌) (printedYonedaVertex c)) c)) x := ⟨_, rfl⟩
  obtain ⟨T, q, hq⟩ := h a' (by
    rw [ha', cast_cast, cast_eq]
    exact hx)
  have hy := covForget_coverVertex J c T
  have hsc : (covForget J).app (op ⦋0⦌) ((maximalCoverSection J).app (op ⦋0⦌) c) = c :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) c) (maximalCoverSection_covForget J)
  -- the vertex `(c, T)` lies over `c`
  have hvU := (value_restrict (covForget J) ((forgetLeftExtension J).app (op ⦋0⦌)
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) U)) (coverVertex J c T)).trans
      (congrArg (fun z ↦ (vertexEquiv C ((forgetLeftExtension J).app (op ⦋0⦌)
        ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) U))).app (op ⦋0⦌)
          (printedYonedaEvaluationVertex z)) hy)
  have hvX := (value_restrict (covForget J) ((forgetLeftExtension J).app (op ⦋0⦌)
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) (printedYonedaVertex c)))
      (coverVertex J c T)).trans
      (congrArg (fun z ↦ (vertexEquiv C ((forgetLeftExtension J).app (op ⦋0⦌)
        ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
          (printedYonedaVertex c)))).app (op ⦋0⦌) (printedYonedaEvaluationVertex z)) hy)
  have hL := mapπ₀_kanValueMap_transport ((e.map (sourceRestriction J ≫
    projectionRightExtension J)).map (forgetLeftExtension J ≫ forgetRestriction J))
    (coverVertex J c T) (e.map (plus J)) c hvU hvX
    ((valueEdge_map_forget J e (coverVertex J c T)).trans (by rw [hy]))
    (mapπ₀ (kanValueMap ((forgetAdjunctionUnit J).val.component
      ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) U))
        (coverVertex J c T)).hom q)
  refine ⟨_, hL.symm.trans ?_⟩
  refine (congrArg (cast _) (mapπ₀_kanValueMap_square (forgetAdjunctionUnit_naturality J
    (e.map (sourceRestriction J ≫ projectionRightExtension J))) (coverVertex J c T) q).symm).trans ?_
  refine (congrArg (fun z ↦ cast _ (mapπ₀ (kanValueMap ((forgetAdjunctionUnit J).val.component
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) (printedYonedaVertex c)))
      (coverVertex J c T)).hom z)) hq).trans ?_
  refine (congrArg (cast _) (mapπ₀_kanRestriction_kanValueMap _ (coverEdge J c T) a').symm).trans ?_
  refine (mapπ₀_kanRestriction_restrict (covForget J) ((forgetLeftExtension J).app (op ⦋0⦌)
    ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) (printedYonedaVertex c)))
    (coverEdge J c T) (coverEdge_map_covForget J c T) hsc hy _).trans ?_
  have hT := mapπ₀_kanValueMap_transport (plusComparisonComponent J (printedYonedaVertex c)) c
    ((forgetAdjunctionUnit J).val.component ((sourceRestriction J ≫
      projectionRightExtension J).app (op ⦋0⦌) (printedYonedaVertex c)))
    ((maximalCoverSection J).app (op ⦋0⦌) c)
    (value_restrict (maximalCoverSection J)
      ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) (printedYonedaVertex c)) c)
    (value_plus J c (printedYonedaVertex c))
    (valueEdge_plusComparisonComponent J (printedYonedaVertex c) c) x
  rw [hux, ha']
  refine (congrArg (cast _) hT.symm).trans ?_
  exact (cast_cast _ _ _).trans (cast_eq _ _)

/-- **HTT Remark 6.2.2.15, reduced to a local lifting of the canonical point.** If the canonical
point of `H(j(c))(s(c))` lifts locally along every covering monomorphism (`CoverPointLifts`), then
the plus unit `u_{j(c)}` factors through `i†` for every covering monomorphism `i : U ⟶ j(c)`. -/
theorem plusUnitFactors_of_coverPointLifts (h : CoverPointLifts J) : PlusUnitFactors J := by
  rintro i ⟨c, R, hR, rfl⟩
  have key : ∀ {Y : (presheaves C) _⦋0⦌} (hY : Y = printedYonedaVertex c)
      {U : (presheaves C) _⦋0⦌} (e : Edge U Y), PointLiftsAlong J c (e.ofEq rfl hY) →
      ∃ x : Edge Y ((plus J).app (op ⦋0⦌) U),
        ho x ≫ ho (e.map (plus J)) = ho (plusUnitAt J Y) := by
    intro Y hY U e he
    subst hY
    let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
    obtain ⟨k, hk⟩ := exists_comp_eq_plusUnitAt J c e he
    obtain ⟨x, rfl⟩ := exists_edge_of_homotopyCategory_hom k
    exact ⟨x, hk⟩
  exact key (monoOfSieve_target R) (coveringEdge (monoOfSieve R)) (h c R hR)

/-! ### The pointwise formula for `π_*` on components -/

/-- **HTT Remark 6.2.2.10 on components at a covering sieve, compatible with `α` and `ε`.** For a
sieve `R` on `c` with covering monomorphism `i : U_R ⟶ j(c)` (`monoOfSieve R`), and `H = π_* e^*`:
there are a vertex `(c, T)` of `Cov(C)` over `c` and bijections
`Ψ_F : π₀ H(F)(c, T) ≃ [U_R, F]` onto homotopy classes of maps of presheaves, such that

- `Ψ` is natural in `F`: `Ψ_F(H(p)(q)) = p ∘ Ψ_{F'}(q)` for every edge `p : F' ⟶ F`;
- restriction along `ε : (c, T) ⟶ s(c)` corresponds to precomposition with `i`: for
  `a ∈ π₀ H(F)(s(c))`, `Ψ_F(ε^* a) = Ψ' ∘ i`, where `Ψ' : j(c) ⟶ F` is the Yoneda class of the
  component `α_F(a) ∈ π₀ F(c)` given by the comparison `α_F : s^* H(F) ⟶ F` (`comparisonEdge`).

Mathematically one takes `T = R`: then `H(F)(c, R) ≃ lim_R F ≃ Map(U_R, F)` by the pointwise
formula for `π_*` and the sieve-limit formula (`sieveRepresentableCone_isLimit`). -/
def SievePointwiseFormula (c : C _⦋0⦌) (R : ObjectSieve c) : Prop :=
  ∃ (T : CovCat.Fiber (infinityGrothendieckTopologyEquivHomotopy C J) (HomotopyCategory.mk c))
    (Ψ : ∀ F : (presheaves C) _⦋0⦌,
      π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)
        (coverVertex J c T)).obj →
      (HomotopyCategory.mk (X := presheaves C) (edgeSource (monoOfSieve R)) ⟶
        HomotopyCategory.mk F)),
    (∀ F, Function.Bijective (Ψ F)) ∧
    (∀ {F' F : (presheaves C) _⦋0⦌} (p : Edge F' F)
      (q : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F')
        (coverVertex J c T)).obj),
      Ψ F (mapπ₀ (kanValueMap (p.map (sourceRestriction J ≫ projectionRightExtension J))
        (coverVertex J c T)).hom q) = Ψ F' q ≫ ho p) ∧
    ∀ (F : (presheaves C) _⦋0⦌)
      (a : π₀ (kanValue ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F)
        ((maximalCoverSection J).app (op ⦋0⦌) c)).obj),
      Ψ F (mapπ₀ (kanRestriction ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌)
        F) (coverEdge J c T)).hom a) =
        ho ((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)) ≫
          (yonedaClassEquiv c F).symm (mapπ₀ (kanValueMap (comparisonEdge J F) c).hom
            (cast (congrArg (fun K : KanCat.{u} ↦ π₀ K.obj) (kanValue_restrict (maximalCoverSection J)
              ((sourceRestriction J ≫ projectionRightExtension J).app (op ⦋0⦌) F) c).symm) a))

/-- **The pointwise formula for all covering sieves**: `SievePointwiseFormula J c R` for every
covering sieve `R` on every `c`. -/
def PlusPointwiseFormula : Prop :=
  ∀ (c : C _⦋0⦌) (R : ObjectSieve c), R ∈ J.sieves c → SievePointwiseFormula J c R

/-- The Yoneda class of the identity of `j(c)` is the component of the identity of `c`. -/
theorem yonedaClassEquiv_symm_yonedaPoint (c : C _⦋0⦌) :
    (yonedaClassEquiv c (printedYonedaVertex c)).symm (yonedaPoint c) = 𝟙 _ := by
  refine (Equiv.symm_apply_eq _).2 ?_
  refine Eq.symm ((congrArg yonedaClass (HomotopyCategory.homMk_id _).symm).trans ?_)
  exact (yonedaClass_homMk (Edge.id _)).trans (mapπ₀_kanValueMap_id _ _ _)

/-- **Step 6 of the reduction.** The pointwise formula at a covering sieve `R` gives the local
lifting of the canonical point along `i : U_R ⟶ j(c)`: the lift is `Ψ⁻¹(id_{U_R})`. -/
theorem pointLiftsAlong_of_sievePointwiseFormula {c : C _⦋0⦌} {R : ObjectSieve c}
    (h : SievePointwiseFormula J c R) :
    PointLiftsAlong J c ((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)) := by
  intro a ha
  obtain ⟨T, Ψ, hbij, hnat, hres⟩ := h
  obtain ⟨q, hq⟩ := (hbij _).2 (𝟙 _)
  refine ⟨T, q, (hbij _).1 ?_⟩
  refine ((hnat _ q).trans ((congrArg (· ≫ _) hq).trans (Category.id_comp _))).trans ?_
  refine Eq.symm ((hres _ a).trans ?_)
  refine (congrArg (fun z ↦ ho ((coveringEdge (monoOfSieve R)).ofEq rfl (monoOfSieve_target R)) ≫
    (yonedaClassEquiv c (printedYonedaVertex c)).symm z) ha).trans ?_
  exact (congrArg (_ ≫ ·) (yonedaClassEquiv_symm_yonedaPoint c)).trans (Category.comp_id _)

/-- The pointwise formula for all covering sieves gives `CoverPointLifts J`. -/
theorem coverPointLifts_of_plusPointwiseFormula (h : PlusPointwiseFormula J) :
    CoverPointLifts J :=
  fun c R hR ↦ pointLiftsAlong_of_sievePointwiseFormula J (h c R hR)

/-- **HTT Remark 6.2.2.15, reduced to the pointwise formula for `π_*`.** If HTT Remark 6.2.2.10
holds on components at every covering sieve, compatibly with `α` and `ε`
(`PlusPointwiseFormula`), then the plus unit `u_{j(c)}` factors through `i†` for every covering
monomorphism `i : U ⟶ j(c)`. -/
theorem plusUnitFactors_of_plusPointwiseFormula (h : PlusPointwiseFormula J) :
    PlusUnitFactors J :=
  plusUnitFactors_of_coverPointLifts J (coverPointLifts_of_plusPointwiseFormula J h)

end Factorization

end CoveringSievePlus

end

end HigherToposTheory
