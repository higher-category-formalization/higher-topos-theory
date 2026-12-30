module

public import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.TwoCylinderCoherence
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.FunctorFamilies
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.SheavesOnDisjointFamilies
import all HigherToposTheory.Chapter6.YonedaPointClasses

/-!
# Invertibility of the representable base-change unit adjunct

This module proves that for every geometric morphism `f : GeometricMorphism.{u, u + 1} Q P`
and every counit `ε` realizing the adjunction `f̂^* ⊣ f̂_*` on `largeSheaves`, the adjunct
`representableUnitAdjunct f ε : smallToLargeSheaves P ≫ f̂^* ⟶ U₂(f^*) ≫ smallToLargeSheaves Q`
is an isomorphism in `Ho(Fun(U₂ P, largeSheaves Q))` (`isIso_representableUnitAdjunct`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification (homEdge homEdge_yoneda)
open HigherToposTheory.SiteSheaves (uliftEdge yonedaEdge)
open scoped Simplicial

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Generic 1-categorical Yoneda characterization of a natural family of equivalences. -/
private theorem exists_aut_of_nat_equiv_generic {Z : SSet.{u + 1}} [Z.Quasicategory]
    {L R : Z _⦋0⦌ → Type (u + 2)} (v : Z _⦋0⦌)
    (eL : ∀ w, (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) ≃ L w)
    (eR : ∀ w, (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) ≃ R w)
    (eM : ∀ w, L w ≃ R w)
    (hNat : ∀ {w' w : Z _⦋0⦌} (k : Z.Edge w' w)
      (φ ψ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
      eM w (eL w φ) = eR w ψ →
      eM w' (eL w' (SSet.HomotopyCategory.homMk k ≫ φ)) =
        eR w' (SSet.HomotopyCategory.homMk k ≫ ψ)) :
    ∃ a : SSet.HomotopyCategory.mk v ≅ SSet.HomotopyCategory.mk v,
      ∀ (w : Z _⦋0⦌) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
        eM w (eL w φ) = eR w (φ ≫ a.hom) := by
  let Φ (w : Z _⦋0⦌) :
      (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) ≃
        (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) :=
    (eL w).trans ((eM w).trans (eR w).symm)
  have hΦeq (w : Z _⦋0⦌) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) :
      eM w (eL w φ) = eR w (Φ w φ) :=
    ((eR w).apply_symm_apply _).symm
  have hΦnat : ∀ {w' w : Z _⦋0⦌} (k : Z.Edge w' w)
      (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
      Φ w' (SSet.HomotopyCategory.homMk k ≫ φ) = SSet.HomotopyCategory.homMk k ≫ Φ w φ := by
    intro w' w k φ
    apply (eR w').injective
    rw [← hΦeq w']
    exact hNat k φ (Φ w φ) (hΦeq w φ)
  have hFormula : ∀ (w : Z _⦋0⦌) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
      Φ w φ = φ ≫ Φ v (𝟙 _) := by
    intro w φ
    obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom φ
    change Z.Edge w v at k
    rw [← hk]
    simpa only [Category.comp_id] using hΦnat k (𝟙 _)
  have hFormulaInv : ∀ (w : Z _⦋0⦌) (ψ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
      (Φ w).symm ψ = ψ ≫ (Φ v).symm (𝟙 _) := by
    intro w ψ
    apply (Φ w).injective
    rw [Equiv.apply_symm_apply, hFormula, Category.assoc, ← hFormula, Equiv.apply_symm_apply,
      Category.comp_id]
  refine ⟨{ hom := Φ v (𝟙 _)
            inv := (Φ v).symm (𝟙 _)
            hom_inv_id := by
              have h := hFormulaInv v (Φ v (𝟙 _))
              rw [Equiv.symm_apply_apply] at h
              exact h.symm
            inv_hom_id := by
              have h := hFormula v ((Φ v).symm (𝟙 _))
              rw [Equiv.apply_symm_apply] at h
              exact h.symm }, fun w φ ↦ ?_⟩
  rw [hΦeq w φ, hFormula w φ]

private def twoVarSmallToLargeEquiv {Z : SSet.{u + 1}} [Z.Quasicategory] (v w : Z _⦋0⦌) :
    (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) ≃
      spacesπ₀.obj (SSet.HomotopyCategory.mk
        ((twoVarUncurry (smallToLargeSheaves.{u} Z)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v)))) :=
  (hoEquivRS Z w v).trans
    ((Equiv.cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
        (kanValue_smallToLargeSheaves v w).symm)).trans
      (twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w (ULift.up v)))

private theorem twoVarSmallToLargeEquiv_apply {Z : SSet.{u + 1}} [Z.Quasicategory]
    (v w : Z _⦋0⦌) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) :
    twoVarSmallToLargeEquiv v w φ =
      twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w (ULift.up v)
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (kanValue_smallToLargeSheaves v w).symm)
          (hoEquivRS Z w v φ)) :=
  rfl

private def mapDiagULiftEquiv {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory] (v w : Z _⦋0⦌) :
    (SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) ≃
      spacesπ₀.obj (SSet.HomotopyCategory.mk
        ((mappingSpaceDiagram
            (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))
            (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))).app
          (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v)))) :=
  (hoULiftHomEquiv Z w v).trans
    ((hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)).trans
      (mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)))

private theorem mapDiagULiftEquiv_apply {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory]
    (v w : Z _⦋0⦌) (ψ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v) :
    mapDiagULiftEquiv v w ψ =
      mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
        (hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
          (hoULiftHomEquiv Z w v ψ)) :=
  rfl

private def printedYonedaLiftPi0Equiv {Z : SSet.{u + 1}} [Z.Quasicategory] (v w : Z _⦋0⦌) :
    spacesπ₀.obj (SSet.HomotopyCategory.mk
        ((twoVarUncurry (smallToLargeSheaves.{u} Z)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v)))) ≃
      spacesπ₀.obj (SSet.HomotopyCategory.mk
        ((mappingSpaceDiagram
            (fst ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))
            (snd ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).op ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z))).app
          (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v)))) :=
  (evalNatTransPi0Iso (printedYonedaLiftIso Z)
    (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v))).toEquiv

private theorem printedYonedaLiftPi0Equiv_apply {Z : SSet.{u + 1}} [Z.Quasicategory]
    (v w : Z _⦋0⦌)
    (x : spacesπ₀.obj (SSet.HomotopyCategory.mk
        ((twoVarUncurry (smallToLargeSheaves.{u} Z)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v))))) :
    printedYonedaLiftPi0Equiv v w x =
      spacesπ₀.map (evalNatTrans (printedYonedaLiftIso Z).hom
        (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v))) x :=
  evalNatTransPi0Iso_toEquiv_apply (printedYonedaLiftIso Z) _ x

private theorem printedYonedaLiftPi0Equiv_nat {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory] (v : Z _⦋0⦌)
    {w' w : Z _⦋0⦌} (k : Z.Edge w' w)
    (φ ψ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v)
    (hψ : printedYonedaLiftPi0Equiv v w (twoVarSmallToLargeEquiv v w φ) =
      mapDiagULiftEquiv v w ψ) :
    printedYonedaLiftPi0Equiv v w'
        (twoVarSmallToLargeEquiv v w' (SSet.HomotopyCategory.homMk k ≫ φ)) =
      mapDiagULiftEquiv v w' (SSet.HomotopyCategory.homMk k ≫ ψ) := by
  rw [printedYonedaLiftPi0Equiv_apply, twoVarSmallToLargeEquiv_apply,
    mapDiagULiftEquiv_apply] at hψ ⊢
  exact printedYonedaLiftIso_nat_pi0 v k φ ψ hψ

private theorem exists_aut_printedYonedaLiftIso_pi0_core {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory] (v : Z _⦋0⦌) :
    ∃ a : SSet.HomotopyCategory.mk v ≅ SSet.HomotopyCategory.mk v,
      ∀ (w : Z _⦋0⦌) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
        printedYonedaLiftPi0Equiv v w (twoVarSmallToLargeEquiv v w φ) =
          mapDiagULiftEquiv v w (φ ≫ a.hom) :=
  exists_aut_of_nat_equiv_generic v
    (twoVarSmallToLargeEquiv v)
    (mapDiagULiftEquiv v)
    (printedYonedaLiftPi0Equiv v)
    (fun k φ ψ hψ ↦ printedYonedaLiftPi0Equiv_nat v k φ ψ hψ)

/-- **1-categorical Yoneda characterization of `printedYonedaLiftIso Z` on `π₀`.**
For every quasicategory `Z : SSet.{u + 1}` and vertex `v : Z _⦋0⦌`, there is a fixed
automorphism `a : mk v ≅ mk v` in `Ho(Z)` such that `printedYonedaLiftIso Z` evaluated at
`(op (ULift.up w), ULift.up v)` sends `hoEquivRS Z w v φ` to
`hoEquivRS (U₂ Z) (ULift.up w) (ULift.up v) (hoULiftHomEquiv Z w v (φ ≫ a.hom))`. -/
private theorem exists_aut_printedYonedaLiftIso_pi0 {Z : SSet.{u + 1}} [Z.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Quasicategory] (v : Z _⦋0⦌) :
    ∃ a : SSet.HomotopyCategory.mk v ≅ SSet.HomotopyCategory.mk v,
      ∀ (w : Z _⦋0⦌) (φ : SSet.HomotopyCategory.mk w ⟶ SSet.HomotopyCategory.mk v),
        spacesπ₀.map (evalNatTrans (printedYonedaLiftIso Z).hom
            (ULift.up (SSet.opObjEquiv.symm (ULift.up w), ULift.up v)))
          (twoVarPi0Equiv (smallToLargeSheaves.{u} Z) w (ULift.up v)
            (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
                (kanValue_smallToLargeSheaves v w).symm)
              (hoEquivRS Z w v φ))) =
        mapDiagPi0Equiv (A := (SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
          (hoEquivRS ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z) (ULift.up w) (ULift.up v)
            (hoULiftHomEquiv Z w v (φ ≫ a.hom))) := by
  obtain ⟨a, ha⟩ := exists_aut_printedYonedaLiftIso_pi0_core v
  refine ⟨a, fun w φ ↦ ?_⟩
  have h := ha w φ
  rwa [printedYonedaLiftPi0Equiv_apply, twoVarSmallToLargeEquiv_apply,
    mapDiagULiftEquiv_apply] at h

/-! ### Part B: Invertibility of `representableUnitAdjunct f ε` -/

/-- `hoEquivRS P v v (𝟙 _)` agrees with `presheaves.yonedaPoint v`. -/
private theorem yonedaPoint_eq_hoEquivRS_id {P : SSet.{u + 1}} [P.Quasicategory] (v : P _⦋0⦌) :
    cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
        (kanValue_smallToLargeSheaves v v).symm)
      (hoEquivRS P v v (𝟙 _)) =
    cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
        (congrArg (fun F ↦ presheaves.kanValue F v) (smallToLargeSheaves_app_val v).symm))
      (presheaves.yonedaPoint v) := by
  dsimp only [presheaves.yonedaPoint, presheaves.pointClass]
  rw [cast_cast]
  congr 1
  have hId : (𝟙 (SSet.HomotopyCategory.mk v) : _) = SSet.HomotopyCategory.homMk (Edge.id v) :=
    (SSet.HomotopyCategory.homMk_id v).symm
  rw [hId, hoEquivRS_homMk P (Edge.id v)]
  have h1 := presheaves.mapπ₀_kanValueMap_pointClass (Edge.id v)
  have h2 : presheaves.yonedaClass (SSet.HomotopyCategory.homMk (yonedaEdge (Edge.id v))) =
      presheaves.yonedaPoint v := by
    have hy : SSet.HomotopyCategory.homMk (yonedaEdge (Edge.id v)) =
        𝟙 (SSet.HomotopyCategory.mk (X := presheaves P) (printedYonedaVertex v)) := by
      rw [SiteSheaves.yonedaEdge_id, SSet.HomotopyCategory.homMk_id]
    rw [hy, presheaves.yonedaClass, CategoryTheory.Functor.map_id]
    exact ConcreteCategory.congr_hom (presheaves.valueIso _ v).inv_hom_id _
  rw [presheaves.yonedaClass_homMk] at h2
  dsimp only [presheaves.yonedaPoint] at h2
  rw [h1] at h2
  have h3 := congrArg (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
      (presheaves.kanValue_yoneda v v))) h2
  dsimp only [presheaves.pointClass] at h3
  simpa only [cast_cast, cast_eq] using h3

/-- Congruence for `spacesπ₀.map (evalNatTrans m pt)` without unfolding `F` or `G`. -/
private theorem spacesπ₀_evalNatTrans_congr {A : SSet.{u + 3}} {F G : A ⟶ spaces.{u + 2}}
    {m₁ m₂ : functorHomotopyObj F ⟶ functorHomotopyObj G} (hm : m₁ = m₂) (pt : A _⦋0⦌)
    (x : spacesπ₀.obj (SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) pt))) :
    spacesπ₀.map (evalNatTrans m₁ pt) x = spacesπ₀.map (evalNatTrans m₂ pt) x := by
  subst hm; rfl

/-- Helper: `spacesπ₀.map (eqToHom _)` equals `cast`. -/
private theorem spacesπ₀_map_eqToHom {x y : spaces.{u + 2} _⦋0⦌} (h : x = y)
    (t : spacesπ₀.obj (SSet.HomotopyCategory.mk x)) :
    spacesπ₀.map (eqToHom (congrArg SSet.HomotopyCategory.mk h)) t =
      cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) h) t := by
  subst h; simp

/-- Naturality of `hoULiftHomEquiv` with respect to a simplicial map `g : P ⟶ Q`. -/
private theorem hoULiftHomEquiv_map {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj P).Quasicategory]
    [((SSet.uliftFunctor.{u + 2, u + 1}).obj Q).Quasicategory]
    (g : P ⟶ Q) {x y : P _⦋0⦌}
    (φ : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    (SSet.mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map g)).map
        (hoULiftHomEquiv P x y φ) =
      hoULiftHomEquiv Q (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) y)
        ((SSet.mapHomotopyCategory g).map φ) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
  rw [hoULiftHomEquiv_homMk, SSet.mapHomotopyCategory_map_homMk,
    SSet.mapHomotopyCategory_map_homMk, hoULiftHomEquiv_homMk]
  congr 1

private theorem app_eq_of_comp_eq {A B C : SSet.{v}} {g : A ⟶ B} {F : B ⟶ C} {G : A ⟶ C}
    (hComp : g ≫ F = G) {x : A _⦋0⦌} {y : B _⦋0⦌} (hxy : g.app (op ⦋0⦌) x = y) :
    F.app (op ⦋0⦌) y = G.app (op ⦋0⦌) x := by
  subst hxy
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hComp (op ⦋0⦌)) x

/-- Generic `spacesπ₀` evaluation of a triple composition ending in a left-whiskered iso inverse. -/
private theorem spacesπ₀_evalNatTrans_triple_whisker_inv {K₁ K₂ : SSet.{u + 3}}
    {F₁ F₂ F₃ F₄ : K₁ ⟶ spaces.{u + 2}} {G₁ G₂ : K₂ ⟶ spaces.{u + 2}}
    (g : K₁ ⟶ K₂) (h1 : g ≫ G₁ = F₃) (h2 : g ≫ G₂ = F₄)
    (α : functorHomotopyObj F₁ ⟶ functorHomotopyObj F₂)
    (β : functorHomotopyObj F₂ ⟶ functorHomotopyObj F₃)
    (e : functorHomotopyObj G₂ ≅ functorHomotopyObj G₁)
    {pt : K₁ _⦋0⦌} {ptQ : K₂ _⦋0⦌} (hPt : g.app (op ⦋0⦌) pt = ptQ)
    (hApp1 : G₁.app (op ⦋0⦌) ptQ = F₃.app (op ⦋0⦌) pt)
    (hApp : G₂.app (op ⦋0⦌) ptQ = F₄.app (op ⦋0⦌) pt)
    (a : spacesπ₀.obj (SSet.HomotopyCategory.mk (F₁.app (op ⦋0⦌) pt)))
    (b : spacesπ₀.obj (SSet.HomotopyCategory.mk (F₂.app (op ⦋0⦌) pt)))
    (c : spacesπ₀.obj (SSet.HomotopyCategory.mk (G₁.app (op ⦋0⦌) ptQ)))
    (d : spacesπ₀.obj (SSet.HomotopyCategory.mk (G₂.app (op ⦋0⦌) ptQ)))
    (hα : spacesπ₀.map (evalNatTrans α pt) a = b)
    (hβ : spacesπ₀.map (evalNatTrans β pt) b =
      cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hApp1) c)
    (he : spacesπ₀.map (evalNatTrans e.hom ptQ) d = c) :
    spacesπ₀.map (evalNatTrans (α ≫ β ≫ natTransWhiskerLeft g h1 h2 e.inv) pt) a =
      cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hApp) d := by
  subst h1 h2 hPt
  have hInv : spacesπ₀.map (evalNatTrans e.inv (g.app (op ⦋0⦌) pt)) c = d := by
    rw [← he]
    have hComp := congrArg spacesπ₀.map (evalNatTrans_comp e.hom e.inv (g.app (op ⦋0⦌) pt))
    rw [Iso.hom_inv_id, evalNatTrans_id, Functor.map_comp, CategoryTheory.Functor.map_id] at hComp
    exact (ConcreteCategory.congr_hom hComp d).symm
  rw [evalNatTrans_comp, evalNatTrans_comp, evalNatTrans_natTransWhiskerLeft,
    eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    Functor.map_comp, Functor.map_comp]
  change spacesπ₀.map (evalNatTrans e.inv (g.app (op ⦋0⦌) pt))
    (spacesπ₀.map (evalNatTrans β pt) (spacesπ₀.map (evalNatTrans α pt) a)) = _
  rw [hα, hβ]
  exact hInv

/-- Helper: RHS evaluation of `twoVarHoFunctor (representableUnitNatTrans f)` at `(v, v)`. -/
private theorem representableUnitNatTrans_twoVar_rhs
    {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) (v : P _⦋0⦌) :
    let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
    have : (U₂.obj P).Quasicategory := (quasicategory_ulift_iff P).2 inferInstance
    have : (U₂.obj Q).Quasicategory := (quasicategory_ulift_iff Q).2 inferInstance
    ∃ γ : Q.Edge (f.inverseImage.app (op ⦋0⦌) v) (f.inverseImage.app (op ⦋0⦌) v),
      IsIso (SSet.HomotopyCategory.homMk γ) ∧
      ∃ hApp : (twoVarUncurry (smallToLargeSheaves.{u} Q)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up (f.inverseImage.app (op ⦋0⦌) v)),
            ULift.up (f.inverseImage.app (op ⦋0⦌) v))) =
        (twoVarUncurry (U₂.map f.inverseImage ≫
          smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)),
      spacesπ₀.map (evalNatTrans
          ((printedYonedaLiftIso P).hom ≫
            natTransHom (twoVarActionHomotopy (U₂.map f.inverseImage)) ≫
            natTransWhiskerLeft
              ((SSet.uliftFunctor.{u + 3, u + 2}).map
                (SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage))
              (by rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd])
              (by
                rw [← Category.assoc (U₂.map f.inverseImage),
                  twoVarUncurry_comp_largeDirectImage,
                  twoVarUncurry_precomp (U₂.map f.inverseImage),
                  ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc,
                  ← MonoidalCategory.tensorHom_def])
              (printedYonedaLiftIso Q).inv)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)))
        (twoVarPi0Equiv (smallToLargeSheaves.{u} P) v (ULift.up v)
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (kanValue_smallToLargeSheaves v v).symm)
            (hoEquivRS P v v (𝟙 _)))) =
      cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hApp)
        (twoVarPi0Equiv (smallToLargeSheaves.{u} Q) (f.inverseImage.app (op ⦋0⦌) v)
          (ULift.up (f.inverseImage.app (op ⦋0⦌) v))
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (kanValue_smallToLargeSheaves (f.inverseImage.app (op ⦋0⦌) v)
                (f.inverseImage.app (op ⦋0⦌) v)).symm)
            (hoEquivRS Q (f.inverseImage.app (op ⦋0⦌) v) (f.inverseImage.app (op ⦋0⦌) v)
              (SSet.HomotopyCategory.homMk γ)))) := by
  intro U₂ _ _
  obtain ⟨aP, haP⟩ := exists_aut_printedYonedaLiftIso_pi0 (Z := P) v
  obtain ⟨aQ, haQ⟩ := exists_aut_printedYonedaLiftIso_pi0 (Z := Q) (f.inverseImage.app (op ⦋0⦌) v)
  let γHom : SSet.HomotopyCategory.mk (f.inverseImage.app (op ⦋0⦌) v) ⟶
      SSet.HomotopyCategory.mk (f.inverseImage.app (op ⦋0⦌) v) :=
    (SSet.mapHomotopyCategory f.inverseImage).map aP.hom ≫ aQ.inv
  have hIsoγ : IsIso γHom := by dsimp only [γHom]; infer_instance
  obtain ⟨γ, hγ⟩ := exists_edge_of_homotopyCategory_hom γHom
  let pt : ((SSet.uliftFunctor.{u + 3, u + 2}).obj ((U₂.obj P).op ⊗ U₂.obj P)) _⦋0⦌ :=
    ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)
  let ptQ : ((SSet.uliftFunctor.{u + 3, u + 2}).obj ((U₂.obj Q).op ⊗ U₂.obj Q)) _⦋0⦌ :=
    ULift.up (SSet.opObjEquiv.symm (ULift.up (f.inverseImage.app (op ⦋0⦌) v)),
      ULift.up (f.inverseImage.app (op ⦋0⦌) v))
  have hPtEq : ((SSet.uliftFunctor.{u + 3, u + 2}).map
      (SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage)).app (op ⦋0⦌) pt = ptQ := by
    apply ULift.ext; apply Prod.ext
    · apply SSet.opObjEquiv.injective; rfl
    · rfl
  have hTwoVarEq : (SSet.uliftFunctor.{u + 3, u + 2}).map
      (SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage) ≫
        twoVarUncurry (smallToLargeSheaves.{u} Q) =
      twoVarUncurry (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫
        largeDirectImage.{u} f) := by
    rw [← Category.assoc (U₂.map f.inverseImage), twoVarUncurry_comp_largeDirectImage,
      twoVarUncurry_precomp (U₂.map f.inverseImage),
      ← (SSet.uliftFunctor.{u + 3, u + 2}).map_comp_assoc, ← MonoidalCategory.tensorHom_def]
  have hApp : (twoVarUncurry (smallToLargeSheaves.{u} Q)).app (op ⦋0⦌) ptQ =
      (twoVarUncurry (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫
        largeDirectImage.{u} f)).app (op ⦋0⦌) pt :=
    app_eq_of_comp_eq hTwoVarEq hPtEq
  refine ⟨γ, hγ.symm ▸ hIsoγ, hApp, ?_⟩
  have h1 := haP v (𝟙 _)
  rw [Category.id_comp] at h1
  have hMapU := hoULiftHomEquiv_map f.inverseImage aP.hom
  have h2 := actionHom_evalNatTrans_pi0 (U₂.map f.inverseImage) (ULift.up v) (ULift.up v)
    (hoULiftHomEquiv P v v aP.hom)
  rw [hMapU] at h2
  have hγaQ : γHom ≫ aQ.hom = (SSet.mapHomotopyCategory f.inverseImage).map aP.hom := by
    dsimp only [γHom]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hQ := haQ (f.inverseImage.app (op ⦋0⦌) v) γHom
  rw [hγaQ, ← hγ] at hQ
  have h1Eq : (SSet.uliftFunctor.{u + 3, u + 2}).map
      (SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage) ≫
        mappingSpaceDiagram (fst (U₂.obj Q).op (U₂.obj Q)) (snd (U₂.obj Q).op (U₂.obj Q)) =
      mappingSpaceDiagram (fst (U₂.obj P).op (U₂.obj P) ≫ SSet.opFunctor.map (U₂.map f.inverseImage))
        (snd (U₂.obj P).op (U₂.obj P) ≫ U₂.map f.inverseImage) := by
    rw [map_mappingSpaceDiagram, tensorHom_fst, tensorHom_snd]
  have hApp1 : (mappingSpaceDiagram (fst (U₂.obj Q).op (U₂.obj Q))
        (snd (U₂.obj Q).op (U₂.obj Q))).app (op ⦋0⦌) ptQ =
      (mappingSpaceDiagram (fst (U₂.obj P).op (U₂.obj P) ≫ SSet.opFunctor.map (U₂.map f.inverseImage))
        (snd (U₂.obj P).op (U₂.obj P) ≫ U₂.map f.inverseImage)).app (op ⦋0⦌) pt :=
    app_eq_of_comp_eq h1Eq hPtEq
  exact spacesπ₀_evalNatTrans_triple_whisker_inv
    ((SSet.uliftFunctor.{u + 3, u + 2}).map
      (SSet.opFunctor.map (U₂.map f.inverseImage) ⊗ₘ U₂.map f.inverseImage))
    h1Eq hTwoVarEq
    (printedYonedaLiftIso P).hom
    (natTransHom (twoVarActionHomotopy (U₂.map f.inverseImage)))
    (printedYonedaLiftIso Q)
    hPtEq hApp1 hApp _ _ _ _ h1 h2 hQ

/-- First half of evaluating `twoVarHoFunctor (representableUnitNatTrans f)` at `(v, v)`. -/
private theorem representableUnitNatTrans_twoVar_step1
    {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) (v : P _⦋0⦌) :
    ∃ γ : Q.Edge (f.inverseImage.app (op ⦋0⦌) v) (f.inverseImage.app (op ⦋0⦌) v),
      IsIso (SSet.HomotopyCategory.homMk γ) ∧
      ∃ hApp : (twoVarUncurry (smallToLargeSheaves.{u} Q)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up (f.inverseImage.app (op ⦋0⦌) v)),
            ULift.up (f.inverseImage.app (op ⦋0⦌) v))) =
        (twoVarUncurry ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
          smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f)).app (op ⦋0⦌)
          (ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)),
      spacesπ₀.map (evalNatTrans (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
          (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
            (representableUnitNatTrans f) ≫
          eqToHom (twoVarHoFunctor_obj ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
            smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f)))
          (ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)))
        (twoVarPi0Equiv (smallToLargeSheaves.{u} P) v (ULift.up v)
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (kanValue_smallToLargeSheaves v v).symm)
            (hoEquivRS P v v (𝟙 _)))) =
      cast (congrArg (fun z ↦ spacesπ₀.obj (SSet.HomotopyCategory.mk z)) hApp)
        (twoVarPi0Equiv (smallToLargeSheaves.{u} Q) (f.inverseImage.app (op ⦋0⦌) v)
          (ULift.up (f.inverseImage.app (op ⦋0⦌) v))
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (kanValue_smallToLargeSheaves (f.inverseImage.app (op ⦋0⦌) v)
                (f.inverseImage.app (op ⦋0⦌) v)).symm)
            (hoEquivRS Q (f.inverseImage.app (op ⦋0⦌) v) (f.inverseImage.app (op ⦋0⦌) v)
              (SSet.HomotopyCategory.homMk γ)))) := by
  obtain ⟨γ, hIsoγ, hApp, hRhs⟩ := representableUnitNatTrans_twoVar_rhs f v
  exact ⟨γ, hIsoγ, hApp,
    (spacesπ₀_evalNatTrans_congr (twoVarHoFunctor_map_representableUnitNatTrans_eq f)
      (ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)) _).trans hRhs⟩

/-- Evaluation of `twoVarHoFunctor` applied to `representableUnitNatTrans f` at `(v, v)`. -/
private theorem representableUnitNatTrans_twoVar_pi0
    {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) (v : P _⦋0⦌) :
    ∃ γ : Q.Edge (f.inverseImage.app (op ⦋0⦌) v) (f.inverseImage.app (op ⦋0⦌) v),
      IsIso (SSet.HomotopyCategory.homMk γ) ∧
      spacesπ₀.map (evalNatTrans (eqToHom (twoVarHoFunctor_obj (smallToLargeSheaves.{u} P)).symm ≫
          (twoVarHoFunctor ((SSet.uliftFunctor.{u + 2, u + 1}).obj P) P).map
            (representableUnitNatTrans f) ≫
          eqToHom (twoVarHoFunctor_obj ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
            smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f)))
          (ULift.up (SSet.opObjEquiv.symm (ULift.up v), ULift.up v)))
        (twoVarPi0Equiv (smallToLargeSheaves.{u} P) v (ULift.up v)
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (kanValue_smallToLargeSheaves v v).symm)
            (hoEquivRS P v v (𝟙 _)))) =
      twoVarPi0Equiv ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
          smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f) v (ULift.up v)
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            ((kanValue_largeDirectImage_app f
                ((smallToLargeSheaves.{u} Q).app (op ⦋0⦌)
                  (ULift.up (f.inverseImage.app (op ⦋0⦌) v))) v).trans
              (congrArg (fun F ↦ presheaves.kanValue F (f.inverseImage.app (op ⦋0⦌) v))
                (smallToLargeSheaves_app_val (f.inverseImage.app (op ⦋0⦌) v)))).symm)
          (presheaves.pointClass (SSet.unitHomEquiv _ (singularEdgePoint γ)))) := by
  let U₂ := SSet.uliftFunctor.{u + 2, u + 1}
  obtain ⟨γ, hIsoγ, hApp, hStep1⟩ := representableUnitNatTrans_twoVar_step1 f v
  refine ⟨γ, hIsoγ, hStep1.trans ?_⟩
  have hKeq : presheaves.kanValue
      ((smallToLargeSheaves.{u} Q).app (op ⦋0⦌) (ULift.up (f.inverseImage.app (op ⦋0⦌) v))).1
      (f.inverseImage.app (op ⦋0⦌) v) =
      presheaves.kanValue
      (((U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫
        largeDirectImage.{u} f).app (op ⦋0⦌) (ULift.up v))).1 v :=
    (kanValue_largeDirectImage_app f
      ((smallToLargeSheaves.{u} Q).app (op ⦋0⦌) (ULift.up (f.inverseImage.app (op ⦋0⦌) v))) v).symm
  refine (twoVarPi0Equiv_eq_of_val_eq (smallToLargeSheaves.{u} Q) (f.inverseImage.app (op ⦋0⦌) v)
    (ULift.up (f.inverseImage.app (op ⦋0⦌) v))
    (U₂.map f.inverseImage ≫ smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f) v (ULift.up v)
    hKeq hApp _).trans ?_
  congr 1
  rw [hoEquivRS_homMk Q γ]
  dsimp only [presheaves.pointClass]

/-- The component of `representableUnitNatTrans f` at `v` sends `yonedaPoint v` to the path
component of an isomorphism `γ_v : mk (f^* v) ≅ mk (f^* v)` in `Ho(Q)`. -/
private theorem exists_iso_yonedaClass_representableUnitNatTrans
    {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) (v : P _⦋0⦌)
    (uEdge : (largeSheaves.{u} P : SSet.{u + 2}).Edge
      ((smallToLargeSheaves.{u} P).app (op ⦋0⦌) (ULift.up v))
      (((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
        smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f).app (op ⦋0⦌) (ULift.up v)))
    (huEdge : SSet.HomotopyCategory.homMk uEdge =
      evalNatTrans (representableUnitNatTrans f) (ULift.up v)) :
    ∃ γ : Q.Edge (f.inverseImage.app (op ⦋0⦌) v) (f.inverseImage.app (op ⦋0⦌) v),
      IsIso (SSet.HomotopyCategory.homMk γ) ∧
      mapπ₀ (presheaves.kanValueMap (uEdge.map (largeSheaves.{u} P).ι) v).hom
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (congrArg (fun F ↦ presheaves.kanValue F v) (smallToLargeSheaves_app_val v).symm))
            (presheaves.yonedaPoint v)) =
        cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            ((kanValue_largeDirectImage_app f
                ((smallToLargeSheaves.{u} Q).app (op ⦋0⦌)
                  (ULift.up (f.inverseImage.app (op ⦋0⦌) v))) v).trans
              (congrArg (fun F ↦ presheaves.kanValue F (f.inverseImage.app (op ⦋0⦌) v))
                (smallToLargeSheaves_app_val (f.inverseImage.app (op ⦋0⦌) v)))).symm)
          (presheaves.pointClass (SSet.unitHomEquiv _ (singularEdgePoint γ))) := by
  obtain ⟨γ, hIsoγ, hTwoVar⟩ := representableUnitNatTrans_twoVar_pi0 f v
  refine ⟨γ, hIsoγ, ?_⟩
  rw [← yonedaPoint_eq_hoEquivRS_id v]
  let s0 : π₀ (presheaves.kanValue
      ((smallToLargeSheaves.{u} P).app (op ⦋0⦌) (ULift.up v)).1 v).obj :=
    cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
        (kanValue_smallToLargeSheaves v v).symm)
      (hoEquivRS P v v (𝟙 _))
  have hEval := twoVarHoFunctor_evalNatTrans_pi0 (representableUnitNatTrans f) (ULift.up v) v
    uEdge huEdge s0
  exact (twoVarPi0Equiv ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
    smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f) v (ULift.up v)).injective
    (hEval.symm.trans hTwoVar)

/-- Helper: `yonedaEdge γ` is an iso in `Ho(printedPresheaves Q)` when `γ` is an iso in `Ho(Q)`. -/
private theorem isIso_yonedaEdge_of_isIso {Q : SSet.{u + 1}} [Q.Quasicategory]
    {x : Q _⦋0⦌} (γ : Q.Edge x x) (hIso : IsIso (SSet.HomotopyCategory.homMk γ)) :
    IsIso (SSet.HomotopyCategory.homMk (X := printedPresheaves Q) (yonedaEdge γ)) := by
  obtain ⟨γ', hγ'⟩ := exists_edge_of_homotopyCategory_hom (inv (SSet.HomotopyCategory.homMk γ))
  change Q.Edge x x at γ'
  refine ⟨SSet.HomotopyCategory.homMk (yonedaEdge γ'), ?_, ?_⟩
  · have h1 := (SiteSheaves.homMk_yonedaEdge_comp_iff (a := γ) (b := γ') (c := Edge.id x)).2
      (by rw [hγ', IsIso.hom_inv_id, SSet.HomotopyCategory.homMk_id])
    rwa [SiteSheaves.yonedaEdge_id, SSet.HomotopyCategory.homMk_id] at h1
  · have h2 := (SiteSheaves.homMk_yonedaEdge_comp_iff (a := γ') (b := γ) (c := Edge.id x)).2
      (by rw [hγ', IsIso.inv_hom_id, SSet.HomotopyCategory.homMk_id])
    rwa [SiteSheaves.yonedaEdge_id, SSet.HomotopyCategory.homMk_id] at h2

/-- Generic precomposition-evaluation identity on edges. -/
private theorem pre_evalAtVertex_edge {A B C : SSet.{u + 2}} (g : A ⟶ B) (x : A _⦋0⦌)
    {y : B _⦋0⦌} (hxy : g.app (op ⦋0⦌) x = y) (e : ((ihom B).obj C) _⦋1⦌) :
    (evalAtVertex x C).app (op ⦋1⦌) (((pre g).app C).app (op ⦋1⦌) e) =
      (evalAtVertex y C).app (op ⦋1⦌) e := by
  subst hxy
  exact congrArg (fun m : (ihom B).obj C ⟶ C ↦ m.app (op ⦋1⦌) e)
    (SliceClassification.pre_evaluation (Z := C) g x)

private theorem edge_map_map_eq_of_comp_eq {A B C D : SSet.{v}} {f₁ : A ⟶ B} {g₁ : B ⟶ D}
    {f₂ : A ⟶ C} {g₂ : C ⟶ D} (h : f₁ ≫ g₁ = f₂ ≫ g₂) {a b : A _⦋0⦌} (e : A.Edge a b) :
    ((e.map f₁).map g₁).edge = g₂.app (op ⦋1⦌) (e.map f₂).edge :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge

private theorem comp_assoc_app_zero {A B C D : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (x : A _⦋0⦌) :
    (f ≫ g ≫ h).app (op ⦋0⦌) x = h.app (op ⦋0⦌) ((f ≫ g).app (op ⦋0⦌) x) :=
  rfl

/-- Helper: compatibility of `kanValueMap` with `largeDirectImage f`. -/
private theorem kanValueMap_largeDirectImage_edge {P Q : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Q P) (v : P _⦋0⦌)
    {a b : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌}
    (hEdge : (largeSheaves.{u} Q : SSet.{u + 2}).Edge a b) :
    (spacesEdgeOfHom (presheaves.kanValueMap
        ((hEdge.map (largeDirectImage.{u} f)).map (largeSheaves.{u} P).ι) v)).edge =
      (spacesEdgeOfHom (presheaves.kanValueMap (hEdge.map (largeSheaves.{u} Q).ι)
        (f.inverseImage.app (op ⦋0⦌) v))).edge := by
  rw [presheaves.spacesEdgeOfHom_kanValueMap, presheaves.spacesEdgeOfHom_kanValueMap]
  let g := (SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map f.inverseImage)
  have hDirEdge := edge_map_map_eq_of_comp_eq (largeDirectImage_ι f) hEdge
  have hV : g.app (op ⦋0⦌) (printedYonedaEvaluationVertex v) =
      printedYonedaEvaluationVertex (f.inverseImage.app (op ⦋0⦌) v) := by
    apply ULift.ext
    apply SSet.opObjEquiv.injective
    rfl
  change (evalAtVertex (printedYonedaEvaluationVertex v) spaces.{u + 1}).app (op ⦋1⦌)
      ((hEdge.map (largeDirectImage.{u} f)).map (largeSheaves.{u} P).ι).edge =
    (evalAtVertex (printedYonedaEvaluationVertex (f.inverseImage.app (op ⦋0⦌) v))
      spaces.{u + 1}).app (op ⦋1⦌) (hEdge.map (largeSheaves.{u} Q).ι).edge
  rw [hDirEdge]
  exact pre_evalAtVertex_edge g (printedYonedaEvaluationVertex v) hV _

/-- Generic helper: mapping `homMk e` through `mapHomotopyCategory i` conjugated by `mapHomotopyCategory_obj_mk`. -/
private theorem eqToHom_mapHo_homMk_eqToHom {X Y : SSet.{u + 2}} [X.Quasicategory]
    [Y.Quasicategory] (i : X ⟶ Y) {a b : X _⦋0⦌} (e : X.Edge a b) :
    eqToHom (SSet.mapHomotopyCategory_obj_mk i a).symm ≫
      (SSet.mapHomotopyCategory i).map (SSet.HomotopyCategory.homMk e) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk i b) =
    SSet.HomotopyCategory.homMk (e.map i) := by
  rw [SSet.mapHomotopyCategory_map_homMk]
  exact eqToHom_homMk_eqToHom (e.map i) (e.map i) rfl _ _

/-- Generic helper: mapping `homMk e₁ ≫ eqToHom hb ≫ homMk e₂` along a simplicial map `i`. -/
private theorem map_homMk_comp_eqToHom_comp_homMk {X Y : SSet.{u + 2}} [X.Quasicategory]
    [Y.Quasicategory] (i : X ⟶ Y) {a b b' c : X _⦋0⦌} (hb : b = b')
    (e₁ : X.Edge a b) (e₂ : X.Edge b' c) :
    eqToHom (SSet.mapHomotopyCategory_obj_mk i a).symm ≫
      (SSet.mapHomotopyCategory i).map
        (SSet.HomotopyCategory.homMk e₁ ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hb) ≫
          SSet.HomotopyCategory.homMk e₂) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk i c) =
      SSet.HomotopyCategory.homMk (e₁.map i) ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk (congrArg (i.app (op ⦋0⦌)) hb)) ≫
        SSet.HomotopyCategory.homMk (e₂.map i) := by
  subst hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Functor.map_comp,
    ← eqToHom_mapHo_homMk_eqToHom i e₁, ← eqToHom_mapHo_homMk_eqToHom i e₂]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]

/-- Generic helper: Yoneda class of `eqToIso.inv ≫ homMk eU ≫ eqToHom hy ≫ homMk eH`. -/
private theorem yonedaClass_comp_eqToHom_generic {P : SSet.{u + 1}} [P.Quasicategory]
    (v : P _⦋0⦌) {F y y' z : (printedPresheaves P) _⦋0⦌}
    (heq : F = printedYonedaVertex v) (hy : y = y')
    (eU : (printedPresheaves P).Edge F y) (eH : (printedPresheaves P).Edge y' z) :
    presheaves.yonedaClass ((eqToIso (congrArg SSet.HomotopyCategory.mk heq)).inv ≫
        SSet.HomotopyCategory.homMk eU ≫
        eqToHom (congrArg SSet.HomotopyCategory.mk hy) ≫
        SSet.HomotopyCategory.homMk eH) =
      mapπ₀ (presheaves.kanValueMap eH v).hom
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (congrArg (fun G ↦ presheaves.kanValue G v) hy))
          (mapπ₀ (presheaves.kanValueMap eU v).hom
            (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
                (congrArg (fun G ↦ presheaves.kanValue G v) heq.symm))
              (presheaves.yonedaPoint v)))) := by
  subst heq hy
  rw [eqToIso_refl, Iso.refl_inv, eqToHom_refl, Category.id_comp, Category.id_comp,
    presheaves.yonedaClass_comp, presheaves.yonedaClass_homMk]
  rfl

/-- Generic helper: Yoneda class of `yonedaEdge γ ≫ (eqToIso heq).inv`. -/
private theorem yonedaClass_yonedaEdge_comp_eqToIso_inv_generic {Q : SSet.{u + 1}}
    [Q.Quasicategory] (x : Q _⦋0⦌) {F : (printedPresheaves Q) _⦋0⦌}
    (heq : F = printedYonedaVertex x) (γ : Q.Edge x x) :
    presheaves.yonedaClass (SSet.HomotopyCategory.homMk (X := printedPresheaves Q) (yonedaEdge γ) ≫
        (eqToIso (congrArg SSet.HomotopyCategory.mk heq)).inv) =
      cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
          (congrArg (fun G ↦ presheaves.kanValue G x) heq.symm))
        (presheaves.pointClass (SSet.unitHomEquiv _ (singularEdgePoint γ))) := by
  subst heq
  rw [eqToIso_refl, Iso.refl_inv, Category.comp_id, presheaves.yonedaClass_homMk]
  dsimp only [presheaves.yonedaPoint]
  rw [presheaves.mapπ₀_kanValueMap_pointClass]
  rfl

/-- Generic precomposition with `evalNatTrans u x ≫ eqToHom _ ≫ R.map h`. -/
private def precompDirectImage {K A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
    {F : K ⟶ A} {G : K ⟶ B} {R : B ⟶ A} {GR' : K ⟶ A}
    (u : functorHomotopyObj F ⟶ functorHomotopyObj GR')
    (x : K _⦋0⦌) (hCod : GR'.app (op ⦋0⦌) x = R.app (op ⦋0⦌) (G.app (op ⦋0⦌) x))
    {b : B _⦋0⦌} (h : SSet.HomotopyCategory.mk (G.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk b) :
    SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b) :=
  evalNatTrans u x ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hCod) ≫
    (SSet.mapHomotopyCategory R).map h

private theorem bijective_of_conj_equiv {α β γ : Type*} (f : α → β)
    (toP : β ≃ γ) (toQ : α ≃ γ) (preγ : α ≃ α)
    (h : ∀ x, toP (f x) = toQ (preγ x)) :
    Function.Bijective f := by
  have hf : f = toP.symm ∘ toQ ∘ preγ := by
    funext x; exact toP.eq_symm_apply.2 (h x)
  rw [hf]
  exact toP.symm.bijective.comp (toQ.bijective.comp preγ.bijective)

private def largeSheafHomEquiv {Z : SSet.{u + 1}} [Z.Quasicategory]
    (x y : (largeSheaves.{u} Z : SSet.{u + 2}) _⦋0⦌) :
    (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) ≃
      (SSet.HomotopyCategory.mk (X := printedPresheaves Z) x.1 ⟶
        SSet.HomotopyCategory.mk (X := printedPresheaves Z) y.1) :=
  letI : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  let ff := (isFullyFaithful_fullSubcategory_ι (C := printedPresheaves Z)
    (fun F ↦ LargeUniverseToposSheaves.PreservesSmallLimits.{u}
      (LargeUniverseToposSheaves.presheafMap Z (SSet.HomotopyCategory.objEquiv F)))).ordinary.some
  ff.homEquiv.trans
    ((eqToIso (SSet.mapHomotopyCategory_obj_mk (largeSheaves.{u} Z).ι x)).homFromEquiv.trans
      (eqToIso (SSet.mapHomotopyCategory_obj_mk (largeSheaves.{u} Z).ι y)).homToEquiv)

private theorem largeSheafHomEquiv_apply {Z : SSet.{u + 1}} [Z.Quasicategory]
    {x y : (largeSheaves.{u} Z : SSet.{u + 2}) _⦋0⦌}
    (h : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    letI : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
    largeSheafHomEquiv x y h =
      eqToHom (SSet.mapHomotopyCategory_obj_mk (largeSheaves.{u} Z).ι x).symm ≫
        (SSet.mapHomotopyCategory (largeSheaves.{u} Z).ι).map h ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk (largeSheaves.{u} Z).ι y) := by
  have : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  dsimp only [largeSheafHomEquiv, Equiv.trans_apply, Iso.homFromEquiv, Iso.homToEquiv,
    Equiv.coe_fn_mk]
  exact Category.assoc (obj := SSet.HomotopyCategory (printedPresheaves Z)) _ _ _

private theorem largeSheafHomEquiv_homMk {Z : SSet.{u + 1}} [Z.Quasicategory]
    {x y : (largeSheaves.{u} Z : SSet.{u + 2}) _⦋0⦌}
    (e : (largeSheaves.{u} Z : SSet.{u + 2}).Edge x y) :
    letI : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
    largeSheafHomEquiv x y (SSet.HomotopyCategory.homMk e) =
      SSet.HomotopyCategory.homMk (e.map (largeSheaves.{u} Z).ι) := by
  have : (printedPresheaves Z).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [largeSheafHomEquiv_apply]
  exact eqToHom_mapHo_homMk_eqToHom (largeSheaves.{u} Z).ι e

/-- Helper: precomposition with `u_v ≫ f̂_* (-)` is bijective on `Hom_{Ho(largeSheaves)}`. -/
private theorem bijective_comp_largeDirectImage_representableUnit
    {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P) (v : P _⦋0⦌)
    (b : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌) :
    Function.Bijective
      (precompDirectImage
        (G := (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ smallToLargeSheaves.{u} Q)
        (R := largeDirectImage.{u} f)
        (representableUnitNatTrans f) (ULift.up v)
        (comp_assoc_app_zero ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
          (smallToLargeSheaves.{u} Q) (largeDirectImage.{u} f) (ULift.up v)) (b := b)) := by
  have : (printedPresheaves P).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : (printedPresheaves Q).Quasicategory := functorSimplicialSet_quasicategory _ _
  let fdir := largeDirectImage.{u} f
  let jPv := (smallToLargeSheaves.{u} P).app (op ⦋0⦌) (ULift.up v)
  let jQfv := ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
    smallToLargeSheaves.{u} Q).app (op ⦋0⦌) (ULift.up v)
  have hCod : ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫
        smallToLargeSheaves.{u} Q ≫ largeDirectImage.{u} f).app (op ⦋0⦌) (ULift.up v) =
      fdir.app (op ⦋0⦌) jQfv :=
    comp_assoc_app_zero ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
      (smallToLargeSheaves.{u} Q) (largeDirectImage.{u} f) (ULift.up v)
  obtain ⟨uEdge, huEdge⟩ := exists_edge_of_homotopyCategory_hom
    (evalNatTrans (representableUnitNatTrans f) (ULift.up v))
  obtain ⟨γ, hIsoγ, hγEq⟩ := exists_iso_yonedaClass_representableUnitNatTrans f v uEdge huEdge
  have hDirVal (x : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌) :
      presheaves.kanValue (fdir.app (op ⦋0⦌) x).1 v =
        presheaves.kanValue x.1 (f.inverseImage.app (op ⦋0⦌) v) :=
    kanValue_largeDirectImage_app f x v
  have hValP : jPv.1 = printedYonedaVertex v := smallToLargeSheaves_app_val v
  have hValQ : jQfv.1 = printedYonedaVertex (f.inverseImage.app (op ⦋0⦌) v) :=
    smallToLargeSheaves_app_val (f.inverseImage.app (op ⦋0⦌) v)
  let jPvIso : SSet.HomotopyCategory.mk (X := printedPresheaves P) jPv.1 ≅
      SSet.HomotopyCategory.mk (X := printedPresheaves P) (printedYonedaVertex v) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hValP)
  let jQfvIso : SSet.HomotopyCategory.mk (X := printedPresheaves Q) jQfv.1 ≅
      SSet.HomotopyCategory.mk (X := printedPresheaves Q)
        (printedYonedaVertex (f.inverseImage.app (op ⦋0⦌) v)) :=
    eqToIso (congrArg SSet.HomotopyCategory.mk hValQ)
  let toP : (SSet.HomotopyCategory.mk jPv ⟶ SSet.HomotopyCategory.mk (fdir.app (op ⦋0⦌) b)) ≃
      π₀ (presheaves.kanValue b.1 (f.inverseImage.app (op ⦋0⦌) v)).obj :=
    (largeSheafHomEquiv jPv (fdir.app (op ⦋0⦌) b)).trans
      (jPvIso.homFromEquiv.trans
        ((Equiv.ofBijective _ (presheaves.bijective_yonedaClass v (fdir.app (op ⦋0⦌) b).1)).trans
          (Equiv.cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj) (hDirVal b)))))
  let toQ : (SSet.HomotopyCategory.mk jQfv ⟶ SSet.HomotopyCategory.mk b) ≃
      π₀ (presheaves.kanValue b.1 (f.inverseImage.app (op ⦋0⦌) v)).obj :=
    (largeSheafHomEquiv jQfv b).trans
      (jQfvIso.homFromEquiv.trans
        (Equiv.ofBijective _ (presheaves.bijective_yonedaClass (f.inverseImage.app (op ⦋0⦌) v) b.1)))
  have : IsIso (SSet.HomotopyCategory.homMk (X := printedPresheaves Q) (yonedaEdge γ)) :=
    isIso_yonedaEdge_of_isIso γ hIsoγ
  let preγ : (SSet.HomotopyCategory.mk jQfv ⟶ SSet.HomotopyCategory.mk b) ≃
      (SSet.HomotopyCategory.mk jQfv ⟶ SSet.HomotopyCategory.mk b) :=
    (largeSheafHomEquiv jQfv b).trans
      ((jQfvIso ≪≫ (asIso (SSet.HomotopyCategory.homMk (X := printedPresheaves Q) (yonedaEdge γ))).symm ≪≫
        jQfvIso.symm).homFromEquiv.trans (largeSheafHomEquiv jQfv b).symm)
  refine bijective_of_conj_equiv _ toP toQ preγ fun h ↦ ?_
  obtain ⟨hEdge, rfl⟩ := exists_edge_of_homotopyCategory_hom h
  have hLhs : toP (precompDirectImage
        (G := (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ smallToLargeSheaves.{u} Q)
        (R := largeDirectImage.{u} f)
        (representableUnitNatTrans f) (ULift.up v) hCod (SSet.HomotopyCategory.homMk hEdge)) =
      cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj) (hDirVal b))
        (mapπ₀ (presheaves.kanValueMap ((hEdge.map fdir).map (largeSheaves.{u} P).ι) v).hom
          (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
              (congrArg (fun G ↦ presheaves.kanValue G v)
                (congrArg ((largeSheaves.{u} P).ι.app (op ⦋0⦌)) hCod)))
            (mapπ₀ (presheaves.kanValueMap (uEdge.map (largeSheaves.{u} P).ι) v).hom
              (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
                  (congrArg (fun G ↦ presheaves.kanValue G v) hValP.symm))
                (presheaves.yonedaPoint v))))) := by
    dsimp only [toP, precompDirectImage, Equiv.trans_apply, Equiv.ofBijective_apply,
      Equiv.cast_apply, Iso.homFromEquiv]
    congr 1
    rw [largeSheafHomEquiv_apply, ← huEdge, SSet.mapHomotopyCategory_map_homMk,
      map_homMk_comp_eqToHom_comp_homMk (largeSheaves.{u} P).ι hCod uEdge (hEdge.map fdir)]
    exact yonedaClass_comp_eqToHom_generic v hValP (congrArg ((largeSheaves.{u} P).ι.app (op ⦋0⦌)) hCod)
      (uEdge.map (largeSheaves.{u} P).ι) ((hEdge.map fdir).map (largeSheaves.{u} P).ι)
  have hRhs : toQ (preγ (SSet.HomotopyCategory.homMk hEdge)) =
      mapπ₀ (presheaves.kanValueMap (hEdge.map (largeSheaves.{u} Q).ι)
          (f.inverseImage.app (op ⦋0⦌) v)).hom
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (congrArg (fun F ↦ presheaves.kanValue F (f.inverseImage.app (op ⦋0⦌) v))
              hValQ.symm))
          (presheaves.pointClass (SSet.unitHomEquiv _ (singularEdgePoint γ)))) := by
    dsimp only [toQ, preγ, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homFromEquiv,
      Equiv.coe_fn_mk, Iso.symm_inv, Iso.trans_inv, asIso_inv]
    rw [Equiv.apply_symm_apply, largeSheafHomEquiv_homMk]
    simp only [asIso_hom]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      presheaves.yonedaClass_comp,
      yonedaClass_yonedaEdge_comp_eqToIso_inv_generic (f.inverseImage.app (op ⦋0⦌) v) hValQ γ]
  rw [hLhs, hRhs]
  have hMapEq := presheaves.mapπ₀_spacesHom_of_edge_eq
    (spacesEdgeOfHom (presheaves.kanValueMap ((hEdge.map fdir).map (largeSheaves.{u} P).ι) v))
    (presheaves.kanValueMap (hEdge.map (largeSheaves.{u} Q).ι) (f.inverseImage.app (op ⦋0⦌) v))
    (kanValueMap_largeDirectImage_edge f v hEdge)
    (by rw [spaces.vertexEquiv_ofKan]; exact (hDirVal jQfv).symm)
    (by rw [spaces.vertexEquiv_ofKan]; exact (hDirVal b).symm)
    (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
        (congrArg (fun F ↦ presheaves.kanValue F (f.inverseImage.app (op ⦋0⦌) v))
          hValQ.symm))
      (presheaves.pointClass (SSet.unitHomEquiv _ (singularEdgePoint γ))))
  rw [spacesHom_spacesEdgeOfHom] at hMapEq
  have hγEq' : cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
        (congrArg (fun G ↦ presheaves.kanValue G v)
          (congrArg ((largeSheaves.{u} P).ι.app (op ⦋0⦌)) hCod)))
      (mapπ₀ (presheaves.kanValueMap (uEdge.map (largeSheaves.{u} P).ι) v).hom
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (congrArg (fun F ↦ presheaves.kanValue F v) hValP.symm))
          (presheaves.yonedaPoint v))) =
      cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj) (hDirVal jQfv).symm)
        (cast (congrArg (fun K : KanCat.{u + 1} ↦ π₀ K.obj)
            (congrArg (fun F ↦ presheaves.kanValue F (f.inverseImage.app (op ⦋0⦌) v))
              hValQ.symm))
          (presheaves.pointClass (SSet.unitHomEquiv _ (singularEdgePoint γ)))) := by
    rw [hγEq, cast_cast]
  rw [hγEq', hMapEq, cast_cast, cast_eq]

/-- Generic naturality of counit evaluation for `R ≫ L ⟹ 𝟙 B`. -/
private theorem evalNatTrans_counit_naturality_generic {A B : SSet.{u + 2}} [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (ε : SSet.Homotopy (R ≫ L) (𝟙 B))
    {a b : B _⦋0⦌} (h : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b) :
    SSet.HomotopyCategory.homMk (homEdge ε a) ≫ h =
      (SSet.mapHomotopyCategory L).map ((SSet.mapHomotopyCategory R).map h) ≫
        SSet.HomotopyCategory.homMk (homEdge ε b) := by
  obtain ⟨hEdge, rfl⟩ := exists_edge_of_homotopyCategory_hom h
  change B.Edge a b at hEdge
  have hNat := evalNatTrans_naturality (natTransHom ε) hEdge
  rw [evalNatTrans_natTransHom, evalNatTrans_natTransHom] at hNat
  have hL : hEdge.map (R ≫ L) = (hEdge.map R).map L := Edge.ext rfl
  have hR : hEdge.map (𝟙 B) = hEdge := Edge.ext rfl
  rw [hL, hR] at hNat
  simpa only [SSet.mapHomotopyCategory_map_homMk] using hNat.symm

/-- Generic Yoneda criterion for invertibility of an adjunct morphism `L(u_v) ≫ ε_{y}`. -/
private theorem isIso_adjunct_of_bijective_generic {A B : SSet.{u + 2}} [B.Quasicategory]
    {L : A ⟶ B} {R : B ⟶ A} (ε : SSet.Homotopy (R ≫ L) (𝟙 B))
    {x : A _⦋0⦌} {y : B _⦋0⦌}
    (u : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) y))
    (hBij : ∀ b : B _⦋0⦌,
      Function.Bijective
        fun g : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b) ↦
          ((SSet.mapHomotopyCategory L).map g ≫ SSet.HomotopyCategory.homMk (homEdge ε b) :
            SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk b))
    (hPre : ∀ b : B _⦋0⦌,
      Function.Bijective
        fun h : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk b ↦
          (u ≫ (SSet.mapHomotopyCategory R).map h :
            SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b))) :
    IsIso ((SSet.mapHomotopyCategory L).map u ≫ SSet.HomotopyCategory.homMk (homEdge ε y) :
      SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk y) := by
  let uAdj : SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk y :=
    (SSet.mapHomotopyCategory L).map u ≫ SSet.HomotopyCategory.homMk (homEdge ε y)
  have hPost : ∀ b : B _⦋0⦌,
      Function.Bijective (fun h : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk b ↦
        uAdj ≫ h) := by
    intro b
    have hCompEq : (fun h : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk b ↦ uAdj ≫ h) =
        (fun g : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b) ↦
          ((SSet.mapHomotopyCategory L).map g ≫ SSet.HomotopyCategory.homMk (homEdge ε b) :
            SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) x) ⟶ SSet.HomotopyCategory.mk b)) ∘
        (fun h : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk b ↦
          (u ≫ (SSet.mapHomotopyCategory R).map h :
            SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b))) := by
      funext h
      dsimp only [uAdj, Function.comp_apply]
      rw [Category.assoc, evalNatTrans_counit_naturality_generic ε h, ← Category.assoc,
        ← Functor.map_comp]
    rw [hCompEq]
    exact (hBij b).comp (hPre b)
  obtain ⟨r, hr⟩ := (hPost (L.app (op ⦋0⦌) x)).2 (𝟙 _)
  dsimp only at hr
  have hl : r ≫ uAdj = 𝟙 _ := (hPost y).1 (by
    dsimp only
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id])
  exact ⟨r, hr, hl⟩

/-- Generic evaluation of an adjunct natural transformation at a vertex, yielding invertibility
directly from the adjunction bijection and precomposition bijection. -/
private theorem isIso_evalNatTrans_adjunct_generic {K A B : SSet.{u + 2}} [A.Quasicategory]
    [B.Quasicategory] {F : K ⟶ A} {G : K ⟶ B} {L : A ⟶ B} {R : B ⟶ A}
    {F' : K ⟶ B} {GR' : K ⟶ A} {GRL' : K ⟶ B}
    (hF : F ≫ L = F') (hGR : G ≫ R = GR')
    (hGRL₁ : GR' ≫ L = GRL') (hGRL₂ : G ≫ R ≫ L = GRL') (hId : G ≫ 𝟙 B = G)
    (u : functorHomotopyObj F ⟶ functorHomotopyObj GR')
    (ε : SSet.Homotopy (R ≫ L) (𝟙 B)) (x : K _⦋0⦌)
    (hBij : ∀ b : B _⦋0⦌,
      Function.Bijective
        fun g : SSet.HomotopyCategory.mk (F.app (op ⦋0⦌) x) ⟶
            SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) b) ↦
          ((SSet.mapHomotopyCategory L).map g ≫ SSet.HomotopyCategory.homMk (homEdge ε b) :
            SSet.HomotopyCategory.mk (L.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)) ⟶
              SSet.HomotopyCategory.mk b))
    (hCod : GR'.app (op ⦋0⦌) x = R.app (op ⦋0⦌) (G.app (op ⦋0⦌) x))
    (hPre : ∀ b : B _⦋0⦌, Function.Bijective (precompDirectImage u x hCod (b := b))) :
    IsIso (evalNatTrans (natTransWhiskerRight L hF hGRL₁ u ≫
      natTransWhiskerLeft G hGRL₂ hId (natTransHom ε)) x) := by
  subst hF hGR hGRL₁
  rw [evalNatTrans_comp, evalNatTrans_natTransWhiskerRight, evalNatTrans_natTransWhiskerLeft,
    evalNatTrans_natTransHom]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact isIso_adjunct_of_bijective_generic ε (evalNatTrans u x) hBij
    (fun b ↦ by
      have hb := hPre b
      have hFun : precompDirectImage u x hCod (b := b) =
          fun h ↦ evalNatTrans u x ≫ (SSet.mapHomotopyCategory R).map h := by
        funext h; dsimp only [precompDirectImage]; rw [eqToHom_refl, Category.id_comp]
      rwa [hFun] at hb)

/-- **Invertibility of the representable base-change unit adjunct.**
For every geometric morphism `f : GeometricMorphism.{u, u + 1} Q P` and every counit `ε`
realizing the adjunction `(largeGeometricMorphism f).inverseImage ⊣ largeDirectImage f`
(as provided by `lTopBaseChangeComparison_adjunct f`), the adjunct natural transformation
`representableUnitAdjunct f ε : smallToLargeSheaves P ≫ f̂^* ⟶ U₂(f^*) ≫ smallToLargeSheaves Q`
is an isomorphism in `Ho(Fun(U₂ P, largeSheaves Q))`. -/
theorem isIso_representableUnitAdjunct {P Q : SSet.{u + 1}} [P.Quasicategory] [Q.Quasicategory]
    (f : GeometricMorphism.{u, u + 1} Q P)
    (ε : SSet.Homotopy
      (largeDirectImage.{u} f ≫ (largeGeometricMorphism.{u} f).inverseImage)
      (𝟙 (largeSheaves.{u} Q : SSet.{u + 2})))
    (hBij : ∀ (a : (largeSheaves.{u} P : SSet.{u + 2}) _⦋0⦌)
        (b : (largeSheaves.{u} Q : SSet.{u + 2}) _⦋0⦌),
      Function.Bijective
        fun g : SSet.HomotopyCategory.mk a ⟶
            SSet.HomotopyCategory.mk ((largeDirectImage.{u} f).app (op ⦋0⦌) b) ↦
          ((SSet.mapHomotopyCategory (largeGeometricMorphism.{u} f).inverseImage).map g ≫
            SSet.HomotopyCategory.homMk (homEdge ε b) :
            SSet.HomotopyCategory.mk
              (((largeGeometricMorphism.{u} f).inverseImage).app (op ⦋0⦌) a) ⟶
              SSet.HomotopyCategory.mk b)) :
    IsIso (representableUnitAdjunct f ε) := by
  apply (PointwiseIsomorphisms.isIso_iff (representableUnitAdjunct f ε)).2
  intro V
  obtain ⟨v⟩ := V
  rw [← isIso_evalNatTrans_iff]
  exact isIso_evalNatTrans_adjunct_generic
    (G := (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage ≫ smallToLargeSheaves.{u} Q)
    (L := (largeGeometricMorphism.{u} f).inverseImage)
    (R := largeDirectImage.{u} f)
    rfl (Category.assoc _ _ _) rfl (by simp [Category.assoc]) (Category.comp_id _)
    (representableUnitNatTrans f) ε (ULift.up v)
    (hBij ((smallToLargeSheaves.{u} P).app (op ⦋0⦌) (ULift.up v)))
    (comp_assoc_app_zero ((SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage)
      (smallToLargeSheaves.{u} Q) (largeDirectImage.{u} f) (ULift.up v))
    (bijective_comp_largeDirectImage_representableUnit f v)

end

end HigherToposTheory.EtaleRepresentableUniversal
